"""Interactive CLI for VeriForge: verify, repair, demo, and serve."""

from __future__ import annotations

import argparse
import ast
import json
import sys
from pathlib import Path
from typing import Sequence

from veriforge.benchmarks import BENCHMARKS
from veriforge.engine import ProofEngine, RepairSession
from veriforge.symbolic import VerificationReport, extract_contract_from_ast, verify_source

GREEN = "\033[92m"
RED = "\033[91m"
YELLOW = "\033[93m"
CYAN = "\033[96m"
BOLD = "\033[1m"
DIM = "\033[2m"
RESET = "\033[0m"


def _badge(status: str) -> str:
    if status == "PROVEN":
        return f"{GREEN}{BOLD}[PROVEN]{RESET}"
    if status == "FAILED":
        return f"{RED}{BOLD}[FAILED]{RESET}"
    return f"{YELLOW}{BOLD}[{status}]{RESET}"


def _print_report(report: VerificationReport) -> None:
    print(f"  Function: {BOLD}{report.function_name}{RESET}  Status: {_badge(report.status)}")
    print(
        f"  Z3 v{report.z3_version} | Paths: {report.paths_explored} | "
        f"Obligations: {report.obligations_checked} | Hash: {report.source_hash}"
    )
    if report.counterexample is not None:
        cx = report.counterexample
        print(f"  {RED}Counterexample ({cx.kind}):{RESET} {cx.spec}")
        print(f"    Inputs: {cx.inputs}")
        if cx.actual_result is not None:
            print(f"    Returned: {cx.actual_result}")
        if cx.path_trace:
            print(f"    Trace: {' -> '.join(cx.path_trace)}")
    for note in report.notes:
        print(f"  {YELLOW}Note:{RESET} {note}")


def _print_session(session: RepairSession) -> None:
    print(f"\n{CYAN}{BOLD}=== VeriForge Session: {session.function_name} ==={RESET}")
    if session.description:
        print(f"{DIM}{session.description}{RESET}")
    for rnd in session.rounds:
        print(f"\n{BOLD}--- Round {rnd.round_number} ({rnd.elapsed_ms:.1f} ms) ---{RESET}")
        if rnd.applied_strategy:
            print(f"  {CYAN}Applied Repair [{rnd.applied_strategy}]:{RESET} {rnd.applied_explanation}")
        _print_report(rnd.report)

    if session.certificate is not None:
        cert = session.certificate
        print(f"\n{GREEN}{BOLD}Proof Certificate Issued: {cert.certificate_id}{RESET}")
        print(f"  SHA-256: {cert.source_sha256}")
        print(
            f"  Guaranteed UNSAT across {cert.paths_proven} symbolic paths / "
            f"{cert.obligations_proven} obligations ({cert.repair_rounds} repair round(s))."
        )
        if cert.verified_on_counterexamples:
            print("  Concrete Replay on Earlier Counterexamples:")
            for item in cert.verified_on_counterexamples:
                print(
                    f"    - Round {item['discovered_in_round']} inputs {item['inputs']}: "
                    f"buggy={item['buggy_result']} -> proven_fixed={item['proven_fixed_result']}"
                )
        print(f"\n{BOLD}Proven Code:{RESET}")
        for line in session.final_source.splitlines():
            print(f"  {line}")


def _cmd_demo(args: argparse.Namespace) -> int:
    targets = list(BENCHMARKS.values())
    if args.benchmark:
        if args.benchmark not in BENCHMARKS:
            available = ", ".join(BENCHMARKS.keys())
            print(f"Unknown benchmark '{args.benchmark}'. Available: {available}", file=sys.stderr)
            return 2
        targets = [BENCHMARKS[args.benchmark]]

    engine = ProofEngine(enable_llm=args.llm)
    results = []
    all_proven = True
    for bm in targets:
        session = engine.verify_and_repair(bm.source)
        if not session.proven:
            all_proven = False
        results.append({"benchmark": bm.id, "title": bm.title, **session.to_dict()})
        if not args.json:
            _print_session(session)

    if args.json:
        print(json.dumps(results, indent=2))
    return 0 if all_proven else 1


def _discover_contract_functions(source: str, requested_name: str | None) -> list[str]:
    if requested_name:
        return [requested_name]
    mod = ast.parse(source)
    contracted = [
        n.name for n in mod.body if isinstance(n, ast.FunctionDef) and extract_contract_from_ast(n) is not None
    ]
    if contracted:
        return contracted
    fns = [n.name for n in mod.body if isinstance(n, ast.FunctionDef)]
    return fns


def _cmd_verify(args: argparse.Namespace) -> int:
    path = Path(args.file)
    if not path.is_file():
        print(f"File not found: {path}", file=sys.stderr)
        return 2
    source = path.read_text(encoding="utf-8")
    fn_names = _discover_contract_functions(source, args.function)
    if not fn_names:
        print("No functions found to verify.", file=sys.stderr)
        return 2

    reports = [verify_source(source, function_name=fn) for fn in fn_names]
    if args.json:
        print(json.dumps([r.to_dict() for r in reports], indent=2))
    else:
        for rep in reports:
            print()
            _print_report(rep)
    return 0 if all(r.proven for r in reports) else 1


def _cmd_repair(args: argparse.Namespace) -> int:
    path = Path(args.file)
    if not path.is_file():
        print(f"File not found: {path}", file=sys.stderr)
        return 2
    source = path.read_text(encoding="utf-8")
    fn_names = _discover_contract_functions(source, args.function)
    if not fn_names:
        print("No target function found.", file=sys.stderr)
        return 2

    engine = ProofEngine(enable_llm=args.llm)
    session = engine.verify_and_repair(source, function_name=fn_names[0])
    if args.json:
        print(json.dumps(session.to_dict(), indent=2))
    else:
        _print_session(session)

    if args.write and session.proven:
        path.write_text(session.final_source + "\n", encoding="utf-8")
        if not args.json:
            print(f"\n{GREEN}Updated {path} with formally proven code.{RESET}")
    return 0 if session.proven else 1


def _cmd_serve(args: argparse.Namespace) -> int:
    import uvicorn

    from veriforge.server import app

    uvicorn.run(app, host=args.host, port=args.port)
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="veriforge",
        description="VeriForge: Neuro-Symbolic Formal Verification & Counterexample-Guided Repair",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_demo = sub.add_parser("demo", help="Run built-in Neuro-Symbolic Propose->Prove->Repair showcases")
    p_demo.add_argument("benchmark", nargs="?", help=f"Optional benchmark ID ({', '.join(BENCHMARKS.keys())})")
    p_demo.add_argument("--llm", action="store_true", help="Enable OpenAI-compatible LLM backend alongside CEGIS")
    p_demo.add_argument("--json", action="store_true", help="Emit JSON output")
    p_demo.set_defaults(func=_cmd_demo)

    p_verify = sub.add_parser("verify", help="Formally verify @contract functions in a Python file")
    p_verify.add_argument("file", help="Path to Python source file")
    p_verify.add_argument("-f", "--function", help="Specific function name to verify")
    p_verify.add_argument("--json", action="store_true", help="Emit JSON output")
    p_verify.set_defaults(func=_cmd_verify)

    p_repair = sub.add_parser("repair", help="Verify and auto-repair a Python file using Z3 counterexamples")
    p_repair.add_argument("file", help="Path to Python source file")
    p_repair.add_argument("-f", "--function", help="Specific function name to repair")
    p_repair.add_argument("--write", action="store_true", help="Overwrite input file if PROVEN fix is found")
    p_repair.add_argument("--llm", action="store_true", help="Enable OpenAI-compatible LLM backend")
    p_repair.add_argument("--json", action="store_true", help="Emit JSON output")
    p_repair.set_defaults(func=_cmd_repair)

    p_serve = sub.add_parser("serve", help="Start the VeriForge Studio web dashboard")
    p_serve.add_argument("--host", default="127.0.0.1", help="Bind host (default 127.0.0.1)")
    p_serve.add_argument("--port", type=int, default=8000, help="Bind port (default 8000)")
    p_serve.set_defaults(func=_cmd_serve)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
