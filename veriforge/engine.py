"""Closed-loop Neuro-Symbolic Propose -> Formally Prove -> Counterexample -> Repair engine."""

from __future__ import annotations

import ast
import hashlib
import os
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Sequence

from veriforge.contracts import contract, implies, invariant, old
from veriforge.repair import (
    CEGISRepairBackend,
    LLMRepairBackend,
    RepairBackend,
    RepairProposal,
    select_best_verified_candidate,
)
from veriforge.symbolic import (
    VerificationReport,
    extract_contract_from_ast,
    verify_source,
)


@dataclass
class RepairRound:
    """One iteration of the neuro-symbolic verification and counterexample-guided repair loop."""

    round_number: int
    source: str
    report: VerificationReport
    applied_strategy: str | None = None
    applied_explanation: str | None = None
    elapsed_ms: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "round_number": self.round_number,
            "source": self.source,
            "report": self.report.to_dict(),
            "applied_strategy": self.applied_strategy,
            "applied_explanation": self.applied_explanation,
            "elapsed_ms": round(self.elapsed_ms, 2),
        }


@dataclass
class ProofCertificate:
    """Cryptographically hashed formal proof artifact produced when Z3 proves UNSAT."""

    certificate_id: str
    issued_at_utc: str
    function_name: str
    source_sha256: str
    z3_version: str
    requires: list[str]
    ensures: list[str]
    paths_proven: int
    obligations_proven: int
    repair_rounds: int
    verified_on_counterexamples: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "issued_at_utc": self.issued_at_utc,
            "function_name": self.function_name,
            "source_sha256": self.source_sha256,
            "z3_version": self.z3_version,
            "requires": self.requires,
            "ensures": self.ensures,
            "paths_proven": self.paths_proven,
            "obligations_proven": self.obligations_proven,
            "repair_rounds": self.repair_rounds,
            "verified_on_counterexamples": self.verified_on_counterexamples,
            "guarantee": "UNSAT across all symbolic paths (no counterexamples exist)",
        }


@dataclass
class RepairSession:
    """Full audit trail of a neuro-symbolic Propose -> Prove -> Repair session."""

    function_name: str
    description: str
    initial_source: str
    final_source: str
    status: str  # "PROVEN" | "FAILED" | "ERROR"
    rounds: list[RepairRound]
    certificate: ProofCertificate | None = None

    @property
    def proven(self) -> bool:
        return self.status == "PROVEN" and self.certificate is not None

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "description": self.description,
            "initial_source": self.initial_source,
            "final_source": self.final_source,
            "status": self.status,
            "proven": self.proven,
            "rounds": [r.to_dict() for r in self.rounds],
            "certificate": self.certificate.to_dict() if self.certificate else None,
        }


def _safe_eval_concrete(source: str, fn_name: str, inputs: dict[str, Any]) -> Any:
    """Execute a symbolically validated pure Python function on concrete counterexample inputs."""
    mod = ast.parse(source)
    target_nodes = [
        node for node in mod.body if isinstance(node, ast.FunctionDef) and node.name == fn_name
    ]
    if not target_nodes:
        raise ValueError(f"Function '{fn_name}' not found for concrete evaluation")
    isolated_mod = ast.Module(body=target_nodes, type_ignores=[])
    ast.fix_missing_locations(isolated_mod)

    safe_globals: dict[str, Any] = {
        "__builtins__": {
            "abs": abs,
            "min": min,
            "max": max,
            "int": int,
            "bool": bool,
            "float": float,
            "str": str,
            "len": len,
            "range": range,
        },
        "contract": contract,
        "invariant": invariant,
        "old": old,
        "implies": implies,
    }
    local_ns: dict[str, Any] = {}
    exec(compile(isolated_mod, "<veriforge-verified>", "exec"), safe_globals, local_ns)
    fn = local_ns[fn_name]
    return fn(**inputs)


class ProofEngine:
    """Orchestrates formal verification and multi-round counterexample-guided repair."""

    def __init__(
        self,
        backends: Sequence[RepairBackend] | None = None,
        max_rounds: int = 6,
        enable_llm: bool | None = None,
    ) -> None:
        if backends is not None:
            self.backends = list(backends)
        else:
            default_backends: list[RepairBackend] = []
            use_llm = (
                enable_llm
                if enable_llm is not None
                else os.environ.get("VERIFORGE_USE_LLM", "").lower() in ("1", "true", "yes")
            )
            if use_llm:
                llm = LLMRepairBackend()
                if llm.available:
                    default_backends.append(llm)
            default_backends.append(CEGISRepairBackend())
            self.backends = default_backends
        self.max_rounds = max_rounds

    def verify_and_repair(
        self,
        source: str,
        requires: Sequence[str] | None = None,
        ensures: Sequence[str] | None = None,
        function_name: str | None = None,
        description: str = "",
        allow_raises: bool | None = None,
        max_loop_unroll: int | None = None,
    ) -> RepairSession:
        """Run the closed-loop verification & counterexample-guided repair pipeline."""
        clean_src = source.strip()
        fn_name = function_name
        eff_requires = list(requires) if requires is not None else None
        eff_ensures = list(ensures) if ensures is not None else None
        eff_allow_raises = allow_raises if allow_raises is not None else False
        eff_unroll = max_loop_unroll if max_loop_unroll is not None else 16
        eff_desc = description

        try:
            mod = ast.parse(clean_src)
            fns = [n for n in mod.body if isinstance(n, ast.FunctionDef)]
            if fns:
                target_fn = (
                    next((f for f in fns if f.name == fn_name), fns[-1])
                    if fn_name
                    else next((f for f in fns if extract_contract_from_ast(f) is not None), fns[-1])
                )
                fn_name = target_fn.name
                extracted = extract_contract_from_ast(target_fn)
                if extracted is not None:
                    if eff_requires is None:
                        eff_requires = list(extracted.requires)
                    if eff_ensures is None:
                        eff_ensures = list(extracted.ensures)
                    if allow_raises is None:
                        eff_allow_raises = extracted.allow_raises
                    if max_loop_unroll is None:
                        eff_unroll = extracted.max_loop_unroll
                    if not eff_desc:
                        eff_desc = extracted.description
        except SyntaxError:
            pass

        eff_requires = eff_requires or []
        eff_ensures = eff_ensures or []
        fn_name = fn_name or "<unknown>"

        rounds: list[RepairRound] = []
        current_src = clean_src
        seen_sources: set[str] = {clean_src}
        discovered_cxs: list[dict[str, Any]] = []
        pending_strategy: str | None = None
        pending_explanation: str | None = None

        for round_idx in range(1, self.max_rounds + 1):
            t0 = time.perf_counter()
            report = verify_source(
                current_src,
                requires=eff_requires,
                ensures=eff_ensures,
                function_name=fn_name,
                allow_raises=eff_allow_raises,
                max_loop_unroll=eff_unroll,
            )
            elapsed_ms = (time.perf_counter() - t0) * 1000.0

            rounds.append(
                RepairRound(
                    round_number=round_idx,
                    source=current_src,
                    report=report,
                    applied_strategy=pending_strategy,
                    applied_explanation=pending_explanation,
                    elapsed_ms=elapsed_ms,
                )
            )

            if report.status == "PROVEN" and not report.bounded_only:
                cert = self._issue_certificate(
                    source=current_src,
                    report=report,
                    requires=eff_requires,
                    ensures=eff_ensures,
                    repair_rounds=round_idx - 1,
                    discovered_cxs=discovered_cxs,
                )
                return RepairSession(
                    function_name=report.function_name,
                    description=eff_desc,
                    initial_source=clean_src,
                    final_source=current_src,
                    status="PROVEN",
                    rounds=rounds,
                    certificate=cert,
                )

            if report.status == "ERROR":
                return RepairSession(
                    function_name=report.function_name,
                    description=eff_desc,
                    initial_source=clean_src,
                    final_source=current_src,
                    status="ERROR",
                    rounds=rounds,
                )

            if report.counterexample is not None:
                discovered_cxs.append(
                    {
                        "round": round_idx,
                        "inputs": report.counterexample.inputs,
                        "buggy_result": report.counterexample.actual_result,
                        "violated_spec": report.counterexample.spec,
                    }
                )

            if round_idx == self.max_rounds:
                break

            # Ask repair backends to propose candidates guided by Z3 counterexample
            all_proposals: list[RepairProposal] = []
            for backend in self.backends:
                proposals = backend.propose_repair(
                    current_src,
                    report,
                    eff_requires,
                    eff_ensures,
                    eff_desc,
                )
                for p in proposals:
                    if p.source.strip() not in seen_sources:
                        all_proposals.append(p)

            chosen = select_best_verified_candidate(
                all_proposals,
                requires=eff_requires,
                ensures=eff_ensures,
                function_name=report.function_name,
                allow_raises=eff_allow_raises,
                max_loop_unroll=eff_unroll,
                previous_counterexample=report.counterexample,
            )
            if chosen is None:
                break

            proposal, _ = chosen
            current_src = proposal.source.strip()
            seen_sources.add(current_src)
            pending_strategy = proposal.strategy
            pending_explanation = proposal.explanation

        return RepairSession(
            function_name=fn_name,
            description=eff_desc,
            initial_source=clean_src,
            final_source=current_src,
            status="FAILED",
            rounds=rounds,
        )

    def _issue_certificate(
        self,
        source: str,
        report: VerificationReport,
        requires: list[str],
        ensures: list[str],
        repair_rounds: int,
        discovered_cxs: list[dict[str, Any]],
    ) -> ProofCertificate:
        full_hash = hashlib.sha256(
            f"{source}\nREQUIRES:{requires}\nENSURES:{ensures}".encode("utf-8")
        ).hexdigest()
        verified_cxs: list[dict[str, Any]] = []
        for cx_item in discovered_cxs:
            inputs = cx_item["inputs"]
            try:
                fixed_val = _safe_eval_concrete(source, report.function_name, inputs)
            except Exception as exc:
                fixed_val = f"<runtime error: {exc}>"
            verified_cxs.append(
                {
                    "discovered_in_round": cx_item["round"],
                    "inputs": inputs,
                    "buggy_result": cx_item["buggy_result"],
                    "proven_fixed_result": fixed_val,
                    "previously_violated": cx_item["violated_spec"],
                }
            )

        return ProofCertificate(
            certificate_id=f"VF-{full_hash[:12].upper()}",
            issued_at_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            function_name=report.function_name,
            source_sha256=full_hash,
            z3_version=report.z3_version,
            requires=requires,
            ensures=ensures,
            paths_proven=report.paths_explored,
            obligations_proven=report.obligations_checked,
            repair_rounds=repair_rounds,
            verified_on_counterexamples=verified_cxs,
        )
