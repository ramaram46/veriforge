"""End-to-end tests for Counterexample-Guided Auto-Repair, Proof Certificates, and CLI."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Sequence

import pytest

from veriforge.benchmarks import BENCHMARKS
from veriforge.cli import main as cli_main
from veriforge.engine import ProofEngine, _safe_eval_concrete
from veriforge.repair import RepairProposal
from veriforge.symbolic import VerificationReport


@pytest.mark.parametrize("benchmark_id", list(BENCHMARKS.keys()))
def test_all_benchmarks_converge_to_proven(benchmark_id: str) -> None:
    bm = BENCHMARKS[benchmark_id]
    engine = ProofEngine()
    session = engine.verify_and_repair(bm.source)

    assert len(session.rounds) >= 2
    assert session.rounds[0].report.status == "FAILED"
    assert session.rounds[0].report.counterexample is not None

    assert session.status == "PROVEN"
    assert session.proven is True
    assert session.certificate is not None
    assert session.certificate.certificate_id.startswith("VF-")
    assert len(session.certificate.verified_on_counterexamples) >= 1

    # Confirm the repaired code actually executes cleanly on every discovered counterexample
    for cx_entry in session.certificate.verified_on_counterexamples:
        res = _safe_eval_concrete(
            session.final_source,
            session.function_name,
            cx_entry["inputs"],
        )
        assert res == cx_entry["proven_fixed_result"]


def test_proof_engine_filters_bad_custom_backend_proposal_and_accepts_good_one() -> None:
    class MockHybridBackend:
        name = "MockLLM"

        def propose_repair(
            self,
            source: str,
            report: VerificationReport,
            requires: Sequence[str],
            ensures: Sequence[str],
            description: str,
        ) -> list[RepairProposal]:
            bad_fix = source.replace("return x - 1", "return x - 2")
            good_fix = source.replace("return x - 1", "return max(0, x)")
            return [
                RepairProposal(source=bad_fix, strategy="mock_bad", explanation="Still negative"),
                RepairProposal(source=good_fix, strategy="mock_good", explanation="Clamps at zero"),
            ]

    src = """
@contract(requires=[], ensures=["result >= 0", "implies(x >= 0, result == x)"])
def clamp_nonneg(x: int) -> int:
    return x - 1
"""
    engine = ProofEngine(backends=[MockHybridBackend()])
    session = engine.verify_and_repair(src)
    assert session.proven is True
    assert session.rounds[-1].applied_strategy == "mock_good"


def test_cli_verify_and_repair_commands(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    target = tmp_path / "sample.py"
    target.write_text(BENCHMARKS["safe_split_payout"].source, encoding="utf-8")

    rc_verify_fail = cli_main(["verify", str(target), "--json"])
    assert rc_verify_fail == 1
    verify_payload = json.loads(capsys.readouterr().out)
    assert verify_payload[0]["status"] == "FAILED"
    assert verify_payload[0]["counterexample"]["kind"] == "div_zero"

    rc_repair = cli_main(["repair", str(target), "--write", "--json"])
    assert rc_repair == 0
    repair_payload = json.loads(capsys.readouterr().out)
    assert repair_payload["proven"] is True

    rc_verify_pass = cli_main(["verify", str(target), "--json"])
    assert rc_verify_pass == 0
    pass_payload = json.loads(capsys.readouterr().out)
    assert pass_payload[0]["status"] == "PROVEN"


def test_cli_demo_single_benchmark(capsys: pytest.CaptureFixture[str]) -> None:
    rc = cli_main(["demo", "smart_discount", "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert len(payload) == 1
    assert payload[0]["proven"] is True


def test_concrete_replay_works_with_top_level_imports(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    sample = tmp_path / "imported_finance.py"
    sample.write_text(
        "from veriforge.contracts import contract, implies\n\n"
        + BENCHMARKS["smart_discount"].source,
        encoding="utf-8",
    )
    rc = cli_main(["repair", str(sample), "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["proven"] is True
    assert payload["certificate"]["verified_on_counterexamples"][0]["proven_fixed_result"] == 0
