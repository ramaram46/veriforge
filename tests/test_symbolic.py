"""Comprehensive tests for AST-to-Z3 symbolic execution and formal proofs."""

from __future__ import annotations

from veriforge.contracts import contract, implies, invariant, old
from veriforge.symbolic import verify_function, verify_source


def test_proves_valid_clamp_across_all_integers() -> None:
    src = """
@contract(
    requires=["lo <= hi"],
    ensures=["result >= lo", "result <= hi"],
)
def clamp(x: int, lo: int, hi: int) -> int:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x
"""
    rep = verify_source(src)
    assert rep.status == "PROVEN"
    assert rep.proven is True
    assert rep.paths_explored == 3
    assert rep.counterexample is None


def test_catches_negative_floor_division_semantics() -> None:
    src = """
@contract(
    requires=["b != 0"],
    ensures=["implies(a == 7 and b == -3, result == -3)", "implies(a == -7 and b == -3, result == 2)"],
)
def py_div(a: int, b: int) -> int:
    return a // b
"""
    rep = verify_source(src)
    assert rep.status == "PROVEN"


def test_short_circuit_guard_prevents_false_div_zero() -> None:
    src = """
@contract(
    requires=[],
    ensures=["implies(d == 0, result == 0)"],
)
def safe_ratio_flag(x: int, d: int) -> int:
    if d != 0 and (x // d) > 2:
        return 1
    return 0
"""
    rep = verify_source(src)
    assert rep.status == "PROVEN"


def test_detects_division_by_zero_and_provides_counterexample() -> None:
    src = """
@contract(requires=["x >= 0", "d >= 0"], ensures=["result >= 0"])
def bad_div(x: int, d: int) -> int:
    return x // d
"""
    rep = verify_source(src)
    assert rep.status == "FAILED"
    assert rep.counterexample is not None
    assert rep.counterexample.kind == "div_zero"
    assert rep.counterexample.inputs["d"] == 0


def test_old_prestate_reference_after_local_reassignment() -> None:
    src = """
@contract(
    requires=["x >= 0"],
    ensures=["result == old(x) + 10"],
)
def add_ten(x: int) -> int:
    x = x + 4
    x = x + 6
    return x
"""
    rep = verify_source(src)
    assert rep.status == "PROVEN"


def test_string_and_rbac_policy_loophole_detection() -> None:
    src = """
@contract(
    requires=["role in ('admin', 'guest')"],
    ensures=["implies(role == 'guest', result == False)"],
)
def allow_action(role: str, override: bool) -> bool:
    if override:
        return True
    return role == 'admin'
"""
    rep = verify_source(src)
    assert rep.status == "FAILED"
    assert rep.counterexample is not None
    assert rep.counterexample.inputs == {"role": "guest", "override": True}
    assert rep.counterexample.actual_result is True


def test_inductive_loop_invariant_proves_and_catches_bug() -> None:
    buggy_loop = """
@contract(requires=["n >= 0"], ensures=["result == old(n)"])
def sum_ones(n: int) -> int:
    i = n
    total = 0
    while i >= 0:
        invariant(i >= 0 and total >= 0 and total + i == n)
        total += 1
        i -= 1
    return total
"""
    buggy_rep = verify_source(buggy_loop)
    assert buggy_rep.status == "FAILED"
    assert buggy_rep.counterexample is not None
    assert buggy_rep.counterexample.kind == "invariant_step"

    fixed_loop = buggy_loop.replace("while i >= 0:", "while i > 0:")
    fixed_rep = verify_source(fixed_loop)
    assert fixed_rep.status == "PROVEN"
    assert fixed_rep.bounded_only is False


def test_unannotated_loop_marks_bounded_only() -> None:
    src = """
@contract(requires=["n >= 0"], ensures=["result >= 0"])
def unannotated_loop(n: int) -> int:
    i = n
    while i > 0:
        i -= 1
    return i
"""
    rep = verify_source(src, max_loop_unroll=3)
    assert rep.status == "PROVEN"
    assert rep.bounded_only is True
    assert rep.proven is False


def test_verify_decorated_live_python_function() -> None:
    @contract(
        requires=["a >= 0", "b >= 0"],
        ensures=["result >= a", "result >= b"],
    )
    def my_max(a: int, b: int) -> int:
        return a if a >= b else b

    rep = verify_function(my_max)
    assert rep.status == "PROVEN"
    assert my_max(3, 9) == 9


def test_contradictory_preconditions_report_error() -> None:
    src = """
@contract(requires=["x > 10", "x < 5"], ensures=["result == 0"])
def impossible(x: int) -> int:
    return x
"""
    rep = verify_source(src)
    assert rep.status == "ERROR"
