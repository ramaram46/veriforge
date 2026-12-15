"""Specification contracts and symbolic marker primitives for VeriForge."""

from __future__ import annotations

from dataclasses import dataclass
from functools import wraps
from typing import Any, Callable, Sequence


@dataclass(frozen=True)
class ContractSpec:
    """Formal contract metadata attached to a target Python function."""

    requires: tuple[str, ...]
    ensures: tuple[str, ...]
    description: str = ""
    allow_raises: bool = False
    max_loop_unroll: int = 16


def contract(
    requires: Sequence[str] = (),
    ensures: Sequence[str] = (),
    description: str = "",
    allow_raises: bool = False,
    max_loop_unroll: int = 16,
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Attach formal pre-conditions and post-conditions to a Python function.

    Args:
        requires: Boolean Python expressions over function arguments (pre-conditions).
        ensures: Boolean Python expressions over arguments, `old(arg)`, and `result`.
        description: Human-readable intent specification for neuro-symbolic synthesis.
        allow_raises: If False, any reachable `raise` under preconditions fails verification.
        max_loop_unroll: Bounded unroll depth when a loop lacks an explicit `invariant(...)`.
    """

    spec = ContractSpec(
        requires=tuple(requires),
        ensures=tuple(ensures),
        description=description,
        allow_raises=allow_raises,
        max_loop_unroll=max_loop_unroll,
    )

    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        @wraps(fn)
        def wrapper(*args: Any, **kwargs: Any) -> Any:
            return fn(*args, **kwargs)

        setattr(wrapper, "__veriforge_contract__", spec)
        setattr(wrapper, "__veriforge_target__", fn)
        return wrapper

    return decorator


def invariant(condition: bool) -> None:
    """No-op runtime marker parsed by the symbolic engine as a loop invariant."""
    return None


def old(value: Any) -> Any:
    """No-op runtime marker referring to a parameter's initial pre-state value."""
    return value


def implies(antecedent: bool, consequent: bool) -> bool:
    """Logical implication helper (`antecedent => consequent`) usable at runtime and in Z3."""
    return (not antecedent) or bool(consequent)
