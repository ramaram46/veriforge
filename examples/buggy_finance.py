"""Example 1: Buggy FinTech pricing + payout functions for `veriforge verify` / `veriforge repair`."""

from veriforge.contracts import contract, implies


@contract(
    requires=["price >= 0"],
    ensures=[
        "result >= 0",
        "result <= old(price)",
        "implies(discount_pct == 0, result == old(price))",
    ],
    description="Compute discounted price strictly within [0, old(price)].",
)
def apply_discount(price: int, discount_pct: int) -> int:
    discounted = price - (price * discount_pct) // 100
    return discounted
