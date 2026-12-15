"""Curated real-world Neuro-Symbolic verification & auto-repair benchmarks."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class BenchmarkCase:
    """A realistic buggy code + formal contract scenario demonstrating Z3 proof & repair."""

    id: str
    title: str
    category: str
    tagline: str
    source: str


BENCHMARKS: dict[str, BenchmarkCase] = {
    "zero_trust_mcp_guard": BenchmarkCase(
        id="zero_trust_mcp_guard",
        title="Zero-Trust MCP Tool Execution Guard",
        category="2026 AI Agent Security Policy",
        tagline="Catches indirect prompt-injection & high-value transfer loopholes in RBAC policy",
        source='''@contract(
    requires=[
        "amount >= 0",
        "role in ('admin', 'operator', 'guest')",
        "trust_level in ('verified', 'untrusted')",
    ],
    ensures=[
        "implies(trust_level == 'untrusted', result == False)",
        "implies(amount > 1000 and not mfa_verified, result == False)",
        "implies(role == 'guest', result == False)",
    ],
    description="Authorize AI agent MCP tool execution under strict Zero-Trust invariants.",
)
def authorize_mcp_transfer(
    role: str,
    trust_level: str,
    amount: int,
    mfa_verified: bool,
    emergency_override: bool,
) -> bool:
    if role == "guest":
        return False
    # BUG 1: emergency_override silently bypasses untrusted source check
    if emergency_override:
        return True
    # BUG 2: admin role bypasses MFA check for amount > 1000
    if role == "admin":
        return True
    if amount > 1000 and not mfa_verified:
        return False
    return True
''',
    ),
    "smart_discount": BenchmarkCase(
        id="smart_discount",
        title="FinTech Pricing & Discount Engine",
        category="Financial Correctness",
        tagline="Prevents negative invoice prices and accidental price inflation on bad discount inputs",
        source='''@contract(
    requires=["price >= 0"],
    ensures=[
        "result >= 0",
        "result <= old(price)",
        "implies(discount_pct == 0, result == old(price))",
    ],
    description="Compute discounted price bounded strictly between 0 and original price.",
)
def apply_discount(price: int, discount_pct: int) -> int:
    # BUG: Unclamped discount_pct > 100 makes result negative, < 0 inflates price!
    discounted = price - (price * discount_pct) // 100
    return discounted
''',
    ),
    "safe_split_payout": BenchmarkCase(
        id="safe_split_payout",
        title="Zero-Crash Treasury Payout Splitter",
        category="Safety & Division-by-Zero",
        tagline="Proves zero division-by-zero crashes and conservation of funds across all splits",
        source='''@contract(
    requires=["total_cents >= 0", "recipients >= 0"],
    ensures=[
        "result >= 0",
        "result <= total_cents",
        "result * recipients <= total_cents",
        "implies(recipients == 0, result == 0)",
    ],
    description="Divide total payout across recipients without ZeroDivisionError or over-allocation.",
)
def split_payout(total_cents: int, recipients: int) -> int:
    # BUG: Crashes when recipients == 0
    return total_cents // recipients
''',
    ),
    "safe_withdraw_balance": BenchmarkCase(
        id="safe_withdraw_balance",
        title="Bank Ledger Withdrawal Invariant",
        category="State & Balance Conservation",
        tagline="Catches negative-amount money-printing exploit and overdraft loopholes",
        source='''@contract(
    requires=["balance >= 0"],
    ensures=[
        "result >= 0",
        "result <= old(balance)",
        "implies(amount <= 0, result == old(balance))",
        "implies(amount > 0 and amount <= old(balance), result == old(balance) - amount)",
    ],
    description="Safely debit ledger balance without overdraft or negative-amount inflation.",
)
def withdraw(balance: int, amount: int) -> int:
    # BUG: Negative `amount` skips `amount > balance` and INCREASES balance!
    if amount > balance:
        return balance
    return balance - amount
''',
    ),
    "rate_limit_tokens": BenchmarkCase(
        id="rate_limit_tokens",
        title="API Gateway Token Bucket Limiter",
        category="Cloud Infrastructure",
        tagline="Guarantees token bucket stays within [0, capacity] under arbitrary bursts",
        source='''@contract(
    requires=["capacity >= 0", "current >= 0", "current <= capacity", "refill >= 0", "cost >= 0"],
    ensures=[
        "result >= 0",
        "result <= capacity",
    ],
    description="Refill tokens up to capacity and deduct request cost safely.",
)
def update_bucket(current: int, refill: int, cost: int, capacity: int) -> int:
    # BUG: Can exceed `capacity` or go negative if `cost` exceeds available tokens
    available = current + refill
    return available - cost
''',
    ),
    "verified_countdown_loop": BenchmarkCase(
        id="verified_countdown_loop",
        title="Inductive Loop Proof (Unbounded n)",
        category="Formal Loop Verification",
        tagline="Proves a while-loop for ALL integers n >= 0 using Z3 inductive invariants",
        source='''@contract(
    requires=["n >= 0"],
    ensures=["result == old(n)"],
    description="Drain counter `i` into `total` with inductive loop invariant across unbounded n.",
)
def drain_counter(n: int) -> int:
    i = n
    total = 0
    # BUG: Off-by-one `i >= 0` iterates one extra time, breaking invariant & returning n + 1!
    while i >= 0:
        invariant(i >= 0 and total >= 0 and total + i == n)
        total = total + 1
        i = i - 1
    return total
''',
    ),
}
