# VeriForge

**Stop trusting AI "vibe coding". Mathematically PROVE and auto-repair Python functions & AI Agent (MCP) policies using Microsoft Z3.**

[![Python 3.11+](https://img.shields.io/badge/python-3.11+-3776AB?logo=python&logoColor=white)](https://www.python.org/)
[![Z3 SMT Solver](https://img.shields.io/badge/solver-Microsoft%20Z3-22c55e)](https://github.com/Z3Prover/z3)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![VeriForge Formal Verification CI](https://github.com/ramaram46/veriforge/actions/workflows/veriforge-ci.yml/badge.svg?branch=main)](https://github.com/ramaram46/veriforge/actions/workflows/veriforge-ci.yml)

> Unit tests only check 3–5 hand-picked inputs. **VeriForge** compiles Python AST + `@contract` specs into path-sensitive Z3 SMT constraints, uncovers **exact mathematical counterexamples** across all infinitely many inputs, and runs a closed-loop **Verify → Counterexample → Auto-Repair** cycle until Z3 issues a **SHA-256 Proof Certificate (`UNSAT`)**.

---

## Why Developers Need This

In 2026, coding agents generate code faster than humans can audit it. Two bugs slip past normal tests every single day:
1. **Boundary & Division Bugs:** `discount_pct = 200` turning an invoice negative (`-1`), or `recipients = 0` crashing treasury payouts.
2. **AI Agent / MCP Authorization Loopholes:** An `emergency_override` or `admin` role silently letting **untrusted prompt-injected inputs** approve high-value actions without MFA.

VeriForge catches **both** mathematically in milliseconds — and auto-repairs them.

---

## Live Example: Catching & Fixing an MCP Security Loophole in 3 Rounds

Given `examples/agent_policy.py`:

```python
@contract(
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
)
def authorize_mcp_transfer(role: str, trust_level: str, amount: int, mfa_verified: bool, emergency_override: bool) -> bool:
    if role == "guest":
        return False
    if emergency_override:  # BUG 1: Bypasses untrusted source check!
        return True
    if role == "admin":     # BUG 2: Bypasses MFA check for amount > 1000!
        return True
    if amount > 1000 and not mfa_verified:
        return False
    return True
```

Running `python -m veriforge.cli demo zero_trust_mcp_guard`:

```text
--- Round 1 (76.6 ms) ---
  Function: authorize_mcp_transfer  Status: [FAILED]
  Counterexample (postcondition): implies(trust_level == 'untrusted', result == False)
    Inputs: {'role': 'admin', 'trust_level': 'untrusted', 'amount': 0, 'mfa_verified': False, 'emergency_override': True}
    Returned: True

--- Round 2 (64.5 ms) ---
  Applied Repair [policy_implication_guard]: Enforced invariant guard `if trust_level == 'untrusted': return False`
  Function: authorize_mcp_transfer  Status: [FAILED]
  Counterexample (postcondition): implies(amount > 1000 and not mfa_verified, result == False)
    Inputs: {'role': 'operator', 'trust_level': 'verified', 'amount': 1001, 'mfa_verified': False, 'emergency_override': True}
    Returned: True

--- Round 3 (72.0 ms) ---
  Applied Repair [policy_implication_guard]: Enforced invariant guard `if amount > 1000 and (not mfa_verified): return False`
  Function: authorize_mcp_transfer  Status: [PROVEN]

Proof Certificate Issued: VF-D99CFF2FEF83
  Guaranteed UNSAT across 6 symbolic paths / 18 obligations (2 repair round(s)).
  Concrete Replay on Earlier Counterexamples:
    - Round 1 inputs: buggy=True -> proven_fixed=False
    - Round 2 inputs: buggy=True -> proven_fixed=False
```

---

## Architecture

```mermaid
flowchart LR
    A["Python + @contract AST"] --> B["Path-Sensitive Symbolic Executor"]
    B --> C{"Microsoft Z3 SMT Solver"}
    C -- "SAT (Bug Found)" --> D["Exact Counterexample + Path Trace"]
    D --> E["CEGIS AST / Optional LLM Repair Agent"]
    E --> B
    C -- "UNSAT (Zero Counterexamples)" --> F["SHA-256 Proof Certificate"]
```

---

## Interactive Web Studio

![VeriForge Live Demo](docs/veriforge-demo.gif)

<details>
<summary>High-resolution screenshot of 3-round MCP Security Auto-Repair &amp; Proof Certificate</summary>

![VeriForge Web Studio](docs/studio-preview.png)

</details>

---

## 10-Second Quickstart

```bash
python -m venv .venv
source .venv/bin/activate
pip install -e . pytest

# 1. Watch all 6 Neuro-Symbolic showcases (MCP Security, FinTech, Inductive Loops)
python -m veriforge.cli demo

# 2. Verify a single file (returns exit code 1 if Z3 finds any counterexample)
python -m veriforge.cli verify examples/agent_policy.py

# 3. Verify + Auto-Repair until Z3 proves UNSAT
python -m veriforge.cli repair examples/buggy_finance.py

# 4. Launch the VeriForge Web Studio at http://127.0.0.1:8000
python -m veriforge.cli serve
```

### Optional Hybrid LLM Mode
VeriForge works **100% offline** via its deterministic CEGIS AST Repair engine (`CEGISRepairBackend`). To enable an OpenAI-compatible LLM alongside CEGIS:

```bash
export OPENAI_API_KEY="sk-..."
python -m veriforge.cli repair examples/buggy_finance.py --llm
```

---

## Built-in Verification Capabilities

- **Path-Sensitive Execution**: Full `if/elif/else` branching, short-circuit boolean guards (`d != 0 and x // d > 0`), and `old(var)` pre-state references.
- **Exact Python Semantics**: Faithful Python floor division (`//`) and modulo (`%`) for both positive and negative divisors, plus automatic division-by-zero and unreachable `assert`/`raise` safety checks.
- **Inductive Loop Verification**: Unbounded proofs across all `n >= 0` via `invariant(...)` (base case + inductive step + post-loop exit), plus bounded model checking (`max_loop_unroll`) for unannotated loops.
- **Data Types**: `int`, `bool`, `float` (`z3.Real`), and `str` (`z3.String`, `in (...)`, `startswith`, `endswith`).
- **Cryptographic Proof Certificates**: Issues a `SHA-256` certificate and replays every discovered counterexample against the repaired Python function.

---

## Project Structure

```text
veriforge/
├── veriforge/
│   ├── contracts.py      # @contract, invariant, old, implies primitives
│   ├── symbolic.py       # Python AST -> Path-sensitive Symbolic Execution -> Z3
│   ├── repair.py         # Deterministic CEGIS AST Repair + LLMRepairBackend
│   ├── engine.py         # Closed-loop ProofEngine + SHA-256 Proof Certificates
│   ├── benchmarks.py     # 6 real-world FinTech, Security & Loop scenarios
│   ├── cli.py            # CLI: demo, verify, repair, serve
│   └── server.py         # FastAPI backend + Web Studio UI
├── examples/
│   ├── agent_policy.py   # MCP tool execution policy with RBAC loopholes
│   └── buggy_finance.py  # Discount calculation violating price invariants
├── tests/                # 23 unit, end-to-end & API tests
└── .github/workflows/    # GitHub Actions formal verification CI
```

## Contributing & License

Pull requests welcome! Run `pytest -v` before opening a PR. Released under the [MIT License](LICENSE).
