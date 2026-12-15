"""Counterexample-Guided Auto-Repair (CEGIS) and LLM Repair Backends."""

from __future__ import annotations

import ast
import copy
import os
import re
from dataclasses import dataclass
from typing import Protocol, Sequence

from veriforge.symbolic import Counterexample, VerificationReport, verify_source


@dataclass
class RepairProposal:
    """Candidate repaired code emitted by a repair backend."""

    source: str
    strategy: str
    explanation: str


class RepairBackend(Protocol):
    """Protocol for any neuro-symbolic or LLM-based code repair strategy."""

    name: str

    def propose_repair(
        self,
        source: str,
        report: VerificationReport,
        requires: Sequence[str],
        ensures: Sequence[str],
        description: str,
    ) -> list[RepairProposal]:
        ...


def _extract_code_block(text: str) -> str:
    match = re.search(r"```(?:python)?\s*\n(.*?)```", text, re.DOTALL)
    if match:
        return match.group(1).strip()
    return text.strip()


class LLMRepairBackend:
    """Uses an OpenAI-compatible LLM endpoint to repair code from Z3 counterexamples."""

    def __init__(
        self,
        model: str = "gpt-4o-mini",
        api_key: str | None = None,
        base_url: str | None = None,
    ) -> None:
        self.name = f"LLM({model})"
        self.model = model
        self.api_key = api_key or os.environ.get("OPENAI_API_KEY")
        self.base_url = base_url or os.environ.get("OPENAI_BASE_URL")

    @property
    def available(self) -> bool:
        return bool(self.api_key)

    def propose_repair(
        self,
        source: str,
        report: VerificationReport,
        requires: Sequence[str],
        ensures: Sequence[str],
        description: str,
    ) -> list[RepairProposal]:
        if not self.api_key:
            return []

        from openai import OpenAI

        client_kwargs: dict[str, str] = {"api_key": self.api_key}
        if self.base_url:
            client_kwargs["base_url"] = self.base_url
        client = OpenAI(**client_kwargs)

        cx = report.counterexample
        cx_block = (
            f"Violation kind: {cx.kind}\n"
            f"Violated spec: {cx.spec}\n"
            f"Counterexample inputs: {cx.inputs}\n"
            f"Actual return: {cx.actual_result}\n"
            f"Line: {cx.lineno}\n"
            f"Trace: {cx.path_trace}"
            if cx
            else "\n".join(report.notes)
        )

        prompt = (
            "You are VeriForge's Neuro-Symbolic Repair Agent.\n"
            "Fix the Python function below so that Z3 can mathematically PROVE all contracts.\n"
            "Constraints:\n"
            "- Return ONLY valid Python code (keep the function name, parameters, and @contract decorator if present).\n"
            "- Use only integer/bool/float/str operations, if/elif/else, local assignments, min/max/abs, and return.\n"
            f"Intent: {description or 'Satisfy all contracts'}\n"
            f"Requires: {list(requires)}\n"
            f"Ensures: {list(ensures)}\n\n"
            f"Current code:\n```python\n{source}\n```\n\n"
            f"Z3 Counterexample:\n{cx_block}\n"
        )

        try:
            resp = client.chat.completions.create(
                model=self.model,
                messages=[{"role": "user", "content": prompt}],
                temperature=0.1,
            )
            content = resp.choices[0].message.content or ""
        except Exception:
            return []
        candidate = _extract_code_block(content)
        if not candidate:
            return []
        return [
            RepairProposal(
                source=candidate,
                strategy="llm_counterexample_repair",
                explanation=f"Proposed by {self.name} using Z3 counterexample feedback",
            )
        ]


def _render_module_preserving_decorators(fn_node: ast.FunctionDef) -> str:
    ast.fix_missing_locations(fn_node)
    return ast.unparse(fn_node)


def _find_fn_in_module(module: ast.Module, fn_name: str) -> ast.FunctionDef | None:
    for node in module.body:
        if isinstance(node, ast.FunctionDef) and node.name == fn_name:
            return node
    for node in module.body:
        if isinstance(node, ast.FunctionDef):
            return node
    return None


def _insert_guard_after_docstring(fn_node: ast.FunctionDef, guard_stmt: ast.stmt) -> None:
    insert_idx = 0
    if (
        fn_node.body
        and isinstance(fn_node.body[0], ast.Expr)
        and isinstance(fn_node.body[0].value, ast.Constant)
        and isinstance(fn_node.body[0].value.value, str)
    ):
        insert_idx = 1
    fn_node.body.insert(insert_idx, guard_stmt)


class CEGISRepairBackend:
    """Deterministic Counterexample-Guided Inductive Synthesis & AST Repair Engine.

    Generates structurally sound candidate patches directly from Z3 counterexamples
    and lets Z3 act as the final mathematical arbiter. Works completely offline.
    """

    name = "CEGIS-AST"

    def propose_repair(
        self,
        source: str,
        report: VerificationReport,
        requires: Sequence[str],
        ensures: Sequence[str],
        description: str,
    ) -> list[RepairProposal]:
        cx = report.counterexample
        if cx is None:
            return []

        try:
            tree = ast.parse(source)
        except SyntaxError:
            return []

        fn_node = _find_fn_in_module(tree, report.function_name)
        if fn_node is None:
            return []

        proposals: list[RepairProposal] = []

        if cx.kind == "div_zero":
            proposals.extend(self._repair_div_zero(tree, fn_node, cx, ensures))

        if cx.kind in ("postcondition", "invariant_step", "invariant_base", "assertion", "raise"):
            proposals.extend(self._repair_implication_guards(tree, fn_node, cx, ensures))
            proposals.extend(self._repair_comparison_off_by_one(tree, fn_node, cx))
            proposals.extend(self._repair_bound_clamping(tree, fn_node, cx, ensures))
            proposals.extend(self._repair_negative_input_guard(tree, fn_node, cx, ensures))

        # Deduplicate candidate sources while preserving priority order
        seen: set[str] = {source.strip()}
        unique: list[RepairProposal] = []
        for prop in proposals:
            norm = prop.source.strip()
            if norm not in seen:
                seen.add(norm)
                unique.append(prop)
        return unique

    def _repair_div_zero(
        self,
        tree: ast.Module,
        fn_node: ast.FunctionDef,
        cx: Counterexample,
        ensures: Sequence[str],
    ) -> list[RepairProposal]:
        proposals: list[RepairProposal] = []
        divisors: list[ast.expr] = []
        for node in ast.walk(fn_node):
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
                divisors.append(node.right)

        # Infer fallback values from postconditions like implies(divisor == 0, result == 0)
        fallback_exprs = ["0", "1"]
        for ens in ensures:
            if "result ==" in ens:
                rhs = ens.split("result ==", 1)[1].strip().rstrip(")")
                if rhs and rhs not in fallback_exprs and len(rhs) < 24:
                    fallback_exprs.insert(0, rhs)

        for div_expr in divisors:
            div_src = ast.unparse(div_expr)
            for fb in fallback_exprs:
                new_tree = copy.deepcopy(tree)
                new_fn = _find_fn_in_module(new_tree, fn_node.name)
                if new_fn is None:
                    continue
                guard = ast.parse(f"if ({div_src}) == 0:\n    return {fb}").body[0]
                _insert_guard_after_docstring(new_fn, guard)
                ast.fix_missing_locations(new_tree)
                proposals.append(
                    RepairProposal(
                        source=ast.unparse(new_tree),
                        strategy="div_zero_guard",
                        explanation=f"Added explicit zero-divisor guard `if ({div_src}) == 0: return {fb}`",
                    )
                )
        return proposals

    def _repair_implication_guards(
        self,
        tree: ast.Module,
        fn_node: ast.FunctionDef,
        cx: Counterexample,
        ensures: Sequence[str],
    ) -> list[RepairProposal]:
        """Extract `implies(P, result == V)` from postconditions and synthesize early security/policy guards."""
        proposals: list[RepairProposal] = []
        for ens in ensures:
            try:
                ens_ast = ast.parse(ens, mode="eval").body
            except SyntaxError:
                continue
            if not (
                isinstance(ens_ast, ast.Call)
                and isinstance(ens_ast.func, ast.Name)
                and ens_ast.func.id == "implies"
                and len(ens_ast.args) == 2
            ):
                continue

            antecedent_ast, consequent_ast = ens_ast.args
            ant_src = ast.unparse(antecedent_ast)
            guard_ret: str | None = None

            if (
                isinstance(consequent_ast, ast.Compare)
                and len(consequent_ast.ops) == 1
                and isinstance(consequent_ast.ops[0], ast.Eq)
                and isinstance(consequent_ast.left, ast.Name)
                and consequent_ast.left.id == "result"
            ):
                guard_ret = ast.unparse(consequent_ast.comparators[0])
            elif (
                isinstance(consequent_ast, ast.UnaryOp)
                and isinstance(consequent_ast.op, ast.Not)
                and isinstance(consequent_ast.operand, ast.Name)
                and consequent_ast.operand.id == "result"
            ):
                guard_ret = "False"
            elif isinstance(consequent_ast, ast.Name) and consequent_ast.id == "result":
                guard_ret = "True"

            if guard_ret is None:
                continue

            ant_src = re.sub(r"\bold\(([^)]+)\)", r"\1", ant_src)
            guard_ret = re.sub(r"\bold\(([^)]+)\)", r"\1", guard_ret)

            new_tree = copy.deepcopy(tree)
            new_fn = _find_fn_in_module(new_tree, fn_node.name)
            if new_fn is None:
                continue
            guard = ast.parse(f"if {ant_src}:\n    return {guard_ret}").body[0]
            _insert_guard_after_docstring(new_fn, guard)
            ast.fix_missing_locations(new_tree)
            proposals.append(
                RepairProposal(
                    source=ast.unparse(new_tree),
                    strategy="policy_implication_guard",
                    explanation=f"Enforced invariant guard `if {ant_src}: return {guard_ret}`",
                )
            )
        return proposals

    def _repair_comparison_off_by_one(
        self,
        tree: ast.Module,
        fn_node: ast.FunctionDef,
        cx: Counterexample,
    ) -> list[RepairProposal]:
        """Try toggling strict vs non-strict comparison operators (`<` <-> `<=`, `>` <-> `>=`)."""
        proposals: list[RepairProposal] = []
        swaps: dict[type[ast.cmpop], type[ast.cmpop]] = {
            ast.Lt: ast.LtE,
            ast.LtE: ast.Lt,
            ast.Gt: ast.GtE,
            ast.GtE: ast.Gt,
        }

        # Collect positions of Compare nodes inside fn_node
        positions: list[tuple[int, int, str]] = []
        for idx, node in enumerate(ast.walk(fn_node)):
            if isinstance(node, ast.Compare):
                for op_idx, op in enumerate(node.ops):
                    if type(op) in swaps:
                        positions.append((idx, op_idx, ast.unparse(node)))

        for target_idx, op_idx, orig_expr in positions:
            new_tree = copy.deepcopy(tree)
            new_fn = _find_fn_in_module(new_tree, fn_node.name)
            if new_fn is None:
                continue
            for idx, node in enumerate(ast.walk(new_fn)):
                if idx == target_idx and isinstance(node, ast.Compare):
                    old_op = node.ops[op_idx]
                    node.ops[op_idx] = swaps[type(old_op)]()
                    new_expr = ast.unparse(node)
                    ast.fix_missing_locations(new_tree)
                    proposals.append(
                        RepairProposal(
                            source=ast.unparse(new_tree),
                            strategy="off_by_one_cmp",
                            explanation=f"Adjusted boundary comparison `{orig_expr}` -> `{new_expr}`",
                        )
                    )
                    break
        return proposals

    def _repair_bound_clamping(
        self,
        tree: ast.Module,
        fn_node: ast.FunctionDef,
        cx: Counterexample,
        ensures: Sequence[str],
    ) -> list[RepairProposal]:
        """Synthesize lower/upper clamps from postconditions such as `result >= lo` and `result <= hi`."""
        lower_bounds: list[str] = []
        upper_bounds: list[str] = []

        for ens in ensures:
            try:
                node = ast.parse(ens, mode="eval").body
            except SyntaxError:
                continue
            clauses = node.values if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And) else [node]
            for cl in clauses:
                if not isinstance(cl, ast.Compare):
                    continue
                # Support chained `lo <= result <= hi` as well as single comparisons
                exprs = [cl.left, *cl.comparators]
                for i, op in enumerate(cl.ops):
                    left_e, right_e = exprs[i], exprs[i + 1]
                    if isinstance(left_e, ast.Name) and left_e.id == "result":
                        if isinstance(op, ast.GtE):
                            lower_bounds.append(ast.unparse(right_e))
                        elif isinstance(op, ast.LtE):
                            upper_bounds.append(ast.unparse(right_e))
                    elif isinstance(right_e, ast.Name) and right_e.id == "result":
                        if isinstance(op, ast.LtE):
                            lower_bounds.append(ast.unparse(left_e))
                        elif isinstance(op, ast.GtE):
                            upper_bounds.append(ast.unparse(left_e))

        if not lower_bounds and not upper_bounds:
            return []

        # Strip `old(...)` wrapper inside candidate runtime expressions because parameters are immutable scalars
        def _runtime_expr(s: str) -> str:
            return re.sub(r"\bold\(([^)]+)\)", r"\1", s)

        lower_bounds = [_runtime_expr(b) for b in lower_bounds]
        upper_bounds = [_runtime_expr(b) for b in upper_bounds]

        proposals: list[RepairProposal] = []
        ret_indices: list[int] = [
            idx for idx, n in enumerate(ast.walk(fn_node)) if isinstance(n, ast.Return) and n.value is not None
        ]

        # 1. Clamp individual returns or all non-trivial returns with min/max
        clamp_specs: list[tuple[str, str]] = []
        for lo in lower_bounds:
            for hi in upper_bounds:
                clamp_specs.append((f"min({hi}, max({lo}, {{expr}}))", f"Clamped return within [{lo}, {hi}]"))
        for lo in lower_bounds:
            clamp_specs.append((f"max({lo}, {{expr}})", f"Enforced lower bound `max({lo}, ...)`"))
        for hi in upper_bounds:
            clamp_specs.append((f"min({hi}, {{expr}})", f"Enforced upper bound `min({hi}, ...)`"))

        for tmpl, expl in clamp_specs:
            # Apply to all non-constant returns at once
            new_tree = copy.deepcopy(tree)
            new_fn = _find_fn_in_module(new_tree, fn_node.name)
            if new_fn is None:
                continue
            changed = False
            for node in ast.walk(new_fn):
                if isinstance(node, ast.Return) and node.value is not None:
                    if isinstance(node.value, ast.Constant):
                        continue
                    orig = ast.unparse(node.value)
                    node.value = ast.parse(tmpl.format(expr=orig), mode="eval").body
                    changed = True
            if changed:
                ast.fix_missing_locations(new_tree)
                proposals.append(RepairProposal(source=ast.unparse(new_tree), strategy="bound_clamp", explanation=expl))

            # Also try clamping only the specific return line from counterexample
            if cx.lineno is not None and ret_indices:
                single_tree = copy.deepcopy(tree)
                single_fn = _find_fn_in_module(single_tree, fn_node.name)
                if single_fn is not None:
                    for node in ast.walk(single_fn):
                        if (
                            isinstance(node, ast.Return)
                            and node.value is not None
                            and getattr(node, "lineno", None) == cx.lineno
                        ):
                            orig = ast.unparse(node.value)
                            node.value = ast.parse(tmpl.format(expr=orig), mode="eval").body
                            ast.fix_missing_locations(single_tree)
                            proposals.append(
                                RepairProposal(
                                    source=ast.unparse(single_tree),
                                    strategy="targeted_bound_clamp",
                                    explanation=f"{expl} at line {cx.lineno}",
                                )
                            )
                            break
        return proposals

    def _repair_negative_input_guard(
        self,
        tree: ast.Module,
        fn_node: ast.FunctionDef,
        cx: Counterexample,
        ensures: Sequence[str],
    ) -> list[RepairProposal]:
        """If a counterexample has a negative numeric parameter, try clamping it to 0 or returning safely."""
        proposals: list[RepairProposal] = []
        neg_params = [
            name
            for name, val in cx.inputs.items()
            if isinstance(val, (int, float)) and not isinstance(val, bool) and val < 0
        ]
        if not neg_params:
            return proposals

        for param in neg_params:
            # Candidate A: clamp negative parameter to 0 (`if param < 0: param = 0`)
            new_tree = copy.deepcopy(tree)
            new_fn = _find_fn_in_module(new_tree, fn_node.name)
            if new_fn is not None:
                guard = ast.parse(f"if {param} < 0:\n    {param} = 0").body[0]
                _insert_guard_after_docstring(new_fn, guard)
                ast.fix_missing_locations(new_tree)
                proposals.append(
                    RepairProposal(
                        source=ast.unparse(new_tree),
                        strategy="non_negative_clamp",
                        explanation=f"Clamped negative parameter `{param}` (`if {param} < 0: {param} = 0`)",
                    )
                )

            # Candidate B: return another parameter (e.g. `balance` / `price`) unchanged on negative input
            scalar_params = [a.arg for a in fn_node.args.args if a.arg != param]
            for fallback_var in ["0", *scalar_params]:
                ret_tree = copy.deepcopy(tree)
                ret_fn = _find_fn_in_module(ret_tree, fn_node.name)
                if ret_fn is not None:
                    guard = ast.parse(f"if {param} <= 0:\n    return {fallback_var}").body[0]
                    _insert_guard_after_docstring(ret_fn, guard)
                    ast.fix_missing_locations(ret_tree)
                    proposals.append(
                        RepairProposal(
                            source=ast.unparse(ret_tree),
                            strategy="non_positive_early_return",
                            explanation=f"Added non-positive guard `if {param} <= 0: return {fallback_var}`",
                        )
                    )
        return proposals


def _eliminates_counterexample(
    source: str,
    prev_cx: Counterexample | None,
    requires: Sequence[str],
    ensures: Sequence[str],
    function_name: str,
    allow_raises: bool,
    max_loop_unroll: int,
) -> bool:
    """Check with Z3 whether `source` no longer fails on `prev_cx.inputs`."""
    if prev_cx is None or not prev_cx.inputs:
        return True
    pinned_reqs = list(requires)
    for k, v in prev_cx.inputs.items():
        pinned_reqs.append(f"{k} == {repr(v)}")
    pinned_report = verify_source(
        source,
        requires=pinned_reqs,
        ensures=ensures,
        function_name=function_name,
        allow_raises=allow_raises,
        max_loop_unroll=max_loop_unroll,
    )
    return pinned_report.status == "PROVEN"


def select_best_verified_candidate(
    proposals: Sequence[RepairProposal],
    requires: Sequence[str],
    ensures: Sequence[str],
    function_name: str,
    allow_raises: bool = False,
    max_loop_unroll: int = 16,
    previous_counterexample: Counterexample | None = None,
) -> tuple[RepairProposal, VerificationReport] | None:
    """Evaluate all proposed repairs through Z3, preferring a PROVEN fix or strictly eliminating the counterexample."""
    best_partial: tuple[RepairProposal, VerificationReport] | None = None
    best_score: tuple[int, int, int] = (-1, -10**9, -1)

    for proposal in proposals:
        rep = verify_source(
            proposal.source,
            requires=requires,
            ensures=ensures,
            function_name=function_name,
            allow_raises=allow_raises,
            max_loop_unroll=max_loop_unroll,
        )
        if rep.status == "ERROR":
            continue
        if rep.status == "PROVEN" and not rep.bounded_only:
            return proposal, rep

        kills_cx = int(
            _eliminates_counterexample(
                proposal.source,
                previous_counterexample,
                requires,
                ensures,
                function_name,
                allow_raises,
                max_loop_unroll,
            )
        )
        failed_count = sum(1 for o in rep.obligations if o.status != "PROVEN")
        proven_count = sum(1 for o in rep.obligations if o.status == "PROVEN")
        score = (kills_cx, -failed_count, proven_count)
        if score > best_score:
            best_score = score
            best_partial = (proposal, rep)

    return best_partial
