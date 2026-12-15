"""AST-to-Z3 path-sensitive symbolic execution and formal proof engine."""

from __future__ import annotations

import ast
import hashlib
import inspect
import textwrap
from dataclasses import dataclass, field
from typing import Any, Callable, Sequence

import z3

from veriforge.contracts import ContractSpec


class SymbolicVerificationError(Exception):
    """Raised when input source or unsupported syntax cannot be symbolically verified."""


@dataclass
class SymState:
    """Active symbolic execution path with accumulated path condition and variable map."""

    path_cond: z3.BoolRef
    env: dict[str, z3.ExprRef]
    trace: tuple[str, ...] = ()

    def copy(self) -> SymState:
        return SymState(path_cond=self.path_cond, env=dict(self.env), trace=self.trace)


@dataclass
class ReturnLeaf:
    """Terminated normal execution path returning a symbolic expression."""

    path_cond: z3.BoolRef
    value: z3.ExprRef
    lineno: int
    trace: tuple[str, ...]


@dataclass
class SafetyObligation:
    """Implicit or explicit runtime safety obligation (division-by-zero, assert, raise)."""

    kind: str  # "div_zero" | "assertion" | "raise" | "invariant_base" | "invariant_step"
    description: str
    path_cond: z3.BoolRef
    condition: z3.BoolRef
    lineno: int
    trace: tuple[str, ...] = ()


@dataclass
class Counterexample:
    """Concrete counterexample extracted from Z3 when a proof obligation fails."""

    kind: str
    spec: str
    inputs: dict[str, Any]
    actual_result: Any | None = None
    lineno: int | None = None
    path_trace: list[str] = field(default_factory=list)
    message: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "spec": self.spec,
            "inputs": self.inputs,
            "actual_result": self.actual_result,
            "lineno": self.lineno,
            "path_trace": self.path_trace,
            "message": self.message,
        }


@dataclass
class ObligationResult:
    """Verification outcome for a single proof obligation."""

    name: str
    kind: str
    status: str  # "PROVEN" | "FAILED" | "UNKNOWN"
    detail: str = ""


@dataclass
class VerificationReport:
    """Complete formal verification report and proof certificate for a function."""

    function_name: str
    status: str  # "PROVEN" | "FAILED" | "UNKNOWN" | "ERROR"
    source_hash: str
    z3_version: str
    paths_explored: int
    obligations_checked: int
    bounded_only: bool = False
    requires: list[str] = field(default_factory=list)
    ensures: list[str] = field(default_factory=list)
    obligations: list[ObligationResult] = field(default_factory=list)
    counterexample: Counterexample | None = None
    notes: list[str] = field(default_factory=list)

    @property
    def proven(self) -> bool:
        return self.status == "PROVEN" and not self.bounded_only

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "status": self.status,
            "proven_unbounded": self.proven,
            "bounded_only": self.bounded_only,
            "source_hash": self.source_hash,
            "z3_version": self.z3_version,
            "paths_explored": self.paths_explored,
            "obligations_checked": self.obligations_checked,
            "requires": self.requires,
            "ensures": self.ensures,
            "obligations": [
                {
                    "name": o.name,
                    "kind": o.kind,
                    "status": o.status,
                    "detail": o.detail,
                }
                for o in self.obligations
            ],
            "counterexample": self.counterexample.to_dict() if self.counterexample else None,
            "notes": self.notes,
        }


def _make_z3_var(name: str, type_name: str) -> z3.ExprRef:
    normalized = type_name.strip()
    if normalized == "bool":
        return z3.Bool(name)
    if normalized == "float":
        return z3.Real(name)
    if normalized == "str":
        return z3.String(name)
    return z3.Int(name)


def _annotation_to_type_name(ann: ast.expr | None) -> str:
    if ann is None:
        return "int"
    if isinstance(ann, ast.Name):
        return ann.id
    if isinstance(ann, ast.Constant) and isinstance(ann.value, str):
        return ann.value
    return "int"


def _to_bool(expr: z3.ExprRef) -> z3.BoolRef:
    if z3.is_bool(expr):
        return expr
    if z3.is_int(expr) or z3.is_real(expr):
        return expr != 0
    if z3.is_string(expr):
        return z3.Length(expr) > 0
    raise SymbolicVerificationError(f"Cannot coerce Z3 expression of sort {expr.sort()} to bool")


def _to_arith(expr: z3.ExprRef) -> z3.ArithRef:
    if z3.is_bool(expr):
        return z3.If(expr, z3.IntVal(1), z3.IntVal(0))
    if z3.is_int(expr) or z3.is_real(expr):
        return expr
    raise SymbolicVerificationError(f"Expected numeric expression, got {expr.sort()}")


def _align_numeric(lhs: z3.ExprRef, rhs: z3.ExprRef) -> tuple[z3.ArithRef, z3.ArithRef]:
    a = _to_arith(lhs)
    b = _to_arith(rhs)
    if z3.is_real(a) and z3.is_int(b):
        return a, z3.ToReal(b)
    if z3.is_int(a) and z3.is_real(b):
        return z3.ToReal(a), b
    return a, b


def _is_sat(cond: z3.BoolRef, timeout_ms: int = 2000) -> bool:
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.add(cond)
    return solver.check() == z3.sat


def _z3_value_to_python(val: z3.ExprRef) -> Any:
    if val is None:
        return None
    if z3.is_true(val):
        return True
    if z3.is_false(val):
        return False
    if z3.is_int_value(val):
        return val.as_long()
    if z3.is_rational_value(val):
        frac = val.as_fraction()
        return float(frac) if frac.denominator != 1 else int(frac.numerator)
    if z3.is_string_value(val):
        return val.as_string()
    return str(val)


def _extract_inputs(model: z3.ModelRef, param_syms: dict[str, z3.ExprRef]) -> dict[str, Any]:
    extracted: dict[str, Any] = {}
    for name, sym in param_syms.items():
        val = model.eval(sym, model_completion=True)
        extracted[name] = _z3_value_to_python(val)
    return extracted


def _eval_string_literal_list(node: ast.expr) -> tuple[str, ...]:
    if isinstance(node, (ast.List, ast.Tuple)):
        items: list[str] = []
        for elt in node.elts:
            if not (isinstance(elt, ast.Constant) and isinstance(elt.value, str)):
                raise SymbolicVerificationError("Contract requires/ensures items must be string literals")
            items.append(elt.value)
        return tuple(items)
    raise SymbolicVerificationError("Contract requires/ensures must be a list or tuple of strings")


def extract_contract_from_ast(fn_node: ast.FunctionDef) -> ContractSpec | None:
    """Extract `@contract(...)` metadata directly from a FunctionDef AST without executing code."""
    for dec in fn_node.decorator_list:
        if not isinstance(dec, ast.Call):
            continue
        func = dec.func
        is_contract_dec = (isinstance(func, ast.Name) and func.id == "contract") or (
            isinstance(func, ast.Attribute) and func.attr == "contract"
        )
        if not is_contract_dec:
            continue

        requires: tuple[str, ...] = ()
        ensures: tuple[str, ...] = ()
        description = ""
        allow_raises = False
        max_loop_unroll = 16

        if len(dec.args) >= 1:
            requires = _eval_string_literal_list(dec.args[0])
        if len(dec.args) >= 2:
            ensures = _eval_string_literal_list(dec.args[1])

        for kw in dec.keywords:
            if kw.arg == "requires":
                requires = _eval_string_literal_list(kw.value)
            elif kw.arg == "ensures":
                ensures = _eval_string_literal_list(kw.value)
            elif kw.arg == "description" and isinstance(kw.value, ast.Constant):
                description = str(kw.value.value)
            elif kw.arg == "allow_raises" and isinstance(kw.value, ast.Constant):
                allow_raises = bool(kw.value.value)
            elif kw.arg == "max_loop_unroll" and isinstance(kw.value, ast.Constant):
                max_loop_unroll = int(kw.value.value)

        return ContractSpec(
            requires=requires,
            ensures=ensures,
            description=description,
            allow_raises=allow_raises,
            max_loop_unroll=max_loop_unroll,
        )
    return None


class SymbolicExecutor:
    """Translates Python AST functions and expressions into Z3 constraints."""

    def __init__(self, initial_env: dict[str, z3.ExprRef], allow_raises: bool = False, max_loop_unroll: int = 16):
        self.old_env = dict(initial_env)
        self.allow_raises = allow_raises
        self.max_loop_unroll = max_loop_unroll
        self.safety_checks: list[SafetyObligation] = []
        self.leaves: list[ReturnLeaf] = []
        self.bounded_only = False
        self.notes: list[str] = []
        self._fresh_counter = 0

    def _fresh_var(self, base_name: str, sort: z3.SortRef) -> z3.ExprRef:
        self._fresh_counter += 1
        sym_name = f"__vf_{base_name}_{self._fresh_counter}"
        if sort == z3.BoolSort():
            return z3.Bool(sym_name)
        if sort == z3.RealSort():
            return z3.Real(sym_name)
        if sort == z3.StringSort():
            return z3.String(sym_name)
        return z3.Int(sym_name)

    def compile_expr(
        self,
        node: ast.expr,
        env: dict[str, z3.ExprRef],
        path_cond: z3.BoolRef,
        extra_bindings: dict[str, z3.ExprRef] | None = None,
        record_safety: bool = True,
        trace: tuple[str, ...] = (),
    ) -> z3.ExprRef:
        """Compile a Python AST expression into a Z3 expression under `path_cond`."""
        lookup = dict(env)
        if extra_bindings:
            lookup.update(extra_bindings)

        if isinstance(node, ast.Constant):
            val = node.value
            if isinstance(val, bool):
                return z3.BoolVal(val)
            if isinstance(val, int):
                return z3.IntVal(val)
            if isinstance(val, float):
                return z3.RealVal(str(val))
            if isinstance(val, str):
                return z3.StringVal(val)
            raise SymbolicVerificationError(f"Unsupported constant type: {type(val).__name__}")

        if isinstance(node, ast.Name):
            if node.id == "True":
                return z3.BoolVal(True)
            if node.id == "False":
                return z3.BoolVal(False)
            if node.id in lookup:
                return lookup[node.id]
            raise SymbolicVerificationError(f"Unknown symbol '{node.id}' at line {getattr(node, 'lineno', '?')}")

        if isinstance(node, ast.UnaryOp):
            operand = self.compile_expr(node.operand, env, path_cond, extra_bindings, record_safety, trace)
            if isinstance(node.op, ast.UAdd):
                return _to_arith(operand)
            if isinstance(node.op, ast.USub):
                return -_to_arith(operand)
            if isinstance(node.op, ast.Not):
                return z3.Not(_to_bool(operand))
            raise SymbolicVerificationError(f"Unsupported unary op: {type(node.op).__name__}")

        if isinstance(node, ast.BinOp):
            left = self.compile_expr(node.left, env, path_cond, extra_bindings, record_safety, trace)
            right = self.compile_expr(node.right, env, path_cond, extra_bindings, record_safety, trace)
            lineno = getattr(node, "lineno", 0)
            return self._compile_binop(node.op, left, right, path_cond, lineno, record_safety, trace)

        if isinstance(node, ast.BoolOp):
            is_and = isinstance(node.op, ast.And)
            cur_pc = path_cond
            parts: list[z3.BoolRef] = []
            for value in node.values:
                compiled = _to_bool(
                    self.compile_expr(value, env, cur_pc, extra_bindings, record_safety, trace)
                )
                parts.append(compiled)
                # Preserve Python short-circuit semantics for safety checks in later subexpressions
                cur_pc = z3.And(cur_pc, compiled) if is_and else z3.And(cur_pc, z3.Not(compiled))
            return z3.And(*parts) if is_and else z3.Or(*parts)

        if isinstance(node, ast.Compare):
            cur_left = self.compile_expr(node.left, env, path_cond, extra_bindings, record_safety, trace)
            cur_pc = path_cond
            clauses: list[z3.BoolRef] = []
            for op, comp in zip(node.ops, node.comparators):
                if isinstance(op, (ast.In, ast.NotIn)):
                    clause = self._compile_membership(
                        cur_left, comp, env, cur_pc, extra_bindings, record_safety, trace, negate=isinstance(op, ast.NotIn)
                    )
                    clauses.append(clause)
                    cur_pc = z3.And(cur_pc, clause)
                    continue
                cur_right = self.compile_expr(comp, env, cur_pc, extra_bindings, record_safety, trace)
                clause = self._compile_cmp_op(op, cur_left, cur_right)
                clauses.append(clause)
                cur_pc = z3.And(cur_pc, clause)
                cur_left = cur_right
            return z3.And(*clauses) if len(clauses) > 1 else clauses[0]

        if isinstance(node, ast.IfExp):
            test = _to_bool(self.compile_expr(node.test, env, path_cond, extra_bindings, record_safety, trace))
            body = self.compile_expr(
                node.body, env, z3.And(path_cond, test), extra_bindings, record_safety, trace
            )
            orelse = self.compile_expr(
                node.orelse, env, z3.And(path_cond, z3.Not(test)), extra_bindings, record_safety, trace
            )
            if z3.is_real(body) and z3.is_int(orelse):
                orelse = z3.ToReal(orelse)
            elif z3.is_int(body) and z3.is_real(orelse):
                body = z3.ToReal(body)
            return z3.If(test, body, orelse)

        if isinstance(node, ast.Call):
            return self._compile_call(node, env, path_cond, extra_bindings, record_safety, trace)

        raise SymbolicVerificationError(
            f"Unsupported Python AST expression '{type(node).__name__}' at line {getattr(node, 'lineno', '?')}"
        )

    def _compile_binop(
        self,
        op: ast.operator,
        left: z3.ExprRef,
        right: z3.ExprRef,
        path_cond: z3.BoolRef,
        lineno: int,
        record_safety: bool,
        trace: tuple[str, ...],
    ) -> z3.ExprRef:
        if isinstance(op, ast.Add) and z3.is_string(left) and z3.is_string(right):
            return z3.Concat(left, right)

        a, b = _align_numeric(left, right)
        if isinstance(op, ast.Add):
            return a + b
        if isinstance(op, ast.Sub):
            return a - b
        if isinstance(op, ast.Mult):
            return a * b
        if isinstance(op, ast.Div):
            if record_safety:
                self.safety_checks.append(
                    SafetyObligation(
                        kind="div_zero",
                        description=f"Non-zero divisor check for '/' at line {lineno}",
                        path_cond=path_cond,
                        condition=b != 0,
                        lineno=lineno,
                        trace=trace,
                    )
                )
            ra = z3.ToReal(a) if z3.is_int(a) else a
            rb = z3.ToReal(b) if z3.is_int(b) else b
            return ra / rb
        if isinstance(op, ast.FloorDiv):
            if record_safety:
                self.safety_checks.append(
                    SafetyObligation(
                        kind="div_zero",
                        description=f"Non-zero divisor check for '//' at line {lineno}",
                        path_cond=path_cond,
                        condition=b != 0,
                        lineno=lineno,
                        trace=trace,
                    )
                )
            if z3.is_int(a) and z3.is_int(b):
                # Exact Python floor-division semantics across positive and negative divisors
                if z3.is_int_value(b) and b.as_long() > 0:
                    return a / b
                return z3.If(b > 0, a / b, (-a) / (-b))
            raise SymbolicVerificationError(f"Floor division requires integer operands at line {lineno}")
        if isinstance(op, ast.Mod):
            if record_safety:
                self.safety_checks.append(
                    SafetyObligation(
                        kind="div_zero",
                        description=f"Non-zero divisor check for '%' at line {lineno}",
                        path_cond=path_cond,
                        condition=b != 0,
                        lineno=lineno,
                        trace=trace,
                    )
                )
            if z3.is_int(a) and z3.is_int(b):
                if z3.is_int_value(b) and b.as_long() > 0:
                    return a % b
                return z3.If(b > 0, a % b, -((-a) % (-b)))
            raise SymbolicVerificationError(f"Modulo requires integer operands at line {lineno}")
        if isinstance(op, ast.Pow):
            if z3.is_int_value(b) and 0 <= b.as_long() <= 8:
                exp = b.as_long()
                if exp == 0:
                    return z3.IntVal(1) if z3.is_int(a) else z3.RealVal(1)
                acc = a
                for _ in range(exp - 1):
                    acc = acc * a
                return acc
            return a**b
        raise SymbolicVerificationError(f"Unsupported binary operator: {type(op).__name__}")

    def _compile_membership(
        self,
        target: z3.ExprRef,
        container: ast.expr,
        env: dict[str, z3.ExprRef],
        path_cond: z3.BoolRef,
        extra_bindings: dict[str, z3.ExprRef] | None,
        record_safety: bool,
        trace: tuple[str, ...],
        negate: bool,
    ) -> z3.BoolRef:
        if isinstance(container, (ast.Tuple, ast.List, ast.Set)):
            if not container.elts:
                res = z3.BoolVal(False)
                return z3.Not(res) if negate else res
            checks = [
                self._compile_cmp_op(
                    ast.Eq(),
                    target,
                    self.compile_expr(elt, env, path_cond, extra_bindings, record_safety, trace),
                )
                for elt in container.elts
            ]
            membership = z3.Or(*checks)
            return z3.Not(membership) if negate else membership
        if z3.is_string(target):
            haystack = self.compile_expr(container, env, path_cond, extra_bindings, record_safety, trace)
            if z3.is_string(haystack):
                contains = z3.Contains(haystack, target)
                return z3.Not(contains) if negate else contains
        raise SymbolicVerificationError("Membership 'in' requires a literal tuple/list/set or string")

    def _compile_cmp_op(self, op: ast.cmpop, left: z3.ExprRef, right: z3.ExprRef) -> z3.BoolRef:
        if z3.is_string(left) or z3.is_string(right):
            if not (z3.is_string(left) and z3.is_string(right)):
                raise SymbolicVerificationError("Cannot compare string with non-string value")
            if isinstance(op, ast.Eq):
                return left == right
            if isinstance(op, ast.NotEq):
                return left != right
            raise SymbolicVerificationError(f"Unsupported string comparison: {type(op).__name__}")

        if z3.is_bool(left) and z3.is_bool(right):
            if isinstance(op, ast.Eq):
                return left == right
            if isinstance(op, ast.NotEq):
                return left != right

        a, b = _align_numeric(left, right)
        if isinstance(op, ast.Eq):
            return a == b
        if isinstance(op, ast.NotEq):
            return a != b
        if isinstance(op, ast.Lt):
            return a < b
        if isinstance(op, ast.LtE):
            return a <= b
        if isinstance(op, ast.Gt):
            return a > b
        if isinstance(op, ast.GtE):
            return a >= b
        raise SymbolicVerificationError(f"Unsupported comparison operator: {type(op).__name__}")

    def _compile_call(
        self,
        node: ast.Call,
        env: dict[str, z3.ExprRef],
        path_cond: z3.BoolRef,
        extra_bindings: dict[str, z3.ExprRef] | None,
        record_safety: bool,
        trace: tuple[str, ...],
    ) -> z3.ExprRef:
        if isinstance(node.func, ast.Attribute):
            obj = self.compile_expr(node.func.value, env, path_cond, extra_bindings, record_safety, trace)
            args = [
                self.compile_expr(a, env, path_cond, extra_bindings, record_safety, trace)
                for a in node.args
            ]
            if z3.is_string(obj) and len(args) == 1 and z3.is_string(args[0]):
                if node.func.attr == "startswith":
                    return z3.PrefixOf(args[0], obj)
                if node.func.attr == "endswith":
                    return z3.SuffixOf(args[0], obj)
            raise SymbolicVerificationError(f"Unsupported method call '.{node.func.attr}()'")

        if not isinstance(node.func, ast.Name):
            raise SymbolicVerificationError("Unsupported dynamic function call")

        fn_name = node.func.id
        if fn_name == "old":
            if len(node.args) != 1 or not isinstance(node.args[0], ast.Name):
                raise SymbolicVerificationError("old(...) requires a single variable name")
            var_name = node.args[0].id
            if var_name not in self.old_env:
                raise SymbolicVerificationError(f"Unknown variable '{var_name}' in old(...)")
            return self.old_env[var_name]

        args = [
            self.compile_expr(a, env, path_cond, extra_bindings, record_safety, trace)
            for a in node.args
        ]
        if fn_name == "abs" and len(args) == 1:
            a = _to_arith(args[0])
            return z3.If(a >= 0, a, -a)
        if fn_name == "min" and len(args) >= 2:
            acc = _to_arith(args[0])
            for nxt in args[1:]:
                a, b = _align_numeric(acc, nxt)
                acc = z3.If(a <= b, a, b)
            return acc
        if fn_name == "max" and len(args) >= 2:
            acc = _to_arith(args[0])
            for nxt in args[1:]:
                a, b = _align_numeric(acc, nxt)
                acc = z3.If(a >= b, a, b)
            return acc
        if fn_name == "implies" and len(args) == 2:
            return z3.Implies(_to_bool(args[0]), _to_bool(args[1]))
        if fn_name == "len" and len(args) == 1 and z3.is_string(args[0]):
            return z3.Length(args[0])
        if fn_name == "bool" and len(args) == 1:
            return _to_bool(args[0])
        if fn_name == "int" and len(args) == 1:
            if z3.is_bool(args[0]):
                return z3.If(args[0], z3.IntVal(1), z3.IntVal(0))
            if z3.is_int(args[0]):
                return args[0]
            if z3.is_real(args[0]):
                return z3.ToInt(args[0])
        raise SymbolicVerificationError(f"Unsupported function call '{fn_name}()'")

    def exec_block(self, stmts: Sequence[ast.stmt], states: list[SymState]) -> list[SymState]:
        """Symbolically execute a sequence of Python statements over active path states."""
        active = states
        for stmt in stmts:
            if not active:
                break
            active = self._exec_stmt(stmt, active)
        return active

    def _exec_stmt(self, stmt: ast.stmt, states: list[SymState]) -> list[SymState]:
        if isinstance(stmt, ast.Pass):
            return states

        if isinstance(stmt, ast.Expr):
            # Docstrings or invariant(...) markers
            if isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
                return states
            if (
                isinstance(stmt.value, ast.Call)
                and isinstance(stmt.value.func, ast.Name)
                and stmt.value.func.id == "invariant"
            ):
                return states
            for st in states:
                self.compile_expr(stmt.value, st.env, st.path_cond, trace=st.trace)
            return states

        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                raise SymbolicVerificationError(f"Only single variable assignment is supported (line {stmt.lineno})")
            target = stmt.targets[0].id
            next_states: list[SymState] = []
            for st in states:
                val = self.compile_expr(stmt.value, st.env, st.path_cond, trace=st.trace)
                nxt = st.copy()
                nxt.env[target] = val
                next_states.append(nxt)
            return next_states

        if isinstance(stmt, ast.AnnAssign):
            if not isinstance(stmt.target, ast.Name) or stmt.value is None:
                raise SymbolicVerificationError(f"Unsupported annotated assignment (line {stmt.lineno})")
            target = stmt.target.id
            next_states = []
            for st in states:
                val = self.compile_expr(stmt.value, st.env, st.path_cond, trace=st.trace)
                nxt = st.copy()
                nxt.env[target] = val
                next_states.append(nxt)
            return next_states

        if isinstance(stmt, ast.AugAssign):
            if not isinstance(stmt.target, ast.Name):
                raise SymbolicVerificationError(f"Unsupported augmented assignment target (line {stmt.lineno})")
            target = stmt.target.id
            next_states = []
            for st in states:
                if target not in st.env:
                    raise SymbolicVerificationError(f"Variable '{target}' referenced before assignment")
                rhs = self.compile_expr(stmt.value, st.env, st.path_cond, trace=st.trace)
                new_val = self._compile_binop(stmt.op, st.env[target], rhs, st.path_cond, stmt.lineno, True, st.trace)
                nxt = st.copy()
                nxt.env[target] = new_val
                next_states.append(nxt)
            return next_states

        if isinstance(stmt, ast.Return):
            for st in states:
                if stmt.value is None:
                    raise SymbolicVerificationError(f"Empty return not supported (line {stmt.lineno})")
                val = self.compile_expr(stmt.value, st.env, st.path_cond, trace=st.trace)
                self.leaves.append(ReturnLeaf(path_cond=st.path_cond, value=val, lineno=stmt.lineno, trace=st.trace))
            return []

        if isinstance(stmt, ast.Assert):
            next_states = []
            for st in states:
                cond = _to_bool(self.compile_expr(stmt.test, st.env, st.path_cond, trace=st.trace))
                self.safety_checks.append(
                    SafetyObligation(
                        kind="assertion",
                        description=f"Assertion '{ast.unparse(stmt.test)}' at line {stmt.lineno}",
                        path_cond=st.path_cond,
                        condition=cond,
                        lineno=stmt.lineno,
                        trace=st.trace,
                    )
                )
                narrowed_pc = z3.And(st.path_cond, cond)
                if _is_sat(narrowed_pc):
                    nxt = st.copy()
                    nxt.path_cond = narrowed_pc
                    next_states.append(nxt)
            return next_states

        if isinstance(stmt, ast.Raise):
            if not self.allow_raises:
                for st in states:
                    exc_text = ast.unparse(stmt.exc) if stmt.exc else "Exception"
                    self.safety_checks.append(
                        SafetyObligation(
                            kind="raise",
                            description=f"Unreachable exception check for 'raise {exc_text}' at line {stmt.lineno}",
                            path_cond=st.path_cond,
                            condition=z3.BoolVal(False),
                            lineno=stmt.lineno,
                            trace=st.trace,
                        )
                    )
            return []

        if isinstance(stmt, ast.If):
            test_text = ast.unparse(stmt.test)
            surviving: list[SymState] = []
            for st in states:
                cond = _to_bool(self.compile_expr(stmt.test, st.env, st.path_cond, trace=st.trace))
                then_pc = z3.And(st.path_cond, cond)
                else_pc = z3.And(st.path_cond, z3.Not(cond))

                if _is_sat(then_pc):
                    then_state = SymState(
                        path_cond=then_pc,
                        env=dict(st.env),
                        trace=st.trace + (f"L{stmt.lineno}: {test_text} [True]",),
                    )
                    surviving.extend(self.exec_block(stmt.body, [then_state]))

                if _is_sat(else_pc):
                    else_state = SymState(
                        path_cond=else_pc,
                        env=dict(st.env),
                        trace=st.trace + (f"L{stmt.lineno}: {test_text} [False]",),
                    )
                    if stmt.orelse:
                        surviving.extend(self.exec_block(stmt.orelse, [else_state]))
                    else:
                        surviving.append(else_state)
            return surviving

        if isinstance(stmt, ast.While):
            return self._exec_while(stmt, states)

        if isinstance(stmt, ast.For):
            return self._exec_for(stmt, states)

        raise SymbolicVerificationError(f"Unsupported statement '{type(stmt).__name__}' at line {stmt.lineno}")

    def _extract_loop_invariant(self, body: list[ast.stmt]) -> tuple[ast.expr | None, list[ast.stmt]]:
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Call):
            call = body[0].value
            if isinstance(call.func, ast.Name) and call.func.id == "invariant" and len(call.args) == 1:
                return call.args[0], body[1:]
        return None, body

    def _assigned_vars(self, stmts: Sequence[ast.stmt]) -> set[str]:
        assigned: set[str] = set()
        for node in ast.walk(ast.Module(body=list(stmts), type_ignores=[])):
            if isinstance(node, ast.Assign):
                for t in node.targets:
                    if isinstance(t, ast.Name):
                        assigned.add(t.id)
            elif isinstance(node, (ast.AugAssign, ast.AnnAssign)) and isinstance(node.target, ast.Name):
                assigned.add(node.target.id)
        return assigned

    def _exec_while(self, stmt: ast.While, states: list[SymState]) -> list[SymState]:
        inv_ast, clean_body = self._extract_loop_invariant(stmt.body)
        if inv_ast is not None:
            return self._exec_while_inductive(stmt, inv_ast, clean_body, states)

        # Bounded Model Checking (BMC) fallback when no explicit loop invariant is provided
        current = list(states)
        exited: list[SymState] = []
        loop_text = ast.unparse(stmt.test)
        for step in range(self.max_loop_unroll):
            still_running: list[SymState] = []
            for st in current:
                cond = _to_bool(self.compile_expr(stmt.test, st.env, st.path_cond, trace=st.trace))
                enter_pc = z3.And(st.path_cond, cond)
                exit_pc = z3.And(st.path_cond, z3.Not(cond))
                if _is_sat(exit_pc):
                    exited.append(
                        SymState(
                            path_cond=exit_pc,
                            env=dict(st.env),
                            trace=st.trace + (f"L{stmt.lineno}: while {loop_text} [Exit@{step}]",),
                        )
                    )
                if _is_sat(enter_pc):
                    body_in = SymState(
                        path_cond=enter_pc,
                        env=dict(st.env),
                        trace=st.trace + (f"L{stmt.lineno}: while {loop_text} [Iter#{step + 1}]",),
                    )
                    still_running.extend(self.exec_block(clean_body, [body_in]))
            current = still_running
            if not current:
                break

        if current:
            self.bounded_only = True
            self.notes.append(
                f"Loop at line {stmt.lineno} exceeded bounded unroll ({self.max_loop_unroll}); "
                "add invariant(...) for unbounded proof."
            )
            for st in current:
                cond = _to_bool(self.compile_expr(stmt.test, st.env, st.path_cond, trace=st.trace))
                exit_pc = z3.And(st.path_cond, z3.Not(cond))
                if _is_sat(exit_pc):
                    exited.append(SymState(path_cond=exit_pc, env=dict(st.env), trace=st.trace))
        return exited

    def _exec_while_inductive(
        self,
        stmt: ast.While,
        inv_ast: ast.expr,
        body: list[ast.stmt],
        states: list[SymState],
    ) -> list[SymState]:
        inv_text = ast.unparse(inv_ast)
        modified = self._assigned_vars(body)
        surviving: list[SymState] = []

        for st in states:
            # 1. Base Case: Precondition / reaching path => Invariant holds on entry
            base_inv = _to_bool(self.compile_expr(inv_ast, st.env, st.path_cond, record_safety=False))
            self.safety_checks.append(
                SafetyObligation(
                    kind="invariant_base",
                    description=f"Loop invariant base case '{inv_text}' at line {stmt.lineno}",
                    path_cond=st.path_cond,
                    condition=base_inv,
                    lineno=stmt.lineno,
                    trace=st.trace,
                )
            )

            # 2. Inductive Step: Fresh arbitrary state S' satisfying Inv(S') and Cond(S')
            step_env = dict(st.env)
            for var_name in modified:
                if var_name in step_env:
                    step_env[var_name] = self._fresh_var(var_name, step_env[var_name].sort())
            step_inv = _to_bool(self.compile_expr(inv_ast, step_env, z3.BoolVal(True), record_safety=False))
            step_cond = _to_bool(self.compile_expr(stmt.test, step_env, step_inv, record_safety=False))
            step_pc = z3.And(st.path_cond, step_inv, step_cond)

            post_body_states = self.exec_block(
                body,
                [
                    SymState(
                        path_cond=step_pc,
                        env=step_env,
                        trace=st.trace + (f"L{stmt.lineno}: inductive step ({inv_text})",),
                    )
                ],
            )
            for after in post_body_states:
                preserved_inv = _to_bool(
                    self.compile_expr(inv_ast, after.env, after.path_cond, record_safety=False)
                )
                self.safety_checks.append(
                    SafetyObligation(
                        kind="invariant_step",
                        description=f"Loop invariant inductive preservation '{inv_text}' at line {stmt.lineno}",
                        path_cond=after.path_cond,
                        condition=preserved_inv,
                        lineno=stmt.lineno,
                        trace=after.trace,
                    )
                )

            # 3. Post-Loop Exit State: Fresh state constrained by Inv(S_exit) and Not(Cond(S_exit))
            exit_env = dict(st.env)
            for var_name in modified:
                if var_name in exit_env:
                    exit_env[var_name] = self._fresh_var(f"exit_{var_name}", exit_env[var_name].sort())
            exit_inv = _to_bool(self.compile_expr(inv_ast, exit_env, z3.BoolVal(True), record_safety=False))
            exit_cond = _to_bool(self.compile_expr(stmt.test, exit_env, exit_inv, record_safety=False))
            exit_pc = z3.And(st.path_cond, exit_inv, z3.Not(exit_cond))
            if _is_sat(exit_pc):
                surviving.append(
                    SymState(
                        path_cond=exit_pc,
                        env=exit_env,
                        trace=st.trace + (f"L{stmt.lineno}: loop exit with invariant",),
                    )
                )
        return surviving

    def _exec_for(self, stmt: ast.For, states: list[SymState]) -> list[SymState]:
        if not isinstance(stmt.target, ast.Name):
            raise SymbolicVerificationError(f"Only simple loop variables supported in 'for' at line {stmt.lineno}")
        if not (
            isinstance(stmt.iter, ast.Call)
            and isinstance(stmt.iter.func, ast.Name)
            and stmt.iter.func.id == "range"
        ):
            raise SymbolicVerificationError(f"Only constant 'for i in range(...)' loops are supported at line {stmt.lineno}")
        range_args: list[int] = []
        for arg in stmt.iter.args:
            if isinstance(arg, ast.Constant) and isinstance(arg.value, int):
                range_args.append(arg.value)
            elif isinstance(arg, ast.UnaryOp) and isinstance(arg.op, ast.USub) and isinstance(arg.operand, ast.Constant):
                range_args.append(-int(arg.operand.value))
            else:
                raise SymbolicVerificationError(f"'range(...)' bounds must be integer literals at line {stmt.lineno}")

        values = list(range(*range_args))
        if len(values) > self.max_loop_unroll:
            raise SymbolicVerificationError(
                f"Static range({len(values)}) exceeds max_loop_unroll ({self.max_loop_unroll})"
            )

        var_name = stmt.target.id
        current = list(states)
        for val in values:
            next_iter: list[SymState] = []
            for st in current:
                nxt = st.copy()
                nxt.env[var_name] = z3.IntVal(val)
                next_iter.append(nxt)
            current = self.exec_block(stmt.body, next_iter)
            if not current:
                break
        return current


def _find_target_function(module: ast.Module, function_name: str | None) -> ast.FunctionDef:
    fn_defs = [node for node in module.body if isinstance(node, ast.FunctionDef)]
    if not fn_defs:
        raise SymbolicVerificationError("No function definition found in source code")
    if function_name is None:
        # Prefer first function decorated with @contract, otherwise last top-level function
        for fn in fn_defs:
            if extract_contract_from_ast(fn) is not None:
                return fn
        return fn_defs[-1]
    for fn in fn_defs:
        if fn.name == function_name:
            return fn
    raise SymbolicVerificationError(f"Function '{function_name}' not found in source")


def _check_obligation(
    solver_cond: z3.BoolRef,
    param_syms: dict[str, z3.ExprRef],
    kind: str,
    spec_text: str,
    lineno: int | None,
    trace: tuple[str, ...],
    result_expr: z3.ExprRef | None = None,
    timeout_ms: int = 5000,
) -> tuple[str, Counterexample | None]:
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.add(solver_cond)
    status = solver.check()

    if status == z3.unsat:
        return "PROVEN", None

    if status == z3.unknown:
        return "UNKNOWN", None

    model = solver.model()
    inputs = _extract_inputs(model, param_syms)
    actual_res = _z3_value_to_python(model.eval(result_expr, model_completion=True)) if result_expr is not None else None
    cx = Counterexample(
        kind=kind,
        spec=spec_text,
        inputs=inputs,
        actual_result=actual_res,
        lineno=lineno,
        path_trace=list(trace),
        message=f"{kind} violated on inputs {inputs}"
        + (f" -> returned {actual_res}" if actual_res is not None else ""),
    )
    return "FAILED", cx


def verify_source(
    source: str,
    requires: Sequence[str] | None = None,
    ensures: Sequence[str] | None = None,
    function_name: str | None = None,
    allow_raises: bool | None = None,
    max_loop_unroll: int | None = None,
) -> VerificationReport:
    """Formally verify a Python function from source code using Z3."""
    clean_source = textwrap.dedent(source).strip()
    source_hash = hashlib.sha256(clean_source.encode("utf-8")).hexdigest()[:16]
    z3_ver = z3.get_version_string()

    try:
        module = ast.parse(clean_source)
        fn_node = _find_target_function(module, function_name)
        extracted = extract_contract_from_ast(fn_node)
    except (SyntaxError, SymbolicVerificationError) as exc:
        return VerificationReport(
            function_name=function_name or "<unknown>",
            status="ERROR",
            source_hash=source_hash,
            z3_version=z3_ver,
            paths_explored=0,
            obligations_checked=0,
            notes=[str(exc)],
        )

    eff_requires = list(requires) if requires is not None else (list(extracted.requires) if extracted else [])
    eff_ensures = list(ensures) if ensures is not None else (list(extracted.ensures) if extracted else [])
    eff_allow_raises = allow_raises if allow_raises is not None else (extracted.allow_raises if extracted else False)
    eff_unroll = max_loop_unroll if max_loop_unroll is not None else (extracted.max_loop_unroll if extracted else 16)

    param_syms: dict[str, z3.ExprRef] = {}
    for arg in fn_node.args.args:
        type_name = _annotation_to_type_name(arg.annotation)
        param_syms[arg.arg] = _make_z3_var(arg.arg, type_name)

    executor = SymbolicExecutor(
        initial_env=param_syms,
        allow_raises=eff_allow_raises,
        max_loop_unroll=eff_unroll,
    )

    try:
        pre_clauses: list[z3.BoolRef] = []
        for req_str in eff_requires:
            req_ast = ast.parse(req_str, mode="eval").body
            req_z3 = _to_bool(executor.compile_expr(req_ast, param_syms, z3.BoolVal(True), record_safety=False))
            pre_clauses.append(req_z3)
        pre_cond = z3.And(*pre_clauses) if pre_clauses else z3.BoolVal(True)

        if not _is_sat(pre_cond):
            return VerificationReport(
                function_name=fn_node.name,
                status="ERROR",
                source_hash=source_hash,
                z3_version=z3_ver,
                paths_explored=0,
                obligations_checked=0,
                requires=eff_requires,
                ensures=eff_ensures,
                notes=["Preconditions are contradictory (vacuously unsatisfiable)."],
            )

        initial_state = SymState(path_cond=pre_cond, env=dict(param_syms))
        fallthrough = executor.exec_block(fn_node.body, [initial_state])
        if fallthrough:
            raise SymbolicVerificationError(
                f"Function '{fn_node.name}' can fall off the end without returning a value"
            )

        obligations_results: list[ObligationResult] = []
        first_cx: Counterexample | None = None
        any_unknown = False

        # 1. Check all safety obligations (division by zero, asserts, raises, loop invariants)
        for idx, saf in enumerate(executor.safety_checks, start=1):
            # Invariant inductive steps carry their own self-contained symbolic assumption in path_cond
            base_pc = saf.path_cond if saf.kind == "invariant_step" else z3.And(pre_cond, saf.path_cond)
            violation = z3.And(base_pc, z3.Not(saf.condition))
            verdict, cx = _check_obligation(
                violation,
                param_syms,
                kind=saf.kind,
                spec_text=saf.description,
                lineno=saf.lineno,
                trace=saf.trace,
            )
            obligations_results.append(
                ObligationResult(
                    name=f"safety_{idx}:{saf.kind}",
                    kind=saf.kind,
                    status=verdict,
                    detail=saf.description,
                )
            )
            if verdict == "FAILED" and first_cx is None:
                first_cx = cx
            elif verdict == "UNKNOWN":
                any_unknown = True

        # 2. Check all postconditions across every reachable return leaf
        for p_idx, leaf in enumerate(executor.leaves, start=1):
            for e_idx, ens_str in enumerate(eff_ensures, start=1):
                ens_ast = ast.parse(ens_str, mode="eval").body
                ens_z3 = _to_bool(
                    executor.compile_expr(
                        ens_ast,
                        param_syms,
                        leaf.path_cond,
                        extra_bindings={"result": leaf.value},
                        record_safety=False,
                    )
                )
                violation = z3.And(pre_cond, leaf.path_cond, z3.Not(ens_z3))
                verdict, cx = _check_obligation(
                    violation,
                    param_syms,
                    kind="postcondition",
                    spec_text=ens_str,
                    lineno=leaf.lineno,
                    trace=leaf.trace,
                    result_expr=leaf.value,
                )
                obligations_results.append(
                    ObligationResult(
                        name=f"path_{p_idx}_ensures_{e_idx}",
                        kind="postcondition",
                        status=verdict,
                        detail=f"Line {leaf.lineno}: {ens_str}",
                    )
                )
                if verdict == "FAILED" and first_cx is None:
                    first_cx = cx
                elif verdict == "UNKNOWN":
                    any_unknown = True

        if first_cx is not None:
            final_status = "FAILED"
        elif any_unknown:
            final_status = "UNKNOWN"
        else:
            final_status = "PROVEN"

        return VerificationReport(
            function_name=fn_node.name,
            status=final_status,
            source_hash=source_hash,
            z3_version=z3_ver,
            paths_explored=len(executor.leaves),
            obligations_checked=len(obligations_results),
            bounded_only=executor.bounded_only,
            requires=eff_requires,
            ensures=eff_ensures,
            obligations=obligations_results,
            counterexample=first_cx,
            notes=executor.notes,
        )

    except (SyntaxError, SymbolicVerificationError) as exc:
        return VerificationReport(
            function_name=fn_node.name,
            status="ERROR",
            source_hash=source_hash,
            z3_version=z3_ver,
            paths_explored=len(executor.leaves),
            obligations_checked=0,
            requires=eff_requires,
            ensures=eff_ensures,
            notes=[str(exc)],
        )


def verify_function(fn: Callable[..., Any]) -> VerificationReport:
    """Verify a decorated Python function object directly via `inspect.getsource`."""
    target = getattr(fn, "__veriforge_target__", fn)
    spec: ContractSpec | None = getattr(fn, "__veriforge_contract__", None)
    raw_src = textwrap.dedent(inspect.getsource(target))
    if spec is not None:
        return verify_source(
            raw_src,
            requires=spec.requires,
            ensures=spec.ensures,
            function_name=target.__name__,
            allow_raises=spec.allow_raises,
            max_loop_unroll=spec.max_loop_unroll,
        )
    return verify_source(raw_src, function_name=target.__name__)
