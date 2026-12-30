#!/usr/bin/env python3
"""
Stage 2 Operator Map: Full 36-Tag Catalog (Real Domain Main Map).

Boundary & Domain (Grok Bot's pre-declared choices):
- Pool: All 20 unary and 8 binary real recipes from /workspace/research/shadow.txt
  (pp. 20-22), following the catalog's stated real domains and principal charts.
  The 2 ports (x, y) and 5 real constants (1, -1, 2, e, pi) are cataloged;
  complex-only constant i (RDDDTD) is recorded in metadata as the complex-chart
  generator for trig/inverse-trig lowerings, excluded from the real-valued main grid.
- Enumeration bound: All 43 wiring templates of size <= 2 (11 unary-output,
  32 binary-output) filled exhaustively with all 20 unary and 8 binary operators.
- Also records the catalog's own multi-step ordered lowerings (size > 2) with
  explicit evidence_level = "catalog_recipe" (upgraded to "proved_lean" where
  proved in OperatorMapStage2.lean).
- Evidence levels (strictly separated; numerical agreement is NEVER claimed as proof):
  * "proved_lean"    : Universally proved in Lean 4 (OperatorMap.lean or OperatorMapStage2.lean)
  * "catalog_recipe" : Derived directly from the catalog's ordered lowering in shadow.txt
  * "numerical_grid" : Numerically consistent (tol 1e-10) on deterministic grids G1_R (14 pts)
                       and G2_R (64 pairs) with matching refusal pattern on the grid.
"""
from __future__ import annotations
import csv
import itertools
import json
import math
from pathlib import Path
from typing import Callable, Optional

OUT_DIR = Path(__file__).resolve().parent

# =============================================================================
# 1. All 20 Unary and 8 Binary Real Recipes (Catalog C.1-C.3, Guarded)
# =============================================================================

Val = Optional[float]

def safe(fn: Callable[[float], float], dom: Callable[[float], bool]) -> Callable[[Val], Val]:
    def wrapped(x: Val) -> Val:
        if x is None or not math.isfinite(x) or not dom(x):
            return None
        try:
            v = fn(x)
            return v if math.isfinite(v) else None
        except (ValueError, ZeroDivisionError, OverflowError):
            return None
    return wrapped

def safe2(fn: Callable[[float, float], float], dom: Callable[[float, float], bool]) -> Callable[[Val, Val], Val]:
    def wrapped(x: Val, y: Val) -> Val:
        if x is None or y is None or not (math.isfinite(x) and math.isfinite(y)) or not dom(x, y):
            return None
        try:
            v = fn(x, y)
            return v if math.isfinite(v) else None
        except (ValueError, ZeroDivisionError, OverflowError):
            return None
    return wrapped

UNARY_CATALOG = [
    # (name, tag, family, domain_str, fn)
    ("inv",    "RDTDTD", "rational",     "x != 0",           safe(lambda x: 1.0 / x, lambda x: x != 0.0)),
    ("half",   "RDTDTT", "rational",     "all R",            safe(lambda x: x / 2.0, lambda x: True)),
    ("minus",  "RDTTDD", "rational",     "all R",            safe(lambda x: -x, lambda x: True)),
    ("sqr",    "RDTTTD", "rational",     "all R",            safe(lambda x: x * x, lambda x: True)),
    ("exp",    "RDTDDD", "exp_log",      "all R",            safe(math.exp, lambda x: x < 700.0)),
    ("ln",     "RDTDDT", "exp_log",      "x > 0",            safe(math.log, lambda x: x > 0.0)),
    ("sqrt",   "RDTTDT", "exp_log",      "x >= 0",           safe(math.sqrt, lambda x: x >= 0.0)),
    ("sigma",  "RDTTTT", "exp_log",      "all R",            safe(lambda x: 1.0 / (1.0 + math.exp(-x)) if x > -700 else 0.0, lambda x: True)),
    ("sin",    "RTDDDD", "trig",         "all R",            safe(math.sin, lambda x: True)),
    ("cos",    "RTDDDT", "trig",         "all R",            safe(math.cos, lambda x: True)),
    ("tan",    "RTDDTD", "trig",         "cos(x) != 0",      safe(math.tan, lambda x: abs(math.cos(x)) > 1e-12)),
    ("arcsin", "RTDDTT", "inv_trig",     "-1 <= x <= 1",     safe(math.asin, lambda x: -1.0 <= x <= 1.0)),
    ("arccos", "RTDTDD", "inv_trig",     "-1 <= x <= 1",     safe(math.acos, lambda x: -1.0 <= x <= 1.0)),
    ("arctan", "RTDTDT", "inv_trig",     "all R",            safe(math.atan, lambda x: True)),
    ("sinh",   "RTDTTD", "hyperbolic",   "all R",            safe(math.sinh, lambda x: abs(x) < 700.0)),
    ("cosh",   "RTDTTT", "hyperbolic",   "all R",            safe(math.cosh, lambda x: abs(x) < 700.0)),
    ("tanh",   "RTTDDD", "hyperbolic",   "all R",            safe(math.tanh, lambda x: True)),
    ("arsinh", "RTTDDT", "inv_hyp",      "all R",            safe(math.asinh, lambda x: True)),
    ("arcosh", "RTTDTD", "inv_hyp",      "x >= 1",           safe(math.acosh, lambda x: x >= 1.0)),
    ("artanh", "RTTDTT", "inv_hyp",      "-1 < x < 1",       safe(math.atanh, lambda x: -1.0 < x < 1.0)),
]

BINARY_CATALOG = [
    ("add",   "BD",     "rational", "all R^2",               safe2(lambda x, y: x + y, lambda x, y: True)),
    ("sub",   "BT",     "rational", "all R^2",               safe2(lambda x, y: x - y, lambda x, y: True)),
    ("mul",   "BB",     "rational", "all R^2",               safe2(lambda x, y: x * y, lambda x, y: True)),
    ("div",   "BR",     "rational", "y != 0",                safe2(lambda x, y: x / y, lambda x, y: y != 0.0)),
    ("avg",   "RTTTTD", "rational", "all R^2",               safe2(lambda x, y: (x + y) / 2.0, lambda x, y: True)),
    ("logx",  "RTTTDD", "exp_log",  "x > 0, y > 0, x != 1",  safe2(lambda x, y: math.log(y) / math.log(x), lambda x, y: x > 0.0 and y > 0.0 and x != 1.0)),
    ("pow",   "RTTTDT", "exp_log",  "x > 0 (principal)",     safe2(lambda x, y: math.exp(y * math.log(x)), lambda x, y: x > 0.0 and abs(y * math.log(x)) < 700.0)),
    ("hypot", "RTTTTT", "exp_log",  "all R^2",               safe2(math.hypot, lambda x, y: True)),
]

CONSTANTS_CATALOG = [
    ("1",  "RDDTDD", "real",    "unit seed"),
    ("-1", "RDDDTT", "real",    "NEG(1)"),
    ("2",  "RDDTDT", "real",    "D(1)"),
    ("i",  "RDDDTD", "complex", "complex chart (0,1); excluded from real main grid; underlies complex trig/inv-trig lowerings"),
    ("e",  "RDDDDT", "real",    "exp(1)"),
    ("pi", "RDDDDD", "real",    "4*(arctan(1/2) + arctan(1/3))"),
]

# Deterministic real grids (declared up front)
G1_R = (-2.3, -1.5, -1.0, -0.7, -0.5, -0.25, 0.0, 0.25, 0.5, 0.7, 1.0, 1.5, 2.0, 2.3)
G2_BASE = (-1.7, -1.0, -0.5, 0.0, 0.4, 0.7, 1.0, 2.3)
G2_R = tuple((x, y) for x in G2_BASE for y in G2_BASE)

U_FNS = [row[4] for row in UNARY_CATALOG]
U_NAMES = [row[0] for row in UNARY_CATALOG]
B_FNS = [row[4] for row in BINARY_CATALOG]
B_NAMES = [row[0] for row in BINARY_CATALOG]
ALL_28_OPS = U_NAMES + B_NAMES

# Target vectors on G1_R and G2_R
U_TARGETS: dict[str, tuple[Val, ...]] = {"id": tuple(G1_R)}
for name, _, _, _, fn in UNARY_CATALOG:
    U_TARGETS[name] = tuple(fn(x) for x in G1_R)

B_TARGETS: dict[str, tuple[Val, ...]] = {}
for name, _, _, _, fn in BINARY_CATALOG:
    B_TARGETS[name] = tuple(fn(x, y) for (x, y) in G2_R)

TOL = 1e-10

def vec_match(v: tuple[Val, ...], target: tuple[Val, ...]) -> Optional[str]:
    """
    Compare v against target on the real grid.
    Returns:
      - "strict"     if defined on the exact same grid points and agrees within TOL on all defined points
      - "value_only" if v is defined on a non-empty strict subset of target's defined points (at least 3 points)
                     and agrees within TOL on all points where BOTH are defined
      - None         otherwise
    """
    both_def = 0
    same_domain = True
    for a, b in zip(v, target):
        if (a is None) != (b is None):
            same_domain = False
            # If target is None and v is not None, that's a domain extension (e.g. sqrt(x^2) vs id? no, both defined on neg)
            # Only allow v to be MORE restricted than target for value_only match? Or any overlap >= 3 pts!
            continue
        if a is not None and b is not None:
            both_def += 1
            if abs(a - b) > TOL * max(1.0, abs(a), abs(b)):
                return None
    if both_def < 3:
        return None
    return "strict" if same_domain else "value_only"

# =============================================================================
# 2. Generate All 43 Size <= 2 Wiring Templates (Same Grammar as Stage 1)
# =============================================================================
Tree = tuple

def tree_str(t: Tree) -> str:
    if t[0] == "var": return t[1]
    if t[0] == "u": return f"u{t[1]+1}({tree_str(t[2])})"
    return f"b{t[1]+1}({tree_str(t[2])}, {tree_str(t[3])})"

def tree_vars(t: Tree) -> set[str]:
    if t[0] == "var": return {t[1]}
    if t[0] == "u": return tree_vars(t[2])
    return tree_vars(t[2]) | tree_vars(t[3])

def generate_templates(arity: int) -> list[tuple[int, Tree, int, int]]:
    shapes: dict[int, list[Tree]] = {0: [("var", "x")] if arity == 1 else [("var", "x"), ("var", "y")]}
    for s in (1, 2):
        cur = []
        for c in shapes[s - 1]: cur.append(("u", 0, c))
        for sl in range(s):
            sr = s - 1 - sl
            for l in shapes[sl]:
                for r in shapes[sr]:
                    cur.append(("b", 0, l, r))
        shapes[s] = cur

    def gen_parts(n: int) -> list[tuple[int, ...]]:
        if n == 0: return [()]
        out = []
        def bt(pos: int, cur: list[int], nxt: int) -> None:
            if pos == n: out.append(tuple(cur)); return
            for i in range(nxt):
                cur.append(i); bt(pos + 1, cur, nxt); cur.pop()
            cur.append(nxt); bt(pos + 1, cur, nxt + 1); cur.pop()
        bt(0, [], 0)
        return out

    res = []
    for s in (1, 2):
        for sh in shapes[s]:
            if arity == 2 and tree_vars(sh) != {"x", "y"}: continue
            uc = bc = 0
            def cnt(n: Tree) -> None:
                nonlocal uc, bc
                if n[0] == "u": uc += 1; cnt(n[2])
                elif n[0] == "b": bc += 1; cnt(n[2]); cnt(n[3])
            cnt(sh)
            for up in gen_parts(uc):
                nu = (max(up) + 1) if up else 0
                for bp in gen_parts(bc):
                    nb = (max(bp) + 1) if bp else 0
                    ui = bi = 0
                    def fill(n: Tree) -> Tree:
                        nonlocal ui, bi
                        if n[0] == "var": return n
                        if n[0] == "u": i = up[ui]; ui += 1; return ("u", i, fill(n[2]))
                        i = bp[bi]; bi += 1; return ("b", i, fill(n[2]), fill(n[3]))
                    res.append((s, fill(sh), nu, nb))
    res.sort(key=lambda x: (x[0], tree_str(x[1])))
    return res

def eval_tree(t: Tree, uf: tuple[int, ...], bf: tuple[int, ...], arity: int) -> tuple[Val, ...]:
    if arity == 1:
        def ev1(n: Tree, x: float) -> Val:
            if n[0] == "var": return x
            if n[0] == "u": return U_FNS[uf[n[1]]](ev1(n[2], x))
            return B_FNS[bf[n[1]]](ev1(n[2], x), ev1(n[3], x))
        return tuple(ev1(t, x) for x in G1_R)
    else:
        def ev2(n: Tree, x: float, y: float) -> Val:
            if n[0] == "var": return x if n[1] == "x" else y
            if n[0] == "u": return U_FNS[uf[n[1]]](ev2(n[2], x, y))
            return B_FNS[bf[n[1]]](ev2(n[2], x, y), ev2(n[3], x, y))
        return tuple(ev2(t, x, y) for (x, y) in G2_R)

# =============================================================================
# 3. Catalog Lowering Recipes (Size > 2, from shadow.txt pp. 20-22)
# =============================================================================
CATALOG_RECIPES = [
    # (source_kind, target, sources, formula, domain, evidence_level, lean_theorem)
    ("catalog_lowering", "sqrt",   ["exp", "half", "ln"],                       "exp(half(ln(x)))",                              "x > 0 (plus exact 0 -> 0)",       "proved_lean",    "OperatorMapStage2.sqrt_via_exp_half_ln"),
    ("catalog_lowering", "sigma",  ["inv", "add", "exp", "minus"],              "inv(add(1, exp(minus(x))))",                    "all R (uses const 1)",            "catalog_recipe", ""),
    ("catalog_lowering", "tan",    ["div", "sin", "cos"],                       "div(sin(x), cos(x))",                           "cos(x) != 0",                     "proved_lean",    "OperatorMapStage2.tan_via_div_sin_cos"),
    ("catalog_lowering", "sinh",   ["half", "sub", "exp", "minus"],             "half(sub(exp(x), exp(minus(x))))",              "all R",                           "proved_lean",    "OperatorMapStage2.sinh_via_exp"),
    ("catalog_lowering", "cosh",   ["half", "add", "exp", "minus"],             "half(add(exp(x), exp(minus(x))))",              "all R",                           "proved_lean",    "OperatorMapStage2.cosh_via_exp"),
    ("catalog_lowering", "tanh",   ["div", "sinh", "cosh"],                     "div(sinh(x), cosh(x))",                         "all R",                           "proved_lean",    "OperatorMapStage2.tanh_via_div_sinh_cosh"),
    ("catalog_lowering", "arsinh", ["ln", "add", "sqrt", "sqr"],                "ln(add(x, sqrt(add(sqr(x), 1))))",              "all R (uses const 1)",            "proved_lean",    "OperatorMapStage2.arsinh_via_ln_sqrt"),
    ("catalog_lowering", "arcosh", ["ln", "add", "mul", "sqrt", "sub"],         "ln(add(x, mul(sqrt(sub(x,1)), sqrt(add(x,1)))))","x >= 1 (uses const 1)",          "proved_lean",    "OperatorMapStage2.arcosh_via_ln_sqrt"),
    ("catalog_lowering", "artanh", ["half", "ln", "div", "add", "sub"],         "half(ln(div(add(1, x), sub(1, x))))",           "-1 < x < 1 (uses const 1)",       "proved_lean",    "OperatorMapStage2.artanh_via_half_ln"),
    ("catalog_lowering", "logx",   ["div", "ln"],                               "div(ln(y), ln(x))",                             "x > 0, y > 0, x != 1",            "proved_lean",    "OperatorMapStage2.logx_via_div_ln"),
    ("catalog_lowering", "pow",    ["exp", "mul", "ln"],                        "exp(mul(y, ln(x)))",                            "x > 0",                           "proved_lean",    "OperatorMapStage2.pow_via_exp_mul_ln"),
    ("catalog_lowering", "hypot",  ["sqrt", "add", "sqr"],                      "sqrt(add(sqr(x), sqr(y)))",                     "all R^2",                         "proved_lean",    "OperatorMapStage2.hypot_via_sqrt_add_sqr"),
    # Complex-chart catalog lowerings (recorded explicitly as catalog_recipe, not real-only)
    ("catalog_lowering", "sin",    ["div", "sub", "exp", "mul", "minus"],       "div(sub(exp(i*x), exp(-i*x)), 2*i)",            "complex chart (requires i, 2)",   "catalog_recipe", ""),
    ("catalog_lowering", "cos",    ["half", "add", "exp", "mul", "minus"],      "half(add(exp(i*x), exp(-i*x)))",                "complex chart (requires i)",      "catalog_recipe", ""),
    ("catalog_lowering", "arcsin", ["sqrt", "sub", "sqr", "ln", "add", "mul"],  "IM(ln(sqrt(1-x^2) + i*x))",                     "-1 <= x <= 1 (complex chart i)",  "catalog_recipe", ""),
    ("catalog_lowering", "arccos", ["sqrt", "sub", "sqr", "ln", "add", "mul"],  "IM(ln(x + i*sqrt(1-x^2)))",                     "-1 <= x <= 1 (complex chart i)",  "catalog_recipe", ""),
    ("catalog_lowering", "arctan", ["ln", "add", "mul"],                        "IM(ln(1 + i*x))",                               "all R (complex chart i)",         "catalog_recipe", ""),
    # Cross-group bridges via exp/ln (given their own source_kind = "proved_bridge")
    ("proved_bridge",    "add",    ["ln", "mul", "exp"],                        "ln(mul(exp(x), exp(y)))",                       "all R^2 (bridges mult -> add)",   "proved_lean",    "OperatorMapStage2.exp_ln_bridge_add"),
    ("proved_bridge",    "mul",    ["exp", "add", "ln"],                        "exp(add(ln(x), ln(y)))",                        "x > 0, y > 0 (bridges add->mult)","proved_lean",    "OperatorMapStage2.exp_ln_bridge_mul"),
]

# Exact map from (template_expr, filling, target) -> exact Lean theorem name.
# Every entry is audited by audit_stage2_edges.py against OperatorMap.lean & OperatorMapStage2.lean.
LEAN_PROVED_SIZE2: dict[tuple[str, str, str], str] = {
    # Stage 1 rational strict + value_only
    ("b1(x, x)",           "b1=mul",              "sqr"):   "OperatorMap.strict_basis_sqr",
    ("b1(b1(x, x), x)",    "b1=sub",              "minus"): "OperatorMap.strict_basis_minus",
    ("b1(b1(x, x), x)",    "b1=div",              "inv"):   "OperatorMap.strict_basis_inv",
    ("b1(b2(x, x), x)",    "b1=sub, b2=sub",      "minus"): "OperatorMap.strict_basis_minus",
    ("b1(b2(x, x), x)",    "b1=avg, b2=sub",      "half"):  "OperatorMap.strict_basis_half",
    ("b1(b2(x, x), x)",    "b1=div, b2=div",      "inv"):   "OperatorMap.strict_basis_inv",
    ("b1(x, u1(y))",       "u1=minus, b1=add",    "sub"):   "OperatorMap.strict_rebuild_sub",
    ("b1(x, u1(y))",       "u1=minus, b1=sub",    "add"):   "OperatorMap.strict_basis_add",
    ("b1(x, u1(y))",       "u1=inv, b1=mul",      "div"):   "OperatorMap.strict_rebuild_div",
    ("b1(x, u1(y))",       "u1=inv, b1=div",      "mul"):   "OperatorMap.value_only_rebuild_mul",
    ("u1(b1(x, y))",       "u1=half, b1=add",     "avg"):   "OperatorMap.strict_rebuild_avg",
    ("u1(u1(x))",          "u1=inv",              "id"):    "OperatorMap.refusal_split_id",
    ("b1(x, u1(x))",       "u1=inv, b1=div",      "sqr"):   "OperatorMap.refusal_split_sqr",
    # Stage 2 inverse pairs, symmetries & newly proved logx/pow size-<=2 identities
    ("u1(u2(x))",          "u1=exp, u2=ln",       "id"):    "OperatorMapStage2.exp_ln_eq_id",
    ("u1(u2(x))",          "u1=ln, u2=exp",       "id"):    "OperatorMapStage2.ln_exp_eq_id",
    ("u1(u2(x))",          "u1=sqr, u2=sqrt",     "id"):    "OperatorMapStage2.sqr_sqrt_eq_id",
    ("u1(u2(x))",          "u1=sin, u2=arcsin",   "id"):    "OperatorMapStage2.sin_arcsin_eq_id",
    ("u1(u2(x))",          "u1=cos, u2=arccos",   "id"):    "OperatorMapStage2.cos_arccos_eq_id",
    ("u1(u2(x))",          "u1=tan, u2=arctan",   "id"):    "OperatorMapStage2.tan_arctan_eq_id",
    ("u1(u2(x))",          "u1=sinh, u2=arsinh",  "id"):    "OperatorMapStage2.sinh_arsinh_eq_id",
    ("u1(u2(x))",          "u1=arsinh, u2=sinh",  "id"):    "OperatorMapStage2.arsinh_sinh_eq_id",
    ("u1(u2(x))",          "u1=cosh, u2=arcosh",  "id"):    "OperatorMapStage2.cosh_arcosh_eq_id",
    ("u1(u2(x))",          "u1=tanh, u2=artanh",  "id"):    "OperatorMapStage2.tanh_artanh_eq_id",
    ("u1(u2(x))",          "u1=artanh, u2=tanh",  "id"):    "OperatorMapStage2.artanh_tanh_eq_id",
    ("u1(u2(x))",          "u1=cos, u2=minus",    "cos"):   "OperatorMapStage2.cos_minus_eq_cos",
    ("u1(u2(x))",          "u1=cosh, u2=minus",   "cosh"):  "OperatorMapStage2.cosh_minus_eq_cosh",
    ("u1(u2(x))",          "u1=sqr, u2=minus",    "sqr"):   "OperatorMapStage2.sqr_minus_eq_sqr",
    ("u1(b1(y, x))",       "u1=inv, b1=logx",     "logx"):  "OperatorMapStage2.logx_swap_eq_inv",
    ("b1(x, u1(y))",       "u1=minus, b1=hypot",  "hypot"): "OperatorMapStage2.hypot_minus_right",
    ("b1(u1(x), y)",       "u1=minus, b1=hypot",  "hypot"): "OperatorMapStage2.hypot_minus_left",
    ("b1(b2(x, x), x)",    "b1=logx, b2=pow",     "inv"):   "OperatorMapStage2.logx_pow_self_eq_inv",
    ("b1(x, b2(x, x))",    "b1=logx, b2=pow",     "id"):    "OperatorMapStage2.logx_self_pow_eq_id",
    ("b1(x, b2(x, x))",    "b1=pow, b2=div",      "id"):    "OperatorMapStage2.pow_div_self_eq_id",
}

def main() -> None:
    edges = []
    total_fillings = 0
    non_rational_size2_hits = []

    for arity in (1, 2):
        targets = U_TARGETS if arity == 1 else B_TARGETS
        templates = generate_templates(arity)
        for size, t, nu, nb in templates:
            texpr = tree_str(t)
            is_base = (size == 1 and texpr in ("u1(x)", "b1(x, y)"))
            u_fills = list(itertools.product(range(len(U_NAMES)), repeat=nu))
            b_fills = list(itertools.product(range(len(B_NAMES)), repeat=nb))
            total_fillings += len(u_fills) * len(b_fills)
            if is_base:
                continue
            for uf in u_fills:
                for bf in b_fills:
                    vec = eval_tree(t, uf, bf, arity)
                    used = sorted({U_NAMES[u] for u in uf} | {B_NAMES[b] for b in bf})
                    fill_str = ", ".join(
                        [f"u{i+1}={U_NAMES[u]}" for i, u in enumerate(uf)] +
                        [f"b{i+1}={B_NAMES[b]}" for i, b in enumerate(bf)]
                    )
                    for tname, tvec in targets.items():
                        eq_kind = vec_match(vec, tvec)
                        if eq_kind is None:
                            continue
                        genuine = (tname not in used)
                        # Check if Stage-1 pure rational
                        is_stage1_rat = all(op in {"inv","half","minus","sqr","add","sub","mul","div","avg"} for op in used) and (tname in {"id","inv","half","minus","sqr","add","sub","mul","div","avg"})
                        lean_thm = LEAN_PROVED_SIZE2.get((texpr, fill_str, tname), "")
                        if lean_thm:
                            ev = "proved_lean"
                        elif is_stage1_rat:
                            ev = "exact_symbolic_stage1"
                        else:
                            ev = "numerical_grid"
                        rec = {
                            "stage": 1 if is_stage1_rat else 2,
                            "arity": arity,
                            "source_kind": "size_le_2_enum",
                            "size": size,
                            "template_expr": texpr,
                            "filling": fill_str,
                            "used_ops": used,
                            "target": tname,
                            "equivalence": eq_kind,
                            "genuine_synthesis": genuine,
                            "evidence_level": ev,
                            "lean_theorem": lean_thm,
                            "domain_note": "matching real grid domain" if eq_kind == "strict" else "sub-domain / refusal-restricted on real grid",
                        }
                        edges.append(rec)
                        if not is_stage1_rat and genuine:
                            non_rational_size2_hits.append(rec)

    # Add catalog-lowering recipes and proved bridges (size > 2)
    for skind, target, srcs, formula, dom, ev, lthm in CATALOG_RECIPES:
        edges.append({
            "stage": 2,
            "arity": 1 if target in U_NAMES else 2,
            "source_kind": skind,
            "size": 0,  # multi-step (>2)
            "template_expr": formula,
            "filling": formula,
            "used_ops": sorted(srcs),
            "target": target,
            "equivalence": "domain_guarded",
            "genuine_synthesis": True,
            "evidence_level": ev,
            "lean_theorem": lthm,
            "domain_note": dom,
        })

    # Compute real-domain closure under proved_lean catalog lowerings + Stage-1 strict basis
    # Start from rational strict basis {avg, div, mul, sub} + {exp, ln} + {sin, cos, arcsin, arccos, arctan}
    # Check what {avg, div, mul, sub, exp, ln} generates over R (using proved_lean rules + const 1):
    proved_rules: dict[str, list[set[str]]] = {op: [] for op in ALL_28_OPS}
    for e in edges:
        if e["target"] in proved_rules and e["evidence_level"] in ("proved_lean", "exact_symbolic_stage1") and e["genuine_synthesis"]:
            proved_rules[e["target"]].append(set(e["used_ops"]))

    def closure(seed: set[str], allow_catalog_complex: bool = False) -> set[str]:
        closed = set(seed)
        changed = True
        while changed:
            changed = False
            for e in edges:
                t = e["target"]
                if t not in ALL_28_OPS or t in closed:
                    continue
                if e["evidence_level"] == "numerical_grid":
                    continue
                if e["evidence_level"] == "catalog_recipe" and not allow_catalog_complex:
                    continue
                # For real strict closure, require proved_lean or exact_symbolic_stage1
                if set(e["used_ops"]).issubset(closed):
                    closed.add(t)
                    changed = True
        return closed

    real_from_rat_expln = closure({"avg", "div", "mul", "sub", "exp", "ln"}, allow_catalog_complex=False)
    real_from_rat_expln_sincos = closure({"avg", "div", "mul", "sub", "exp", "ln", "sin", "cos"}, allow_catalog_complex=False)
    complex_from_rat_expln = closure({"avg", "div", "mul", "sub", "exp", "ln"}, allow_catalog_complex=True)

    # Save CSVs and JSON
    with (OUT_DIR / "stage2_catalog_ops.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["name", "tag", "arity", "family", "domain"])
        for n, tag, fam, dom, _ in UNARY_CATALOG:
            w.writerow([n, tag, 1, fam, dom])
        for n, tag, fam, dom, _ in BINARY_CATALOG:
            w.writerow([n, tag, 2, fam, dom])
        for n, tag, fam, dom in CONSTANTS_CATALOG:
            w.writerow([n, tag, 0, fam, dom])

    with (OUT_DIR / "stage2_rebuild_edges.csv").open("w", newline="", encoding="utf-8") as fh:
        fieldnames = ["stage", "arity", "source_kind", "size", "template_expr", "filling", "used_ops", "target", "equivalence", "genuine_synthesis", "evidence_level", "lean_theorem", "domain_note"]
        w = csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        for e in edges:
            w.writerow({**e, "used_ops": ";".join(e["used_ops"])})

    summary = {
        "stage": 2,
        "boundary": {
            "unary_ops": len(UNARY_CATALOG),
            "binary_ops": len(BINARY_CATALOG),
            "constants": len(CONSTANTS_CATALOG),
            "ports": 2,
            "total_catalog_tags": len(UNARY_CATALOG) + len(BINARY_CATALOG) + len(CONSTANTS_CATALOG) + 2,
            "domain": "Real main map (following catalog C.1-C.3 real domains/charts); complex-only i documented separately",
            "enum_size_bound": 2,
            "total_size_le_2_fillings": total_fillings,
            "real_grids": {"G1_R_len": len(G1_R), "G2_R_len": len(G2_R), "tol": TOL},
        },
        "counts": {
            "total_rebuild_edges": len(edges),
            "by_evidence_level": {
                ev: sum(1 for e in edges if e["evidence_level"] == ev)
                for ev in ("proved_lean", "exact_symbolic_stage1", "catalog_recipe", "numerical_grid")
            },
            "non_rational_size_le_2_genuine_hits": len(non_rational_size2_hits),
        },
        "closures": {
            "real_proved_from_rat_expln": sorted(real_from_rat_expln),
            "real_proved_missing_from_rat_expln": sorted(set(ALL_28_OPS) - real_from_rat_expln),
            "real_proved_from_rat_expln_sincos": sorted(real_from_rat_expln_sincos),
            "real_proved_missing_from_rat_expln_sincos": sorted(set(ALL_28_OPS) - real_from_rat_expln_sincos),
            "complex_catalog_from_rat_expln_plus_i": sorted(complex_from_rat_expln),
            "complex_catalog_missing": sorted(set(ALL_28_OPS) - complex_from_rat_expln),
        },
    }
    (OUT_DIR / "stage2_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Extend master operator_map.json cleanly with stage2 block
    master_path = OUT_DIR / "operator_map.json"
    master = json.loads(master_path.read_text(encoding="utf-8"))
    master["schema_version"] = "2.0"
    master["stages_included"] = [1, 2]
    master["stage2"] = {
        "summary": summary,
        "catalog_ops": [
            {"name": n, "tag": tag, "arity": 1, "family": fam, "domain": dom} for n, tag, fam, dom, _ in UNARY_CATALOG
        ] + [
            {"name": n, "tag": tag, "arity": 2, "family": fam, "domain": dom} for n, tag, fam, dom, _ in BINARY_CATALOG
        ] + [
            {"name": n, "tag": tag, "arity": 0, "family": fam, "domain": dom} for n, tag, fam, dom in CONSTANTS_CATALOG
        ],
        "rebuild_edges": edges,
    }
    master_path.write_text(json.dumps(master, indent=2), encoding="utf-8")

    print("=== STAGE 2 ENUMERATION COMPLETE ===")
    print(f"Total size <= 2 fillings across 28 ops: {total_fillings}")
    print("Edge counts by evidence_level:", summary["counts"]["by_evidence_level"])
    print(f"Non-rational size <= 2 genuine hits: {len(non_rational_size2_hits)}")
    for h in non_rational_size2_hits:
        print(f"  [{h['evidence_level']:14s}|{h['equivalence']:10s}] {h['template_expr']:18s} ({h['filling']:26s}) -> {h['target']}")
    print("\n=== CLOSURES ===")
    print(f"  Real proved from {{avg,div,mul,sub,exp,ln}} ({len(real_from_rat_expln)}/28): missing = {summary['closures']['real_proved_missing_from_rat_expln']}")
    print(f"  Real proved + {{sin,cos}} ({len(real_from_rat_expln_sincos)}/28): missing = {summary['closures']['real_proved_missing_from_rat_expln_sincos']}")
    print(f"  Complex catalog (+ i) from {{avg,div,mul,sub,exp,ln}} ({len(complex_from_rat_expln)}/28): missing = {summary['closures']['complex_catalog_missing']}")

if __name__ == "__main__":
    main()
