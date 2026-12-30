#!/usr/bin/env python3
"""
Stage 1 Operator Map: Complete, 100% Exact Symbolic Map of the 9 Rational
Catalog Operators and Every Fixed-Size Wiring up to Size 2.

Zero sampling:
- Exact bivariate polynomial arithmetic in Q[x, y].
- Exact algebraic value equality: P1 * Q2 == P2 * Q1 in Q[x, y].
- Exact refusal domain: canonical subset of irreducible linear guard curves
  {x=0, y=0, x+y=0, x-y=0}, or ALL (universally refused). Verified by assertion
  that every intermediate denominator at size <= 2 factors completely into
  nonzero scalars and these 4 linear factors.

Outputs in /workspace/research/operator-map/:
- operator_map.json      (complete machine-readable extensible graph)
- behaviors.csv          (all distinct strict behaviors + value-only class)
- templates.csv          (all 43 size <= 2 templates + exact equivalence classes)
- rebuild_edges.csv      (all catalog rebuild edges, strict vs value-only)
- specializations.csv    (template hole-identification specialization edges)
- reachability_summary.json (subset reachability, minimal generators, unique behaviors)
"""
from __future__ import annotations
import csv
import itertools
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Optional

OUT_DIR = Path(__file__).resolve().parent

# =============================================================================
# 1. Exact Bivariate Polynomials Q[x, y]
# =============================================================================
# Represented as canonical sorted tuple of ((dx, dy), Fraction) with nonzero coeffs.

Poly = tuple[tuple[tuple[int, int], Fraction], ...]

def p_from_dict(d: dict[tuple[int, int], Fraction]) -> Poly:
    return tuple(sorted((k, v) for k, v in d.items() if v != 0))

def p_zero() -> Poly:
    return ()

def p_const(c: Fraction) -> Poly:
    return () if c == 0 else (((0, 0), c),)

def p_x() -> Poly:
    return (((1, 0), Fraction(1)),)

def p_y() -> Poly:
    return (((0, 1), Fraction(1)),)

def p_is_zero(p: Poly) -> bool:
    return len(p) == 0

def p_is_const(p: Poly) -> bool:
    return len(p) == 0 or (len(p) == 1 and p[0][0] == (0, 0))

def p_add(a: Poly, b: Poly) -> Poly:
    d: dict[tuple[int, int], Fraction] = dict(a)
    for k, v in b:
        d[k] = d.get(k, Fraction(0)) + v
    return p_from_dict(d)

def p_neg(a: Poly) -> Poly:
    return tuple((k, -v) for k, v in a)

def p_sub(a: Poly, b: Poly) -> Poly:
    return p_add(a, p_neg(b))

def p_scale(a: Poly, c: Fraction) -> Poly:
    if c == 0:
        return ()
    return tuple((k, v * c) for k, v in a)

def p_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return ()
    d: dict[tuple[int, int], Fraction] = {}
    for (ax, ay), av in a:
        for (bx, by), bv in b:
            k = (ax + bx, ay + by)
            d[k] = d.get(k, Fraction(0)) + av * bv
    return p_from_dict(d)

def p_div_exact_linear(p: Poly, factor: Poly) -> Optional[Poly]:
    """Exact polynomial division of p by a homogeneous linear factor in {x, y, x+y, x-y}."""
    if not p:
        return ()
    if factor == p_x():
        if all(dx >= 1 for (dx, _), _ in p):
            return tuple(((dx - 1, dy), v) for (dx, dy), v in p)
        return None
    if factor == p_y():
        if all(dy >= 1 for (_, dy), _ in p):
            return tuple(((dx, dy - 1), v) for (dx, dy), v in p)
        return None
    # For x + s*y (s in {1, -1}): polynomial long division in x treating y as coeff
    s = dict(factor)[(0, 1)]  # +1 for x+y, -1 for x-y
    rem = dict(p)
    q: dict[tuple[int, int], Fraction] = {}
    while rem:
        # Pick term with highest dx, then highest dy
        mx, my = max(rem.keys())
        if mx == 0:
            return None  # remainder not divisible by x + s*y
        c = rem.pop((mx, my))
        q[(mx - 1, my)] = q.get((mx - 1, my), Fraction(0)) + c
        # Subtract c * x^(mx-1) * y^my * (x + s*y) -> cancels (mx, my), subtracts c*s at (mx-1, my+1)
        k2 = (mx - 1, my + 1)
        nv = rem.get(k2, Fraction(0)) - c * s
        if nv == 0:
            rem.pop(k2, None)
        else:
            rem[k2] = nv
    return p_from_dict(q)

LINEAR_FACTORS: tuple[tuple[str, Poly], ...] = (
    ("x=0",   p_x()),
    ("y=0",   p_y()),
    ("x+y=0", p_add(p_x(), p_y())),
    ("x-y=0", p_sub(p_x(), p_y())),
)

def factor_guard_poly(p: Poly) -> frozenset[str]:
    """
    Decompose a nonzero guard polynomial p into its exact set of irreducible
    zero-locus labels from {x=0, y=0, x+y=0, x-y=0}. Asserts completeness!
    """
    assert not p_is_zero(p), "zero guard polynomial must be handled as universally refused"
    cur = p
    found: set[str] = set()
    for label, fac in LINEAR_FACTORS:
        while True:
            q = p_div_exact_linear(cur, fac)
            if q is None:
                break
            found.add(label)
            cur = q
    assert p_is_const(cur), f"Unexpected unfactored guard remainder: {p_to_str(cur)} from {p_to_str(p)}"
    return frozenset(found)

def p_to_str(p: Poly) -> str:
    if not p:
        return "0"
    # Sort descending by total degree, then dx
    terms = sorted(p, key=lambda kv: (-(kv[0][0] + kv[0][1]), -kv[0][0]))
    parts = []
    for (dx, dy), c in terms:
        sgn = "-" if c < 0 else "+"
        ac = abs(c)
        c_str = str(ac.numerator) if ac.denominator == 1 else f"({ac.numerator}/{ac.denominator})"
        var_parts = []
        if dx == 1: var_parts.append("x")
        elif dx > 1: var_parts.append(f"x^{dx}")
        if dy == 1: var_parts.append("y")
        elif dy > 1: var_parts.append(f"y^{dy}")
        v_str = "*".join(var_parts)
        if not v_str:
            body = c_str
        elif ac == 1:
            body = v_str
        else:
            body = f"{c_str}*{v_str}"
        if not parts:
            parts.append(f"-{body}" if sgn == "-" else body)
        else:
            parts.append(f" {sgn} {body}")
    return "".join(parts)

def reduce_rat(num: Poly, den: Poly) -> tuple[Poly, Poly]:
    """
    Reduce num/den canonically by dividing out common linear factors in
    {x, y, x+y, x-y} and normalizing den's leading coefficient to 1.
    Note: Exact equality is STILL verified via cross-multiplication num1*den2 == num2*den1,
    and canonical reduction ensures identical display and hash keys.
    """
    assert not p_is_zero(den)
    if p_is_zero(num):
        return ((), p_const(Fraction(1)))
    n, d = num, den
    for _, fac in LINEAR_FACTORS:
        while True:
            qn = p_div_exact_linear(n, fac)
            qd = p_div_exact_linear(d, fac)
            if qn is None or qd is None:
                break
            n, d = qn, qd
    # Normalize leading term of d to have coeff 1
    lead_key = max(d, key=lambda kv: (kv[0][0] + kv[0][1], kv[0][0]))
    lc = lead_key[1]
    inv_lc = Fraction(1, 1) / lc
    return (p_scale(n, inv_lc), p_scale(d, inv_lc))

@dataclass(frozen=True)
class SymExpr:
    """
    Exact symbolic rational function with exact refusal domain.
    If refused_all is True, the expression is universally refused (e.g. x / (y - y)).
    Otherwise, value is num/den (reduced) and guards is the exact frozenset of
    excluded curves from {"x=0", "y=0", "x+y=0", "x-y=0"}.
    """
    num: Poly
    den: Poly
    guards: frozenset[str]
    refused_all: bool = False

    def value_key(self) -> tuple:
        if self.refused_all:
            return ("REFUSED_ALL",)
        return ("VAL", self.num, self.den)

    def strict_key(self) -> tuple:
        if self.refused_all:
            return ("REFUSED_ALL",)
        return ("STRICT", self.num, self.den, tuple(sorted(self.guards)))

    def expr_str(self) -> str:
        if self.refused_all:
            return "REFUSED (all inputs)"
        if self.den == p_const(Fraction(1)):
            return p_to_str(self.num)
        ns = p_to_str(self.num)
        ds = p_to_str(self.den)
        if " " in ns or ns.startswith("-"):
            ns = f"({ns})"
        if " " in ds or "*" in ds or "^" in ds:
            ds = f"({ds})"
        return f"{ns}/{ds}"

    def refusal_str(self) -> str:
        if self.refused_all:
            return "ALL"
        if not self.guards:
            return "none (total)"
        return ", ".join(sorted(self.guards))

def sym_same_value(a: SymExpr, b: SymExpr) -> bool:
    if a.refused_all or b.refused_all:
        return a.refused_all and b.refused_all
    return p_mul(a.num, b.den) == p_mul(b.num, a.den)

# Exact symbolic Level-1 operators
def sym_inv(a: SymExpr) -> SymExpr:
    if a.refused_all or p_is_zero(a.num):
        return SymExpr((), (), frozenset(), refused_all=True)
    new_guards = a.guards | factor_guard_poly(a.num)
    rn, rd = reduce_rat(a.den, a.num)
    return SymExpr(rn, rd, new_guards, False)

def sym_half(a: SymExpr) -> SymExpr:
    if a.refused_all:
        return a
    rn, rd = reduce_rat(a.num, p_scale(a.den, Fraction(2)))
    return SymExpr(rn, rd, a.guards, False)

def sym_minus(a: SymExpr) -> SymExpr:
    if a.refused_all:
        return a
    return SymExpr(p_neg(a.num), a.den, a.guards, False)

def sym_sqr(a: SymExpr) -> SymExpr:
    if a.refused_all:
        return a
    rn, rd = reduce_rat(p_mul(a.num, a.num), p_mul(a.den, a.den))
    return SymExpr(rn, rd, a.guards, False)

def sym_add(a: SymExpr, b: SymExpr) -> SymExpr:
    if a.refused_all or b.refused_all:
        return SymExpr((), (), frozenset(), refused_all=True)
    num = p_add(p_mul(a.num, b.den), p_mul(b.num, a.den))
    den = p_mul(a.den, b.den)
    rn, rd = reduce_rat(num, den)
    return SymExpr(rn, rd, a.guards | b.guards, False)

def sym_sub(a: SymExpr, b: SymExpr) -> SymExpr:
    return sym_add(a, sym_minus(b))

def sym_mul(a: SymExpr, b: SymExpr) -> SymExpr:
    if a.refused_all or b.refused_all:
        return SymExpr((), (), frozenset(), refused_all=True)
    rn, rd = reduce_rat(p_mul(a.num, b.num), p_mul(a.den, b.den))
    return SymExpr(rn, rd, a.guards | b.guards, False)

def sym_div(a: SymExpr, b: SymExpr) -> SymExpr:
    if a.refused_all or b.refused_all or p_is_zero(b.num):
        return SymExpr((), (), frozenset(), refused_all=True)
    new_guards = a.guards | b.guards | factor_guard_poly(b.num)
    rn, rd = reduce_rat(p_mul(a.num, b.den), p_mul(a.den, b.num))
    return SymExpr(rn, rd, new_guards, False)

def sym_avg(a: SymExpr, b: SymExpr) -> SymExpr:
    return sym_half(sym_add(a, b))

UNARY_OPS = [("inv", sym_inv), ("half", sym_half), ("minus", sym_minus), ("sqr", sym_sqr)]
BINARY_OPS = [("add", sym_add), ("sub", sym_sub), ("mul", sym_mul), ("div", sym_div), ("avg", sym_avg)]
ALL_9_OPS = [n for n, _ in UNARY_OPS] + [n for n, _ in BINARY_OPS]

VAR_X = SymExpr(p_x(), p_const(Fraction(1)), frozenset(), False)
VAR_Y = SymExpr(p_y(), p_const(Fraction(1)), frozenset(), False)

# Canonical catalog target SymExprs
CATALOG_UNARY: dict[str, SymExpr] = {"id": VAR_X}
for n, fn in UNARY_OPS:
    CATALOG_UNARY[n] = fn(VAR_X)

CATALOG_BINARY: dict[str, SymExpr] = {}
for n, fn in BINARY_OPS:
    CATALOG_BINARY[n] = fn(VAR_X, VAR_Y)

# =============================================================================
# 2. Exhaustive Size <= 2 Wiring Template Generator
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

def generate_all_templates(arity: int, max_size: int = 2) -> list[tuple[int, Tree, int, int]]:
    shapes: dict[int, list[Tree]] = {0: [("var", "x")] if arity == 1 else [("var", "x"), ("var", "y")]}
    for s in range(1, max_size + 1):
        cur = []
        for c in shapes[s - 1]:
            cur.append(("u", 0, c))
        for sl in range(s):
            sr = s - 1 - sl
            for l in shapes[sl]:
                for r in shapes[sr]:
                    cur.append(("b", 0, l, r))
        shapes[s] = cur

    def gen_parts(n: int) -> list[tuple[int, ...]]:
        if n == 0: return [()]
        out: list[tuple[int, ...]] = []
        def bt(pos: int, cur: list[int], nxt: int) -> None:
            if pos == n:
                out.append(tuple(cur)); return
            for i in range(nxt):
                cur.append(i); bt(pos + 1, cur, nxt); cur.pop()
            cur.append(nxt); bt(pos + 1, cur, nxt + 1); cur.pop()
        bt(0, [], 0)
        return out

    templates = []
    for s in range(1, max_size + 1):
        for sh in shapes[s]:
            if arity == 2 and tree_vars(sh) != {"x", "y"}:
                continue
            uc = bc = 0
            def cnt(node: Tree) -> None:
                nonlocal uc, bc
                if node[0] == "u": uc += 1; cnt(node[2])
                elif node[0] == "b": bc += 1; cnt(node[2]); cnt(node[3])
            cnt(sh)
            for up in gen_parts(uc):
                nu = (max(up) + 1) if up else 0
                for bp in gen_parts(bc):
                    nb = (max(bp) + 1) if bp else 0
                    ui = bi = 0
                    def fill(node: Tree) -> Tree:
                        nonlocal ui, bi
                        if node[0] == "var": return node
                        if node[0] == "u":
                            i = up[ui]; ui += 1
                            return ("u", i, fill(node[2]))
                        i = bp[bi]; bi += 1
                        return ("b", i, fill(node[2]), fill(node[3]))
                    templates.append((s, fill(sh), nu, nb))
    templates.sort(key=lambda item: (item[0], tree_str(item[1])))
    return templates

def eval_sym_tree(t: Tree, uf: tuple[int, ...], bf: tuple[int, ...]) -> SymExpr:
    if t[0] == "var":
        return VAR_X if t[1] == "x" else VAR_Y
    if t[0] == "u":
        return UNARY_OPS[uf[t[1]]][1](eval_sym_tree(t[2], uf, bf))
    return BINARY_OPS[bf[t[1]]][1](eval_sym_tree(t[2], uf, bf), eval_sym_tree(t[3], uf, bf))

# =============================================================================
# 3. Build Complete Map
# =============================================================================

def main() -> None:
    all_templates = []
    for arity in (1, 2):
        for size, t, nu, nb in generate_all_templates(arity, max_size=2):
            all_templates.append((arity, size, t, nu, nb))

    # Track concrete behaviors (strict and value-only), template equivalence classes, rebuild edges
    strict_behaviors: dict[tuple[int, tuple], dict] = {}
    value_classes: dict[tuple[int, tuple], list[str]] = {}
    # Verify value_key uniqueness via cross-multiplication check
    value_reps: dict[tuple[int, tuple], SymExpr] = {}

    template_records = []
    strict_tpl_classes: dict[tuple, str] = {}
    value_tpl_classes: dict[tuple, str] = {}
    rebuild_edges = []

    for tidx, (arity, size, t, nu, nb) in enumerate(all_templates, start=1):
        tid = f"T{tidx:02d}"
        texpr = tree_str(t)
        u_fills = list(itertools.product(range(len(UNARY_OPS)), repeat=nu))
        b_fills = list(itertools.product(range(len(BINARY_OPS)), repeat=nb))
        strict_table: dict[tuple, tuple] = {}
        value_table: dict[tuple, tuple] = {}

        cat_dict = CATALOG_UNARY if arity == 1 else CATALOG_BINARY
        is_base_id = (size == 1 and texpr in ("u1(x)", "b1(x, y)"))

        for uf in u_fills:
            for bf in b_fills:
                se = eval_sym_tree(t, uf, bf)
                # Double-check canonical reduction against exact cross-multiplication
                vk = (arity, se.value_key())
                if vk in value_reps:
                    assert sym_same_value(se, value_reps[vk]), f"Canonical reduction mismatch: {se} vs {value_reps[vk]}"
                else:
                    value_reps[vk] = se

                sk = (arity, se.strict_key())
                strict_table[(uf, bf)] = se.strict_key()
                value_table[(uf, bf)] = se.value_key()

                used_ops = frozenset([UNARY_OPS[u][0] for u in uf] + [BINARY_OPS[b][0] for b in bf])
                fill_str = ", ".join(
                    [f"u{i+1}={UNARY_OPS[u][0]}" for i, u in enumerate(uf)] +
                    [f"b{i+1}={BINARY_OPS[b][0]}" for i, b in enumerate(bf)]
                )

                # Catalog match check (strict vs value-only)
                strict_cat = None
                val_cat = None
                for cname, cse in cat_dict.items():
                    if sym_same_value(se, cse):
                        val_cat = cname
                        if se.strict_key() == cse.strict_key():
                            strict_cat = cname
                        break

                # Record behavior node
                if sk not in strict_behaviors:
                    bid = f"B{arity}_{len([k for k in strict_behaviors if k[0] == arity]) + 1:03d}"
                    strict_behaviors[sk] = {
                        "id": bid,
                        "arity": arity,
                        "expr": se.expr_str(),
                        "refusal_domain": se.refusal_str(),
                        "refused_all": se.refused_all,
                        "value_class_key": vk,
                        "strict_catalog_op": strict_cat,
                        "value_only_catalog_op": val_cat,
                        "shortest_size": size,
                        "shortest_template": tid,
                        "shortest_template_expr": texpr,
                        "shortest_filling": fill_str,
                        "reaching_op_sets": set(),
                        "all_witness_count": 0,
                    }
                    value_classes.setdefault(vk, []).append(bid)
                bnode = strict_behaviors[sk]
                bnode["reaching_op_sets"].add(used_ops)
                bnode["all_witness_count"] += 1

                # Record rebuild edges (non-base, targeting one of the 9 catalog ops or id)
                if not is_base_id and val_cat is not None:
                    is_strict = (strict_cat == val_cat)
                    genuine = (val_cat not in used_ops)
                    rebuild_edges.append({
                        "arity": arity,
                        "template_id": tid,
                        "template_expr": texpr,
                        "size": size,
                        "filling": fill_str,
                        "used_ops": sorted(used_ops),
                        "target": val_cat,
                        "equivalence": "strict" if is_strict else "value_only",
                        "refusal_domain": se.refusal_str(),
                        "genuine_synthesis": genuine,
                    })

        # Exact template equivalence class (up to same-kind hole permutation)
        def canon_tpl_sig(tbl: dict) -> tuple:
            best = None
            for up in itertools.permutations(range(nu)):
                for bp in itertools.permutations(range(nb)):
                    rows = []
                    for uf in u_fills:
                        ufp = tuple(uf[p] for p in up)
                        for bf in b_fills:
                            bfp = tuple(bf[p] for p in bp)
                            rows.append(tbl[(ufp, bfp)])
                    sig = (arity, nu, nb, tuple(rows))
                    if best is None or sig < best:
                        best = sig
            return best

        s_sig = canon_tpl_sig(strict_table)
        v_sig = canon_tpl_sig(value_table)
        if s_sig not in strict_tpl_classes:
            strict_tpl_classes[s_sig] = tid
        if v_sig not in value_tpl_classes:
            value_tpl_classes[v_sig] = tid

        template_records.append({
            "id": tid,
            "arity": arity,
            "size": size,
            "expr": texpr,
            "nu": nu,
            "nb": nb,
            "num_fillings": len(u_fills) * len(b_fills),
            "is_base_identity": is_base_id,
            "strict_class_rep": strict_tpl_classes[s_sig],
            "value_class_rep": value_tpl_classes[v_sig],
        })

    # Verify cross-multiplication consistency across ALL value classes
    vlist = list(value_reps.items())
    for i in range(len(vlist)):
        for j in range(i + 1, len(vlist)):
            if vlist[i][0][0] == vlist[j][0][0]:
                assert not sym_same_value(vlist[i][1], vlist[j][1]),                     f"Two distinct value keys are algebraically equal: {vlist[i][1]} vs {vlist[j][1]}"

    # Assign clean value-class IDs
    vk_to_vid = {vk: f"V{vk[0]}_{i+1:03d}" for i, vk in enumerate(sorted(value_classes.keys(), key=lambda x: (x[0], value_classes[x][0])))}
    for bnode in strict_behaviors.values():
        bnode["value_class_id"] = vk_to_vid[bnode["value_class_key"]]

    # Template specialization edges: identifying two holes of same kind (u1=u2 or b1=b2)
    expr_to_tid = {(r["arity"], r["expr"]): r["id"] for r in template_records}
    specializations = []
    for arity, size, t, nu, nb in all_templates:
        src_id = expr_to_tid[(arity, tree_str(t))]
        if nu == 2:
            def sub_u(node: Tree) -> Tree:
                if node[0] == "var": return node
                if node[0] == "u": return ("u", 0, sub_u(node[2]))
                return ("b", node[1], sub_u(node[2]), sub_u(node[3]))
            dst_expr = tree_str(sub_u(t))
            specializations.append({
                "from_id": src_id, "from_expr": tree_str(t),
                "to_id": expr_to_tid[(arity, dst_expr)], "to_expr": dst_expr,
                "identification": "u2 := u1",
            })
        if nb == 2:
            def sub_b(node: Tree) -> Tree:
                if node[0] == "var": return node
                if node[0] == "u": return ("u", node[1], sub_b(node[2]))
                return ("b", 0, sub_b(node[2]), sub_b(node[3]))
            dst_expr = tree_str(sub_b(t))
            specializations.append({
                "from_id": src_id, "from_expr": tree_str(t),
                "to_id": expr_to_tid[(arity, dst_expr)], "to_expr": dst_expr,
                "identification": "b2 := b1",
            })

    # =========================================================================
    # 4. Exact Reachability & Minimal Generating Sets across all 2^9 = 512 subsets
    # =========================================================================
    # For each of the 9 catalog ops, find which op-sets rebuild it in 1 step (size <= 2)
    # under (a) strict equivalence and (b) value-only equivalence.
    def compute_generators(mode: str) -> dict:
        # 1-step rebuild rules: target -> list of frozensets of source ops
        rules: dict[str, list[frozenset[str]]] = {op: [] for op in ALL_9_OPS}
        for e in rebuild_edges:
            if e["target"] not in rules:
                continue
            if mode == "strict" and e["equivalence"] != "strict":
                continue
            s = frozenset(e["used_ops"])
            if s not in rules[e["target"]]:
                rules[e["target"]].append(s)

        # Single-step generators: subsets S such that every op in ALL_9_OPS is in S or has a 1-step rule from S
        one_step_gens = []
        # Transitive-closure generators: subsets S whose repeated size<=2 closure is ALL_9_OPS
        closure_gens = []

        for k in range(1, len(ALL_9_OPS) + 1):
            for comb in itertools.combinations(ALL_9_OPS, k):
                S = set(comb)
                # 1-step check
                reached1 = set(S)
                for op in ALL_9_OPS:
                    if any(r.issubset(S) for r in rules[op]):
                        reached1.add(op)
                if len(reached1) == 9:
                    if not any(g.issubset(S) for g in one_step_gens):
                        one_step_gens.append(frozenset(S))
                # Transitive closure check
                closed = set(S)
                changed = True
                while changed:
                    changed = False
                    for op in ALL_9_OPS:
                        if op not in closed and any(r.issubset(closed) for r in rules[op]):
                            closed.add(op)
                            changed = True
                if len(closed) == 9:
                    if not any(g.issubset(S) for g in closure_gens):
                        closure_gens.append(frozenset(S))

        # Irreducible / non-rebuildable ops (no genuine 1-step rule from ALL_9_OPS  {op})
        unrebuildable = [
            op for op in ALL_9_OPS
            if not any(op not in r for r in rules[op])
        ]
        return {
            "unrebuildable_at_size_le_2": unrebuildable,
            "minimal_1step_generators": [sorted(g) for g in sorted(one_step_gens, key=lambda s: (len(s), sorted(s)))],
            "minimal_closure_generators": [sorted(g) for g in sorted(closure_gens, key=lambda s: (len(s), sorted(s)))],
        }

    gen_strict = compute_generators("strict")
    gen_value = compute_generators("value_only")

    # Behaviors unique to one operator (vanish if op is removed from ALL_9_OPS)
    unique_to_op: dict[str, list[dict]] = {op: [] for op in ALL_9_OPS}
    for bnode in strict_behaviors.values():
        for op in ALL_9_OPS:
            # Does EVERY reaching op-set for this behavior require op?
            if all(op in s for s in bnode["reaching_op_sets"]):
                unique_to_op[op].append({
                    "id": bnode["id"],
                    "arity": bnode["arity"],
                    "expr": bnode["expr"],
                    "refusal_domain": bnode["refusal_domain"],
                    "shortest": f"{bnode['shortest_template_expr']} [{bnode['shortest_filling']}]",
                })

    # Value-only splits (distinct strict behaviors sharing the same value_class_id)
    refusal_splits = []
    for vk, bids in value_classes.items():
        if len(bids) > 1:
            members = [strict_behaviors[sk] for sk in strict_behaviors if strict_behaviors[sk]["id"] in bids]
            refusal_splits.append({
                "value_class_id": vk_to_vid[vk],
                "arity": vk[0],
                "expr": members[0]["expr"],
                "variants": [
                    {"id": m["id"], "refusal_domain": m["refusal_domain"], "shortest": f"{m['shortest_template_expr']} [{m['shortest_filling']}]"}
                    for m in members
                ],
            })

    # =========================================================================
    # 5. Write All Machine-Readable Outputs
    # =========================================================================
    behavior_list = sorted(strict_behaviors.values(), key=lambda b: (b["arity"], b["id"]))
    with (OUT_DIR / "behaviors.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=[
            "id", "arity", "value_class_id", "expr", "refusal_domain",
            "strict_catalog_op", "value_only_catalog_op", "shortest_size",
            "shortest_template", "shortest_template_expr", "shortest_filling", "all_witness_count"
        ])
        w.writeheader()
        for b in behavior_list:
            w.writerow({k: ("" if b[k] is None else b[k]) for k in w.fieldnames})

    with (OUT_DIR / "templates.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=[
            "id", "arity", "size", "expr", "nu", "nb", "num_fillings",
            "is_base_identity", "strict_class_rep", "value_class_rep"
        ])
        w.writeheader()
        w.writerows(template_records)

    with (OUT_DIR / "rebuild_edges.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=[
            "arity", "template_id", "template_expr", "size", "filling",
            "used_ops", "target", "equivalence", "refusal_domain", "genuine_synthesis"
        ])
        w.writeheader()
        for e in rebuild_edges:
            w.writerow({**e, "used_ops": ";".join(e["used_ops"])})

    with (OUT_DIR / "specializations.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=["from_id", "from_expr", "to_id", "to_expr", "identification"])
        w.writeheader()
        w.writerows(specializations)

    summary = {
        "stage": 1,
        "boundary": {
            "operator_pool": ALL_9_OPS,
            "max_size": 2,
            "exact_symbolic": True,
            "sampled_parts": "none",
            "guard_basis": ["x=0", "y=0", "x+y=0", "x-y=0", "ALL"],
        },
        "counts": {
            "templates_total": len(template_records),
            "templates_unary": sum(1 for r in template_records if r["arity"] == 1),
            "templates_binary": sum(1 for r in template_records if r["arity"] == 2),
            "templates_strict_classes": len(strict_tpl_classes),
            "templates_value_classes": len(value_tpl_classes),
            "concrete_fillings_total": sum(r["num_fillings"] for r in template_records),
            "strict_behaviors_total": len(behavior_list),
            "strict_behaviors_unary": sum(1 for b in behavior_list if b["arity"] == 1),
            "strict_behaviors_binary": sum(1 for b in behavior_list if b["arity"] == 2),
            "value_classes_total": len(value_classes),
            "value_classes_unary": sum(1 for vk in value_classes if vk[0] == 1),
            "value_classes_binary": sum(1 for vk in value_classes if vk[0] == 2),
            "refusal_split_value_classes": len(refusal_splits),
            "rebuild_edges_total": len(rebuild_edges),
            "rebuild_edges_strict": sum(1 for e in rebuild_edges if e["equivalence"] == "strict"),
            "rebuild_edges_value_only": sum(1 for e in rebuild_edges if e["equivalence"] == "value_only"),
            "specialization_edges": len(specializations),
        },
        "generators_strict": gen_strict,
        "generators_value_only": gen_value,
        "unique_behavior_counts_per_op": {op: len(v) for op, v in unique_to_op.items()},
        "refusal_splits": refusal_splits,
    }
    (OUT_DIR / "reachability_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Extensible master JSON
    master = {
        "schema_version": "1.0",
        "stage": 1,
        "summary": summary,
        "templates": template_records,
        "behaviors": [
            {k: v for k, v in b.items() if k not in ("value_class_key", "reaching_op_sets")}
            for b in behavior_list
        ],
        "rebuild_edges": rebuild_edges,
        "specializations": specializations,
    }
    (OUT_DIR / "operator_map.json").write_text(json.dumps(master, indent=2), encoding="utf-8")

    # Print crisp report
    print("=== STAGE 1 OPERATOR MAP BUILT (100% EXACT SYMBOLIC, ZERO SAMPLING) ===")
    print(json.dumps(summary["counts"], indent=2))
    print("\n=== MINIMAL GENERATING SETS (STRICT REFUSAL EQUIVALENCE) ===")
    print(json.dumps(gen_strict, indent=2))
    print("\n=== MINIMAL GENERATING SETS (VALUE-WHERE-DEFINED EQUIVALENCE) ===")
    print(json.dumps(gen_value, indent=2))
    print("\n=== BEHAVIORS REQUIRING A SPECIFIC OPERATOR (UNIQUE TO OP) ===")
    print(json.dumps(summary["unique_behavior_counts_per_op"], indent=2))
    print("\n=== REFUSAL SPLITS (SAME VALUE, DIFFERENT REFUSAL DOMAINS) ===")
    for rs in refusal_splits[:15]:
        print(f"  [{rs['value_class_id']}] {rs['expr']}: " + " vs ".join(f"{v['id']}({v['refusal_domain']})" for v in rs["variants"]))
    print(f"  (total refusal-split value classes: {len(refusal_splits)})")
    print("\n=== GENUINE REBUILD EDGES (STRICT vs VALUE-ONLY) ===")
    for e in rebuild_edges:
        if e["genuine_synthesis"]:
            print(f"  [{e['equivalence']:10s}] {e['template_expr']:18s} ({e['filling']:24s}) -> {e['target']:6s} | ref={e['refusal_domain']}")

if __name__ == "__main__":
    main()
