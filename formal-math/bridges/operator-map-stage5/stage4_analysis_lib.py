#!/usr/bin/env python3
"""
Stage 4 Generating-Set Analysis:
Folds the genuinely mechanical recursive routes from stage4_all_routes.csv
into the Stage 2 + Stage 3 operator map (read-only from ../operator-map/),
keeping STRICT and DOMAIN-RESTRICTED regimes strictly separated, and Lean-proved
vs all-recorded evidence strictly separated.

Also evaluates how far purely rational seeds reach under each regime and writes
full step-by-step derivations.
"""

from __future__ import annotations
import ast
import csv
import json
import re
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

READONLY_BASE = Path(__file__).resolve().parent.parent / "operator-map"
READONLY_S3 = READONLY_BASE / "stage3"
OUT_DIR = Path(__file__).resolve().parent.parent / "operator-map-stage4"

ALL_OPS = [
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
    "add", "sub", "mul", "div", "avg", "logx", "pow", "hypot",
]
OP_SET = set(ALL_OPS)
RATIONAL_OPS = ["inv", "half", "minus", "sqr", "add", "sub", "mul", "div", "avg"]

S2_STRICT_RECIPES = {
    "OperatorMapStage2.tan_via_div_sin_cos": "OperatorMapDomains.tan_via_div_sin_cos_strict",
    "OperatorMapStage2.sinh_via_exp": "OperatorMapDomains.sinh_via_exp_strict",
    "OperatorMapStage2.cosh_via_exp": "OperatorMapDomains.cosh_via_exp_strict",
    "OperatorMapStage2.tanh_via_div_sinh_cosh": "OperatorMapDomains.tanh_via_div_sinh_cosh_strict",
    "OperatorMapStage2.arsinh_via_ln_sqrt": "OperatorMapDomains.arsinh_via_ln_sqrt_strict",
    "OperatorMapStage2.arcosh_via_ln_sqrt": "OperatorMapDomains.arcosh_via_ln_sqrt_strict",
    "OperatorMapStage2.artanh_via_half_ln": "OperatorMapDomains.artanh_via_half_ln_strict",
    "OperatorMapStage2.logx_via_div_ln": "OperatorMapDomains.logx_via_div_ln_strict",
    "OperatorMapStage2.pow_via_exp_mul_ln": "OperatorMapDomains.pow_via_exp_mul_ln_strict",
    "OperatorMapStage2.hypot_via_sqrt_add_sqr": "OperatorMapDomains.hypot_via_sqrt_add_sqr_strict",
    "OperatorMapStage2.exp_ln_bridge_add": "OperatorMapDomains.exp_ln_bridge_add_strict",
}

# Exact (target, expr) -> (equivalence_for_graph, lean_theorem) for Stage 4 mechanical recursion
# equivalence_for_graph is "strict" ONLY when proved on the exact full domain of target from a fixed seed.
STAGE4_PROVED: Dict[Tuple[str, str], Tuple[str, str]] = {
    ("sqrt",  "avg(a, div(x, a))"):
        ("strict", "OperatorMapStage4.heron_sqrt_strict;OperatorMapStage4.heron_no_limit_neg;OperatorMapStage4.heron_sqrt_converges_iff"),
    ("exp",   "fold(add, A0=0, t0=1, t'=mul(t, div(x, n)))"):
        ("strict", "OperatorMapStage4.exp_series_strict"),
    ("exp",   "fold(add, A0=0, t0=1, t'=div(t, div(n, x)))"):
        ("domain_restricted", "OperatorMapStage4.exp_series_mul_free_nonzero"),
    ("e",     "fold(add, A0=0, t0=1, t'=div(t, n))"):
        ("constant", "OperatorMapStage4.e_series_from_add_div"),
    ("sqrt",  "(avg(a, inv(b)), avg(b, inv(a)))"):
        ("domain_restricted", "OperatorMapStage4.coupled_avg_inv_sqrt"),
    ("sqrt",  "(avg(a, b), mul(a, div(b, avg(a, b))))"):
        ("domain_restricted", "OperatorMapStage4.coupled_ahm_sqrt"),
    ("inv",   "mul(a, sub(2, mul(a, x)))"):
        ("domain_restricted", "OperatorMapStage4.newton_schulz_inv"),
    ("inv",   "div(add(a, 1), add(x, 1))"):
        ("domain_restricted", "OperatorMapStage4.linear_relax_inv"),
    ("sqr",   "add(a, sub(x, div(a, x)))"):
        ("domain_restricted", "OperatorMapStage4.fixed_point_sqr_mul_free"),
    ("minus", "half(sub(a, x))"):
        ("strict", "OperatorMapStage4.fixed_point_minus_strict"),
    ("half",  "div(add(a, x), add(1, 2))"):
        ("strict", "OperatorMapStage4.fixed_point_half_strict"),
}


def expression_ops(node):
    if node[0] == "leaf":
        return set()
    if node[0] == "u":
        return {node[1]} | expression_ops(node[2])
    return {node[1]} | expression_ops(node[2]) | expression_ops(node[3])

def has_var(node, v):
    if node[0] == "leaf":
        return node[1] == v
    if node[0] == "u":
        return has_var(node[2], v)
    return has_var(node[2], v) or has_var(node[3], v)

# Initialization alternatives for A0 = 0. Constants 1 and 2 and the input x are free.
ZERO_CONSTRUCTIONS = [
    ("sub(1, 1)", frozenset({"sub"})),
    ("add(1, minus(1))", frozenset({"add", "minus"})),
    ("avg(1, minus(1))", frozenset({"avg", "minus"})),
]

def initialization_options(fam, nodes, base, meta, charged=True):
    d = set(base)
    for n in nodes:
        d |= expression_ops(n)
    if fam != "C_accum_rec" or not charged:
        return [(d, "" if fam != "C_accum_rec" else ("A0=0 (uncharged)" if meta["A0"] == "0" else "A0=1"))]
    if has_var(nodes[0], "n"):
        d.add("add")  # increment the counter: n' = add(n, 1)
    if meta["A0"] == "0":
        return [(d | set(ops), "A0=" + z) for z, ops in ZERO_CONSTRUCTIONS]
    return [(d, "A0=1")]

CONVENTION = (
    "A strict recursive route is a recursion, with a declared starting value, that converges "
    "to the target value exactly on the target's domain. Outside that domain, or whenever an "
    "intermediate operation is undefined, the route is refused: refusal means non-convergence "
    "to any real limit or a division by zero."
)

def split_ops(s: str) -> Set[str]:
    return {x for x in s.split(";") if x}

def concrete_s2(r: dict) -> str:
    expr = r["template_expr"]
    if r["source_kind"] != "size_le_2_enum":
        return expr
    bindings = dict(part.strip().split("=") for part in r["filling"].split(",") if part.strip())
    return re.sub(r"\b([ub][12])\b", lambda m: bindings.get(m.group(1), m.group(1)), expr)

def expr_dependencies(expr: str) -> Tuple[Set[str], Set[str]]:
    tree = ast.parse(expr, mode="eval")
    ops, consts = set(), set()
    class V(ast.NodeVisitor):
        def visit_Call(self, node):
            ops.add(node.func.id)
            for arg in node.args:
                self.visit(arg)
        def visit_Name(self, node):
            if node.id in ("e", "pi"):
                consts.add(node.id)
        def visit_Constant(self, node):
            consts.add(str(node.value))
        def visit_UnaryOp(self, node):
            if isinstance(node.op, ast.USub) and isinstance(node.operand, ast.Constant):
                consts.add("-" + str(node.operand.value))
            else:
                self.generic_visit(node)
    V().visit(tree)
    return ops, consts

def const_deps(c: str) -> Set[str]:
    if c == "e": return {"exp"}
    if c == "pi": return {"arctan"}
    if c == "-1": return {"minus"}
    return set()

def closure(seed: Set[str], edges: List[Tuple[str, frozenset]]) -> Set[str]:
    known = set(seed)
    changed = True
    while changed:
        changed = False
        for target, deps in edges:
            if target not in known and deps.issubset(known):
                known.add(target)
                changed = True
    return known

def exact_min_generating_sets(all_ops: List[str], edges: List[Tuple[str, frozenset]], max_solutions: int = 10) -> dict:
    by_t: Dict[str, List[frozenset]] = {op: [] for op in all_ops}
    for t, deps in edges:
        if t in by_t and t not in deps:
            by_t[t].append(deps)
    clean_edges: List[Tuple[str, frozenset]] = []
    for t, dlist in by_t.items():
        uniq = sorted(set(dlist), key=len)
        minimal: List[frozenset] = []
        for d in uniq:
            if not any(m.issubset(d) for m in minimal):
                minimal.append(d)
        by_t[t] = minimal
        for m in minimal:
            clean_edges.append((t, m))

    zero_in = {op for op in all_ops if not by_t[op]}
    base_closed = closure(zero_in, clean_edges)
    remaining = sorted(set(all_ops) - base_closed)
    if not remaining:
        return {"min_size": len(zero_in), "zero_in_degree_in_regime": sorted(zero_in), "sample_sets": [sorted(zero_in)]}

    solutions: List[List[str]] = []
    visited: Set[Tuple[frozenset, int]] = set()

    def dfs(seed: frozenset, closed: Set[str], budget: int) -> None:
        if len(solutions) >= max_solutions:
            return
        state = (seed, budget)
        if state in visited:
            return
        visited.add(state)
        uncovered = [op for op in all_ops if op not in closed]
        if not uncovered:
            sol = sorted(seed)
            if sol not in solutions:
                solutions.append(sol)
            return
        if budget == 0:
            return
        def cone(t: str) -> List[str]:
            c = {t}; q = [t]
            while q:
                cur = q.pop()
                for d in by_t[cur]:
                    for x in d:
                        if x not in closed and x not in c:
                            c.add(x); q.append(x)
            return sorted(c)
        pivot = min(uncovered, key=lambda t: len(cone(t)))
        cands = sorted(cone(pivot), key=lambda c: -len(closure(closed | {c}, clean_edges)))
        for c in cands:
            if c in seed:
                continue
            dfs(seed | {c}, closure(closed | {c}, clean_edges), budget - 1)
            if len(solutions) >= max_solutions:
                return

    best_size = None
    for k in range(1, len(remaining) + 1):
        visited.clear()
        dfs(frozenset(zero_in), set(base_closed), k)
        if solutions:
            best_size = len(zero_in) + k
            break

    return {"min_size": best_size, "zero_in_degree_in_regime": sorted(zero_in), "sample_sets": solutions}

def make_graph(
    s2_rows: List[dict],
    s3_rows: List[dict],
    s4_rows: List[dict],
    *,
    allowed2: Set[str],
    include4: bool,
    proved_only: bool,
    strict_only: bool,
) -> List[dict]:
    out = []
    # Stage 2
    for r in s2_rows:
        if r["target"] not in OP_SET or r["evidence_level"] not in allowed2:
            continue
        domain = S2_STRICT_RECIPES.get(r["lean_theorem"], "")
        is_s = r["equivalence"] == "strict" or bool(domain)
        if strict_only and not is_s:
            continue
        expr = concrete_s2(r)
        _, consts = expr_dependencies(expr)
        d = split_ops(r["used_ops"]) & OP_SET
        for c in consts:
            d |= const_deps(c)
        out.append({
            "source": "stage2", "target": r["target"], "expr": expr, "deps": sorted(d),
            "equivalence": "strict" if is_s else r["equivalence"],
            "evidence_level": r["evidence_level"], "lean_theorem": r["lean_theorem"],
            "domain_theorem": domain,
        })
    # Stage 3
    for r in s3_rows:
        if r["target"] not in OP_SET:
            continue
        if proved_only and r["evidence_level"] != "proved_lean":
            continue
        if strict_only and r["equivalence"] != "strict":
            continue
        d = split_ops(r["dep_ops"]) & OP_SET
        for c in split_ops(r["used_consts"]):
            d |= const_deps(c)
        domain = r["lean_theorem"] if r["lean_theorem"].startswith("OperatorMapDomains.") else ""
        out.append({
            "source": "stage3", "target": r["target"], "expr": r["expr"], "deps": sorted(d),
            "equivalence": r["equivalence"], "evidence_level": r["evidence_level"],
            "lean_theorem": r["lean_theorem"], "domain_theorem": domain,
        })
    out.append({
        "source": "catalog_sigma", "target": "sigma", "expr": "inv(add(1, exp(minus(x))))",
        "deps": ["add", "exp", "inv", "minus"], "equivalence": "strict",
        "evidence_level": "proved_lean",
        "lean_theorem": "OperatorMapStage3.sigma_via_inv_add_exp_minus", "domain_theorem": "",
    })
    # Stage 4 mechanical recursion
    if include4:
        for r in s4_rows:
            if r["target"] not in OP_SET:
                continue
            if proved_only and r["evidence_level"] != "proved_lean":
                continue
            if strict_only and r["equivalence"] != "strict":
                continue
            d = split_ops(r["used_ops"]) & OP_SET
            out.append({
                "source": f"stage4_{r['family']}", "target": r["target"], "expr": r["expr"],
                "deps": sorted(d), "equivalence": r["equivalence"],
                "evidence_level": r["evidence_level"], "lean_theorem": r["lean_theorem"],
                "domain_theorem": "",
                "initialization": r.get("initialization", ""),
                "counter_cost": r.get("counter_cost", ""),
            })
    return [e for e in out if e["deps"] and e["target"] not in e["deps"]]

def derive_steps(seed: List[str], graph: List[dict]) -> Tuple[List[dict], Set[str]]:
    known = set(seed)
    steps = []
    # Prefer Stage 2/3 proved strict, then Stage 4 recursion, shorter expr first
    ordered = sorted(graph, key=lambda e: (0 if e["source"].startswith("stage4") else 1, 0 if e["domain_theorem"] else 1, len(e["expr"])))
    while True:
        added = False
        for e in ordered:
            if e["target"] not in known and set(e["deps"]).issubset(known):
                steps.append({"step": len(steps) + 1, **e})
                known.add(e["target"])
                added = True
        if not added:
            break
    return steps, known

def main() -> None:
    # 1. Annotate stage4_all_routes.csv
    raw_s4 = list(csv.DictReader((OUT_DIR / "stage4_all_routes.csv").open(encoding="utf-8")))
    s4_annotated = []
    for r in raw_s4:
        key = (r["target"], r["expr"])
        if key in STAGE4_PROVED:
            eq, thm = STAGE4_PROVED[key]
            ev = "proved_lean"
        else:
            eq = "strict_on_grid_unproved" if r["domain_status"] == "strict_on_grid" else ("constant" if r["domain_status"] == "constant" else "domain_restricted")
            thm = ""
            ev = "numerical_only"
        s4_annotated.append({
            **r,
            "equivalence": eq,
            "evidence_level": ev,
            "lean_theorem": thm,
        })

    with (OUT_DIR / "stage4_routes_annotated.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(s4_annotated[0].keys()))
        w.writeheader()
        w.writerows(s4_annotated)

    graph_s4 = list(csv.DictReader((OUT_DIR / "stage4_alternative_routes.csv").open(encoding="utf-8")))
    for r in graph_s4:
        if r["evidence_level"] != "proved_lean" and r["equivalence"] == "strict":
            r["equivalence"] = "strict_on_grid_unproved"

    # 2. Load read-only Stage 2 and Stage 3 tables
    s2_rows = list(csv.DictReader((READONLY_BASE / "stage2_rebuild_edges.csv").open(encoding="utf-8")))
    s3_rows = list(csv.DictReader((READONLY_S3 / "longer_routes.csv").open(encoding="utf-8")))

    lean = {"proved_lean"}
    all2 = lean | {"exact_symbolic_stage1", "numerical_grid"}

    specs = {
        "S3_baseline_proved_strict":          dict(allowed2=lean, include4=False, proved_only=True,  strict_only=True),
        "S4_recursion_proved_strict":         dict(allowed2=lean, include4=True,  proved_only=True,  strict_only=True),
        "S4_recursion_all_strict":            dict(allowed2=all2, include4=True,  proved_only=False, strict_only=True),
        "D1_baseline_proved_all_equiv":       dict(allowed2=lean, include4=False, proved_only=True,  strict_only=False),
        "D4_recursion_proved_all_equiv":      dict(allowed2=lean, include4=True,  proved_only=True,  strict_only=False),
        "D4_recursion_all_all_equiv":         dict(allowed2=all2, include4=True,  proved_only=False, strict_only=False),
    }

    report: Dict[str, Any] = {
        "strict_recursive_convention": CONVENTION,
        "initialization": {
            "free": ["constants 1 and 2", "inputs x and y", "declared starting values 1 and 2", "counter start n = 1"],
            "counter": "If a Family C term recurrence uses n, the increment n' = add(n, 1) charges add.",
            "zero_accumulator": [z for z, _ in ZERO_CONSTRUCTIONS],
            "zero_scope": "The declared zero constructions use only rational operators; other catalog operators, such as ln(1), are not used as zero constructors here.",
        },
        "generating_sets": {},
        "rational_seed_reach": {},
    }
    deriv_rows: List[dict] = []

    print("=== MINIMAL GENERATING SETS (STAGE 2+3 BASELINE vs +STAGE 4 MECHANICAL RECURSION) ===")
    for name, spec in specs.items():
        graph = make_graph(s2_rows, s3_rows, graph_s4, **spec)
        edges = [(e["target"], frozenset(e["deps"])) for e in graph]
        res = exact_min_generating_sets(ALL_OPS, edges, max_solutions=10)
        res["edge_count"] = len(graph)
        res["stage4_edges_included"] = sum(1 for e in graph if e["source"].startswith("stage4"))
        report["generating_sets"][name] = res
        print(f"  {name}: min_size = {res['min_size']} | 0-in-deg = {res['zero_in_degree_in_regime']} | s4_edges = {res['stage4_edges_included']}")
        for ex in res["sample_sets"][:4]:
            print(f"    example: {ex}")

        # Record full derivation for first sample minimal generating set of the 2 main Stage 4 proved regimes
        if name in ("S4_recursion_proved_strict", "D4_recursion_proved_all_equiv") and res["sample_sets"]:
            seed = res["sample_sets"][0]
            steps, reached = derive_steps(seed, graph)
            assert reached == OP_SET, f"Incomplete derivation for {name}: missing {OP_SET - reached}"
            for st in steps:
                deriv_rows.append({
                    "regime": name,
                    "seed": ";".join(seed),
                    "step": st["step"],
                    "target": st["target"],
                    "expr": st["expr"],
                    "deps": ";".join(st["deps"]),
                    "equivalence": st["equivalence"],
                    "evidence_level": st["evidence_level"],
                    "lean_theorem": st["lean_theorem"],
                    "source": st["source"],
                    "initialization": st.get("initialization", ""),
                    "counter_cost": st.get("counter_cost", ""),
                })

        # Purely rational seed reachability
        rat_seeds = {
            "all_9_rational": RATIONAL_OPS,
            "stage1_strict_basis_avg_div_mul_sub": ["avg", "div", "mul", "sub"],
            "stage1_val_basis_avg_div_sub": ["avg", "div", "sub"],
            "add_div_only": ["add", "div"],
            "avg_inv_only": ["avg", "inv"],
        }
        reach_map = {}
        for rname, rseed in rat_seeds.items():
            steps, reached = derive_steps(rseed, graph)
            reach_map[rname] = {
                "seed": rseed,
                "reached_count": len(reached),
                "reached_ops": sorted(reached),
                "non_rational_reached": sorted(reached - set(RATIONAL_OPS)),
                "missing_ops": sorted(OP_SET - reached),
            }
            if name in ("S4_recursion_proved_strict", "D4_recursion_proved_all_equiv"):
                for st in steps:
                    deriv_rows.append({
                        "regime": f"{name}__from_rational_basis" if rname == "stage1_strict_basis_avg_div_mul_sub" else f"{name}__from_{rname}",
                        "seed": ";".join(rseed),
                        "step": st["step"],
                        "target": st["target"],
                        "expr": st["expr"],
                        "deps": ";".join(st["deps"]),
                        "equivalence": st["equivalence"],
                        "evidence_level": st["evidence_level"],
                        "lean_theorem": st["lean_theorem"],
                        "source": st["source"],
                        "initialization": st.get("initialization", ""),
                        "counter_cost": st.get("counter_cost", ""),
                    })
        report["rational_seed_reach"][name] = reach_map

    # Sensitivity check: remove the counter and zero charges from the recorded alternatives.
    # This uses the recovered charged antichains; a separate uncharged recovery is not performed.
    report["charging_note"] = (
        "All Stage 4 edges above charge the counter and A0 = 0. "
        "The comparison below removes those charges from the same recovered alternatives."
    )
    uncharged = []
    for r in graph_s4:
        uncharged.append({**r, "used_ops": r["expression_ops"]})
    sensitivity = {}
    for name in ("S4_recursion_proved_strict", "D4_recursion_proved_all_equiv"):
        graph = make_graph(s2_rows, s3_rows, uncharged, **specs[name])
        edges = [(e["target"], frozenset(e["deps"])) for e in graph]
        res = exact_min_generating_sets(ALL_OPS, edges, max_solutions=1)
        seeds = {
            "stage1_strict_basis_avg_div_mul_sub": ["avg", "div", "mul", "sub"],
            "all_9_rational": RATIONAL_OPS,
            "add_div_only": ["add", "div"],
            "avg_inv_only": ["avg", "inv"],
        }
        sensitivity[name] = {
            "min_size_without_charges": res["min_size"],
            "example_without_charges": res["sample_sets"][0] if res["sample_sets"] else [],
            "rational_seed_reach_without_charges": {
                k: sorted(closure(set(v), edges)) for k, v in seeds.items()
            },
        }
    report["initialization_sensitivity"] = sensitivity

    print("\n=== PURELY RATIONAL SEED REACHABILITY ===")
    for name in ("S3_baseline_proved_strict", "S4_recursion_proved_strict", "D1_baseline_proved_all_equiv", "D4_recursion_proved_all_equiv"):
        print(f"  {name}:")
        for rname in ("stage1_strict_basis_avg_div_mul_sub", "all_9_rational", "add_div_only", "avg_inv_only"):
            info = report["rational_seed_reach"][name][rname]
            print(f"    {rname:36s} -> {info['reached_count']:2d}/28 | non-rat: {info['non_rational_reached']}")

    with (OUT_DIR / "stage4_derivations.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=["regime", "seed", "step", "target", "expr", "deps", "equivalence", "evidence_level", "lean_theorem", "source", "initialization", "counter_cost"])
        w.writeheader()
        w.writerows(deriv_rows)

    (OUT_DIR / "stage4_generating_sets.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("\nWrote stage4_routes_annotated.csv, stage4_derivations.csv, stage4_generating_sets.json")

if __name__ == "__main__":
    main()
