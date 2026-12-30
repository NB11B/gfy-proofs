#!/usr/bin/env python3
"""
Stage 3 Pillar 1 Analysis (v2):
1. Annotates stage3/longer_routes.csv with lean_theorem and upgrades all Lean-proved
   Stage-3 routes to evidence_level = "proved_lean", auditing every theorem against
   OperatorMapStage3.lean (plus checking Stage-2 catalog sigma recipe).
2. Audits catalog-recipe rediscovery across all real Stage-2 catalog recipes & bridges.
3. Computes exact minimal generating sets OVER THE RECORDED ROUTES ONLY, strictly
   separating STRICT (exact real domain match) from DOMAIN-RESTRICTED (value_only /
   domain_guarded) regimes, with constant source dependencies ALWAYS enforced
   (e <- exp, pi <- arctan, and checking -1 <- minus).
"""
from __future__ import annotations
import csv
import json
import re
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
S3 = BASE / "stage3"

ALL_OPS = [
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
    "add", "sub", "mul", "div", "avg", "logx", "pow", "hypot",
]
OP_SET = set(ALL_OPS)

# Stage-2 recipes with explicit Option-valued domain-and-value proofs.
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

# Exact (target, expr) -> lean_theorem map for routes in longer_routes.csv
STAGE3_PROVED = {
    ("sigma",  "avg(1, tanh(half(x)))"):          "OperatorMapStage3.sigma_via_avg_tanh_half",
    ("ln",     "logx(e, x)"):                     "OperatorMapStage3.ln_via_logx_exp_one",
    ("div",    "logx(exp(y), exp(x))"):           "OperatorMapStage3.div_via_logx_exp",
    ("inv",    "div(1, x)"):                      "OperatorMapStage3.inv_via_div_one",
    ("half",   "div(x, 2)"):                      "OperatorMapStage3.half_via_div_two",
    ("minus",  "ln(inv(exp(x)))"):                "OperatorMapStage3.minus_via_ln_inv_exp",
    ("sub",    "ln(div(exp(x), exp(y)))"):        "OperatorMapStage3.sub_via_ln_div_exp",
    ("mul",    "ln(pow(exp(x), y))"):             "OperatorMapStage3.mul_via_ln_pow_exp",
    ("exp",    "add(cosh(x), sinh(x))"):          "OperatorMapStage3.exp_via_add_sinh_cosh",
    ("sin",    "cos(sub(arcsin(1), x))"):         "OperatorMapStage3.sin_via_cos_sub_arcsin_one",
    ("cos",    "sin(add(x, arcsin(1)))"):         "OperatorMapStage3.cos_via_sin_add_arcsin_one",
    ("arccos", "sub(arcsin(1), arcsin(x))"):      "OperatorMapStage3.arccos_via_sub_arcsin_one",
    ("arctan", "arcsin(div(x, hypot(x, 1)))"):    "OperatorMapStage3.arctan_via_arcsin_div_hypot",
    ("sinh",   "tan(arcsin(tanh(x)))"):           "OperatorMapStage3.sinh_via_tan_arcsin_tanh",
    ("arsinh", "artanh(sin(arctan(x)))"):         "OperatorMapStage3.arsinh_via_artanh_sin_arctan",
    ("artanh", "arsinh(tan(arcsin(x)))"):         "OperatorMapStage3.artanh_via_arsinh_tan_arcsin",
    ("cosh",   "hypot(1, sinh(x))"):               "OperatorMapStage3.cosh_via_hypot_sinh",
    ("avg",    "sub(x, half(sub(x, y)))"):         "OperatorMapStage3.avg_via_sub_half_sub",
    ("tan",    "div(sin(x), cos(x))"):             "OperatorMapDomains.tan_via_div_sin_cos_strict",
    ("tanh",   "div(sinh(x), cosh(x))"):           "OperatorMapDomains.tanh_via_div_sinh_cosh_strict",
    ("logx",   "div(ln(y), ln(x))"):               "OperatorMapDomains.logx_via_div_ln_strict",
    ("pow",    "exp(mul(y, ln(x)))"):              "OperatorMapDomains.pow_via_exp_mul_ln_strict",
    ("hypot",  "sqrt(add(sqr(x), sqr(y)))"):       "OperatorMapDomains.hypot_via_sqrt_add_sqr_strict",
    ("add",    "ln(mul(exp(x), exp(y)))"):         "OperatorMapDomains.exp_ln_bridge_add_strict",
}

# The catalog sigma recipe is recorded separately in stage3_analysis.json as an extra edge.

def load_lean_theorems(path: Path) -> set[str]:
    text = path.read_text(encoding="utf-8")
    ns_m = re.search(r"namespace\s+([A-Za-z0-9_]+)", text)
    ns = ns_m.group(1) if ns_m else ""
    out = set()
    for m in re.finditer(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, re.M):
        out.add(f"{ns}.{m.group(1)}" if ns else m.group(1))
    return out

def closure(seed: set[str], edges: list[tuple[str, frozenset[str]]]) -> set[str]:
    known = set(seed)
    changed = True
    while changed:
        changed = False
        for target, deps in edges:
            if target not in known and deps.issubset(known):
                known.add(target)
                changed = True
    return known

def exact_min_generating_sets(
    all_ops: list[str],
    edges: list[tuple[str, frozenset[str]]],
    max_solutions: int = 6,
) -> dict:
    by_t: dict[str, list[frozenset[str]]] = {op: [] for op in all_ops}
    for t, deps in edges:
        if t in by_t and t not in deps and deps.issubset(OP_SET):
            by_t[t].append(deps)
    clean_edges: list[tuple[str, frozenset[str]]] = []
    for t, dlist in by_t.items():
        uniq = sorted(set(dlist), key=len)
        minimal = []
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
        return {
            "min_size": len(zero_in),
            "zero_in_degree_in_regime": sorted(zero_in),
            "sample_sets": [sorted(zero_in)],
        }

    solutions: list[list[str]] = []
    visited: set[tuple[frozenset[str], int]] = set()

    def dfs(seed: frozenset[str], closed: set[str], budget: int) -> None:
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
        def cone(t: str) -> list[str]:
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

    return {
        "min_size": best_size,
        "zero_in_degree_in_regime": sorted(zero_in),
        "sample_sets": solutions,
    }

def all_theorems() -> set[str]:
    out: set[str] = set()
    for mod in ("OperatorMap", "OperatorMapStage2", "OperatorMapStage3", "OperatorMapDomains"):
        out |= load_lean_theorems(BASE / f"{mod}.lean")
    return out

def split_ops(s: str) -> set[str]:
    return {x for x in s.split(";") if x}

def concrete_s2(r: dict) -> str:
    expr = r["template_expr"]
    if r["source_kind"] != "size_le_2_enum":
        return expr
    bindings = dict(part.strip().split("=") for part in r["filling"].split(",") if part.strip())
    return re.sub(r"\b([ub][12])\b", lambda m: bindings.get(m.group(1), m.group(1)), expr)

def expr_dependencies(expr: str) -> tuple[set[str], set[str]]:
    import ast
    tree = ast.parse(expr, mode="eval")
    ops, consts = set(), set()
    class V(ast.NodeVisitor):
        def visit_Call(self, node):
            ops.add(node.func.id)
            for arg in node.args:
                self.visit(arg)
            if any(k for k in node.keywords):
                raise ValueError(expr)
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

PI_FULL_DEPS = {"arctan", "add", "div", "mul"}

def const_deps(c: str, full_pi: bool = False) -> set[str]:
    if c == "e": return {"exp"}
    if c == "pi": return set(PI_FULL_DEPS) if full_pi else {"arctan"}
    if c == "-1": return {"minus"}
    return set()

def make_graph(s2_rows: list[dict], s3_rows: list[dict], *, allowed2: set[str],
               include3: bool, proved3: bool, strict_only: bool, full_pi: bool = False) -> list[dict]:
    out = []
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
            d |= const_deps(c, full_pi)
        out.append({"source": "stage2", "target": r["target"], "expr": expr, "deps": sorted(d),
                    "used_consts": sorted(consts), "equivalence": "strict" if is_s else r["equivalence"],
                    "evidence_level": r["evidence_level"], "lean_theorem": r["lean_theorem"],
                    "domain_theorem": domain})
    if include3:
        for r in s3_rows:
            if r["target"] not in OP_SET: continue
            if proved3 and r["evidence_level"] != "proved_lean": continue
            if strict_only and r["equivalence"] != "strict": continue
            d = split_ops(r["dep_ops"]) & OP_SET
            for c in split_ops(r["used_consts"]):
                d |= const_deps(c, full_pi)
            domain = ""
            if r["lean_theorem"].startswith("OperatorMapDomains."):
                domain = r["lean_theorem"]
            out.append({"source": "stage3", "target": r["target"], "expr": r["expr"], "deps": sorted(d),
                        "used_consts": sorted(split_ops(r["used_consts"])), "equivalence": r["equivalence"],
                        "evidence_level": r["evidence_level"], "lean_theorem": r["lean_theorem"],
                        "domain_theorem": domain})
        out.append({"source": "catalog_sigma", "target": "sigma", "expr": "inv(add(1, exp(minus(x))))",
                    "deps": ["add", "exp", "inv", "minus"], "used_consts": ["1"], "equivalence": "strict",
                    "evidence_level": "proved_lean",
                    "lean_theorem": "OperatorMapStage3.sigma_via_inv_add_exp_minus", "domain_theorem": ""})
    return [e for e in out if e["deps"] and e["target"] not in e["deps"]]

def derivation(seed: list[str], graph: list[dict]) -> list[dict]:
    known = set(seed)
    steps = []
    # Prefer routes that have an explicit Option-valued strictness proof.
    ordered = sorted(graph, key=lambda e: (0 if e["domain_theorem"] else 1, len(e["expr"])))
    while True:
        added = False
        for e in ordered:
            if e["target"] not in known and set(e["deps"]).issubset(known):
                steps.append({"step": len(steps) + 1, **e,
                              "available_dependencies": sorted(e["deps"])})
                known.add(e["target"])
                added = True
        if not added:
            break
    assert known == OP_SET, sorted(OP_SET - known)
    return steps

def main() -> None:
    import enum_longer_routes as E
    theorems = all_theorems()
    for dep_th in S2_STRICT_RECIPES.values():
        assert dep_th in theorems, dep_th

    s3_rows = list(csv.DictReader((S3 / "longer_routes.csv").open(encoding="utf-8")))
    matched = set()
    for r in s3_rows:
        key = (r["target"], r["expr"])
        ops, consts = expr_dependencies(r["expr"])
        expected = set(ops)
        for c in consts:
            expected |= const_deps(c)
        assert ops == split_ops(r["used_ops"]), r
        assert consts == split_ops(r["used_consts"]), r
        assert expected == split_ops(r["dep_ops"]), r
        assert r["target"] not in expected, r
        if key in STAGE3_PROVED:
            thm = STAGE3_PROVED[key]
            assert thm in theorems, f"Missing Lean theorem: {thm}"
            r["evidence_level"] = "proved_lean"
            r["lean_theorem"] = thm
            matched.add(key)
        else:
            r["evidence_level"] = "numerical_grid"
            r["lean_theorem"] = ""

    missing = set(STAGE3_PROVED) - matched
    if missing:
        print("Mapped theorems whose expressions are not retained:", sorted(missing))

    with (S3 / "longer_routes.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=["arity", "target", "size", "expr", "used_ops", "used_consts",
                                          "dep_ops", "equivalence", "evidence_level", "lean_theorem"])
        w.writeheader()
        w.writerows(s3_rows)

    s2_rows = list(csv.DictReader((BASE / "stage2_rebuild_edges.csv").open(encoding="utf-8")))
    lean = {"proved_lean"}
    specs = {
        "S1_stage2_proved_strict": dict(allowed2=lean, include3=False, proved3=True, strict_only=True),
        "S2_stage2_proved_all_equiv": dict(allowed2=lean, include3=False, proved3=True, strict_only=False),
        "S3_stage2_plus_stage3_proved_strict": dict(allowed2=lean, include3=True, proved3=True, strict_only=True),
        "S4_all_recorded_strict": dict(allowed2=lean | {"exact_symbolic_stage1", "numerical_grid"},
                                       include3=True, proved3=False, strict_only=True),
        "D1_stage2_plus_stage3_proved_all_equiv": dict(allowed2=lean, include3=True, proved3=True, strict_only=False),
        "D2_all_recorded_all_equiv": dict(allowed2=lean | {"exact_symbolic_stage1", "numerical_grid"},
                                          include3=True, proved3=False, strict_only=False),
    }
    gen_report = {}
    derivations = {}
    chosen = {
        "S3_stage2_plus_stage3_proved_strict": ["arcsin", "exp", "logx", "mul", "sin", "sqrt"],
        "D1_stage2_plus_stage3_proved_all_equiv": ["arcsin", "exp", "logx", "sin"],
    }
    sensitivity = {}
    print("=== MINIMAL GENERATING SETS OVER RECORDED ROUTES ===")
    for name, spec in specs.items():
        graph = make_graph(s2_rows, s3_rows, **spec)
        edges = [(e["target"], frozenset(e["deps"])) for e in graph]
        if spec["proved3"]:
            assert all(e["evidence_level"] == "proved_lean" and e["lean_theorem"] in theorems for e in graph)
        if spec["strict_only"]:
            assert all(e["equivalence"] == "strict" for e in graph)
        res = exact_min_generating_sets(ALL_OPS, edges, max_solutions=5)
        res["edge_count"] = len(graph)
        res["stage2_evidence"] = sorted(spec["allowed2"])
        gen_report[name] = res
        print(f"  {name}: min_size = {res['min_size']} | 0-in-deg = {res['zero_in_degree_in_regime']}")
        for ex in res["sample_sets"][:3]:
            print("    example:", ex)
        fg = make_graph(s2_rows, s3_rows, full_pi=True, **spec)
        fres = exact_min_generating_sets(ALL_OPS, [(e["target"], frozenset(e["deps"])) for e in fg], max_solutions=1)
        sensitivity[name] = {"min_size": fres["min_size"], "sample_sets": fres["sample_sets"]}
        print("    with pi additionally charging add, div, mul:", fres["min_size"])
        if name in chosen:
            seed = sorted(chosen[name])
            if len(seed) != res["min_size"] or closure(set(seed), edges) != OP_SET:
                seed = res["sample_sets"][0]
            steps = derivation(seed, graph)
            derivations[name] = {"seed": seed, "steps": steps}

    with (S3 / "derivations.csv").open("w", newline="", encoding="utf-8") as fh:
        fields = ["regime", "step", "target", "expr", "deps", "equivalence", "evidence_level",
                  "lean_theorem", "domain_theorem", "source"]
        w = csv.DictWriter(fh, fieldnames=fields)
        w.writeheader()
        for name, dv in derivations.items():
            for st in dv["steps"]:
                w.writerow({"regime": name, **{k: (";".join(st[k]) if isinstance(st[k], list) else st[k])
                                                  for k in fields if k != "regime"}})

    s2_recipes = [r for r in s2_rows if r["source_kind"] in ("catalog_lowering", "proved_bridge")
                  and r["evidence_level"] == "proved_lean"]
    s3_by_target: dict[str, list[dict]] = {}
    for r in s3_rows:
        s3_by_target.setdefault(r["target"], []).append(r)

    rediscovery = []
    print("\n=== CATALOG RECIPE REDISCOVERY AUDIT ===")
    for rec in s2_recipes:
        t, expr = rec["target"], rec["template_expr"]
        cands = s3_by_target.get(t, [])
        exact_hit = any(c["expr"] == expr for c in cands)
        alts = [c["expr"] for c in cands if c["expr"] != expr][:3]
        rediscovery.append({"target": t, "catalog_expr": expr, "exact_rediscovered": exact_hit,
                            "num_stage3_routes": len(cands), "sample_alternatives": alts})
        print(f"  [{'REDISCOVERED' if exact_hit else ('ALT_FOUND' if alts else 'MISSED'):12s}] {t:7s} <- {expr}")

    out = {"generating_sets": gen_report, "pi_full_arithmetic_sensitivity": sensitivity,
           "derivations": derivations, "stage2_strict_recipe_domain_theorems": S2_STRICT_RECIPES,
           "rediscovery": rediscovery}
    (S3 / "stage3_analysis.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Linked {len(matched)} Stage-3 CSV routes to Lean theorems.")

if __name__ == "__main__":
    main()
