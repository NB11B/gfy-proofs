#!/usr/bin/env python3
"""Stage 6 generating sets and rational-seed reach.
Combines the Stage 5 proved graph (read-only) with Stage 6 supplied proved routes,
charging every operator used (including A0=0 when used, counter increment k'=add(k,1),
and all composition ops).
"""
import csv, json, sys
sys.dont_write_bytecode = True
from pathlib import Path

S5 = Path(__file__).resolve().parent.parent / "operator-map-stage5"
S2 = S5.parent / "operator-map"
S4 = S5.parent / "operator-map-stage4"
OUT = Path(__file__).resolve().parent

sys.path.insert(0, str(S5))
import stage4_analysis_lib as S4A
import analyze_stage5_generating_sets as S5G

ALL_28 = S4A.ALL_OPS
ZERO_CONSTRUCTIONS = S4A.ZERO_CONSTRUCTIONS

# Stage 6 supplied proved routes (every operator explicitly charged)
STAGE6_ROUTES = [
    # arctan m=3 shifted by 1 step (no A0=0 needed): {add, div, mul}
    ("arctan", {"add", "div", "mul"}, "strict", "stage6_supplied",
     "iter3(arctanCoupled3Step, s0=(div(x,add(1,mul(x,x))), mul(t0,mul(div(2,add(1,2)),div(mul(x,x),add(1,mul(x,x))))), 2))",
     "OperatorMapStage6.coupled3_arctan_no_zero_strict;OperatorMapStage6.arctanCoupled3_denoms_pos"),
    # arcsin strict composition on [-1, 1] from arctan + sqrt:
    ("arcsin", {"add", "arctan", "div", "mul", "sqrt", "sub"}, "strict", "stage6_supplied",
     "mul(2, arctan(div(x, add(1, sqrt(sub(1, mul(x, x)))))))",
     "OperatorMapStage6.arcsin_partial_route_exact"),
    ("arcsin", {"add", "arctan", "div", "sqr", "sqrt", "sub"}, "strict", "stage6_supplied",
     "add(arctan(div(x, add(1, sqrt(sub(1, sqr(x)))))), arctan(div(x, add(1, sqrt(sub(1, sqr(x)))))))",
     "OperatorMapStage6.arcsin_partial_route_exact"),
    # arccos strict composition on [-1, 1] from arcsin + sub:
    ("arccos", {"arcsin", "sub"}, "strict", "stage6_supplied",
     "sub(arcsin(1), arcsin(x))",
     "OperatorMapStage6.arccos_partial_route_exact"),
    ("arccos", {"arcsin", "arctan", "mul", "sub"}, "strict", "stage6_supplied",
     "sub(mul(2, arctan(1)), arcsin(x))",
     "OperatorMapStage6.arccos_partial_route_alt_exact"),
    # hypot m=1 direct Heron:
    ("hypot", {"add", "avg", "div", "mul"}, "strict", "stage6_supplied",
     "iter1(avg(a, div(add(mul(x, x), mul(y, y)), a)), a0=1)",
     "OperatorMapStage6.hypot_m1_strict"),
]
for zname, zops in ZERO_CONSTRUCTIONS:
    STAGE6_ROUTES.append((
        "arctan", {"add", "div", "mul"} | set(zops), "strict", "stage6_supplied",
        f"iter3(arctanCoupled3Step, s0=({zname}, div(x, add(1, mul(x, x))), 1))",
        "OperatorMapStage6.coupled3_arctan_strict;OperatorMapStage6.arctanCoupled3_denoms_pos",
    ))

def main():
    s2_rows = list(csv.DictReader((S2 / "stage2_rebuild_edges.csv").open()))
    s3_rows = list(csv.DictReader((S2 / "stage3/longer_routes.csv").open()))

    base_strict = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=True)
    base_all    = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=False)

    # Stage 5 full proved pool (composition_n8_separate = inherited(5) + N3 + N7_CSEP + N8_CSEP + COMPOSITION[8])
    r8 = S5G.inherited(5) + S5G.STAGE5_PROVED_N3 + S5G.STAGE5_PROVED_N7_CSEP + S5G.STAGE5_PROVED_N8_CSEP
    s5_comp8 = r8 + S5G.COMPOSITION[8]
    s6_full = s5_comp8 + STAGE6_ROUTES

    levels = [
        ("stage5_composition_n8", s5_comp8),
        ("stage6_with_inv_trig", s6_full),
    ]

    seeds_to_track = [
        ("avg;div;mul;sub", ["avg", "div", "mul", "sub"]),
        ("div;mul;sub",     ["div", "mul", "sub"]),
        ("add;div;mul;sub", ["add", "div", "mul", "sub"]),
        ("add;div;mul",     ["add", "div", "mul"]),
        ("div;sub",         ["div", "sub"]),
        ("add;div",         ["add", "div"]),
        ("exp;logx",        ["exp", "logx"]),
        ("exp;logx;mul",    ["exp", "logx", "mul"]),
    ]

    report = {}
    for label, extra in levels:
        g_strict = base_strict + S5G.extra_to_graph(extra, strict_only=True)
        g_all    = base_all    + S5G.extra_to_graph(extra, strict_only=False)

        e_strict = [(e["target"], frozenset(e["deps"])) for e in g_strict]
        e_all    = [(e["target"], frozenset(e["deps"])) for e in g_all]

        gs_strict = S4A.exact_min_generating_sets(ALL_28, e_strict, max_solutions=20)
        gs_all    = S4A.exact_min_generating_sets(ALL_28, e_all, max_solutions=20)

        seed_res = {}
        for sname, sops in seeds_to_track:
            st_s, kn_s = S4A.derive_steps(sops, g_strict)
            st_a, kn_a = S4A.derive_steps(sops, g_all)
            seed_res[sname] = {
                "proved_strict_count": len(kn_s),
                "proved_strict_missing": sorted(set(ALL_28) - kn_s),
                "proved_all_equiv_count": len(kn_a),
                "proved_all_equiv_missing": sorted(set(ALL_28) - kn_a),
            }
            if label == "stage6_with_inv_trig" and sname in ("div;mul;sub", "avg;div;mul;sub", "exp;logx"):
                seed_res[sname]["strict_steps"] = [
                    {"step": s["step"], "target": s["target"], "deps": s["deps"], "source": s["source"], "lean_theorem": s["lean_theorem"]}
                    for s in st_s
                ]
                seed_res[sname]["all_equiv_steps"] = [
                    {"step": s["step"], "target": s["target"], "deps": s["deps"], "source": s["source"], "lean_theorem": s["lean_theorem"]}
                    for s in st_a
                ]

        report[label] = {
            "proved_strict": gs_strict,
            "proved_all_equiv": gs_all,
            "rational_seeds": seed_res,
        }
        print(f"=== {label} ===")
        print(f"  proved_strict   : min_size={gs_strict['min_size']} zero_in={gs_strict['zero_in_degree_in_regime']} samples={gs_strict['sample_sets'][:6]}")
        print(f"  proved_all_equiv: min_size={gs_all['min_size']} zero_in={gs_all['zero_in_degree_in_regime']} samples={gs_all['sample_sets'][:6]}")
        for sname, sr in seed_res.items():
            print(f"    seed {sname:16s}: strict={sr['proved_strict_count']:2d}/28 (miss={sr['proved_strict_missing']}) | all={sr['proved_all_equiv_count']:2d}/28 (miss={sr['proved_all_equiv_missing']})")


    def _point_partial(o):
        if isinstance(o, dict):
            if o.get("target") == "arccos" and o.get("lean_theorem") == "OperatorMapStage3.arccos_via_sub_arcsin_one":
                o["lean_theorem"] = "OperatorMapStage6.arccos_partial_route_exact"
                o["source"] = "stage6_supplied"
            for v in o.values():
                _point_partial(v)
        elif isinstance(o, list):
            for v in o:
                _point_partial(v)
    _point_partial(report)
    (OUT / "stage6_generating_sets.json").write_text(json.dumps(report, indent=2))
    print("\nWrote stage6_generating_sets.json")

if __name__ == "__main__":
    main()
