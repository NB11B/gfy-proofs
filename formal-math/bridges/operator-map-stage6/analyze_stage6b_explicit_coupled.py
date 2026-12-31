#!/usr/bin/env python3
"""Stage 6b: Exact minimum generating sets using ONLY explicit autonomous coupled systems
(m = 1, 2, 3, NO external-counter series theorems) and proved compositions of them.
Every operator is charged, including A0 = 0 constructors whenever A0 = 0 is used.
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

# 1. Stage 4 explicit coupled systems ONLY (Family A m=1 and Family B m=2; EXCLUDE all Family C series!)
EXPLICIT_S4 = []
for r in csv.DictReader((S4 / "stage4_alternative_routes.csv").open()):
    if r["evidence_level"] != "proved_lean" or r["target"] not in S4A.OP_SET:
        continue
    if r["family"] == "C_accum_rec":
        continue  # EXCLUDE external-counter series!
    expr = r["expr"]
    theorem = r["lean_theorem"]
    if r["target"] == "sqrt" and expr == "div(add(a, div(x, a)), 2)":
        theorem = "OperatorMapStage4.heron_add_div_sqrt_strict"
    EXPLICIT_S4.append((r["target"], S5G.split(r["used_ops"]), r["equivalence"],
                        f"stage4_explicit_{r['family']}", expr, theorem))

# 2. Explicit m = 3 coupled systems from RecheckStage5 & Stage 6 / 6b (NO external counter)
EXPLICIT_COUPLED3 = [
    # arctan m=3 shifted by 1 step (no A0=0 needed): {add, div, mul}
    ("arctan", {"add", "div", "mul"}, "strict", "stage6_explicit_m3",
     "iter3(arctanCoupled3Step, s0=(t0, t1, 2))",
     "OperatorMapStage6.coupled3_arctan_no_zero_strict;OperatorMapStage6.arctanCoupled3_denoms_pos"),
    # hypot m=1 direct Heron:
    ("hypot", {"add", "avg", "div", "mul"}, "strict", "stage6_explicit_m1",
     "iter1(avg(a, div(add(mul(x, x), mul(y, y)), a)), a0=1)",
     "OperatorMapStage6.hypot_m1_strict"),
    # Strict compositions (not series):
    ("ln", {"artanh", "avg", "inv", "mul", "sub"}, "strict", "stage5_composition",
     "mul(2, artanh(sub(1, inv(avg(x, 1)))))",
     "OperatorMapStage5.composition_ln_strict"),
    ("arcsin", {"add", "arctan", "div", "mul", "sqrt", "sub"}, "strict", "stage6_composition",
     "mul(2, arctan(div(x, add(1, sqrt(sub(1, mul(x, x)))))))",
     "OperatorMapStage6.arcsin_partial_route_exact"),
    ("arcsin", {"add", "arctan", "div", "sqr", "sqrt", "sub"}, "strict", "stage6_composition",
     "add(arctan(div(x, add(1, sqrt(sub(1, sqr(x)))))), arctan(div(x, add(1, sqrt(sub(1, sqr(x)))))))",
     "OperatorMapStage6.arcsin_partial_route_exact"),
    ("arccos", {"arcsin", "sub"}, "strict", "stage6_composition",
     "sub(arcsin(1), arcsin(x))",
     "OperatorMapStage6.arccos_partial_route_exact"),
    ("arccos", {"arcsin", "arctan", "mul", "sub"}, "strict", "stage6_composition",
     "sub(mul(2, arctan(1)), arcsin(x))",
     "OperatorMapStage6.arccos_partial_route_alt_exact"),
]

# Explicit m = 3 coupled systems requiring A0 = 0 (charge every zero constructor!)
for zname, zops in ZERO_CONSTRUCTIONS:
    EXPLICIT_COUPLED3.extend([
        ("exp", {"add", "div", "mul"} | set(zops), "strict", "recheck5_explicit_m3",
         f"iter3(expCoupled3Step, s0=({zname}, 1, 1))",
         "RecheckStage5.coupled3_exp_strict"),
        ("cos", {"add", "div", "mul", "sub"} | set(zops), "strict", "recheck5_explicit_m3",
         f"iter3(cosCoupled3Step, s0=({zname}, 1, 1))",
         "RecheckStage5.coupled3_cos_strict"),
        ("sin", {"add", "div", "minus", "mul"} | set(zops), "strict", "recheck5_explicit_m3",
         f"iter3(sinCoupled3Step, s0=({zname}, x, 1))",
         "RecheckStage5.coupled3_sin_strict"),
        ("artanh", {"add", "half", "inv", "mul", "sub"} | set(zops), "strict", "stage6b_explicit_m3",
         f"iter3(artanhCoupled3Step, s0=({zname}, x, 1))",
         "OperatorMapStage6b.coupled3_artanh_strict;OperatorMapStage6b.coupled3_artanh_tendsto"),
        ("sinh", {"add", "div", "mul"} | set(zops), "strict", "stage6b_explicit_m3",
         f"iter3(sinhCoupled3Step, s0=({zname}, x, 1))",
         "OperatorMapStage6b.coupled3_sinh_strict"),
        ("cosh", {"add", "div", "mul", "sub"} | set(zops), "strict", "stage6b_explicit_m3",
         f"iter3(coshCoupled3Step, s0=({zname}, 1, 1))",
         "OperatorMapStage6b.coupled3_cosh_strict"),
        ("arctan", {"add", "div", "mul"} | set(zops), "strict", "stage6_explicit_m3",
         f"iter3(arctanCoupled3Step, s0=({zname}, div(x, add(1, mul(x, x))), 1))",
         "OperatorMapStage6.coupled3_arctan_strict;OperatorMapStage6.arctanCoupled3_denoms_pos"),
    ])

def main():
    s2_rows = list(csv.DictReader((S2 / "stage2_rebuild_edges.csv").open()))
    s3_rows = list(csv.DictReader((S2 / "stage3/longer_routes.csv").open()))

    base_strict = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=True)
    base_all    = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=False)

    extra = EXPLICIT_S4 + EXPLICIT_COUPLED3
    g_strict = base_strict + S5G.extra_to_graph(extra, strict_only=True)
    g_all    = base_all    + S5G.extra_to_graph(extra, strict_only=False)

    e_strict = [(e["target"], frozenset(e["deps"])) for e in g_strict]
    e_all    = [(e["target"], frozenset(e["deps"])) for e in g_all]

    gs_strict = S4A.exact_min_generating_sets(ALL_28, e_strict, max_solutions=20)
    gs_all    = S4A.exact_min_generating_sets(ALL_28, e_all, max_solutions=20)

    seeds = [
        ("div;mul;sub",     ["div", "mul", "sub"]),
        ("inv;mul;sub",     ["inv", "mul", "sub"]),
        ("avg;div;mul;sub", ["avg", "div", "mul", "sub"]),
        ("add;div;mul",     ["add", "div", "mul"]),
        ("div;sub",         ["div", "sub"]),
        ("exp;logx",        ["exp", "logx"]),
    ]

    seed_res = {}
    for sname, sops in seeds:
        st_s, kn_s = S4A.derive_steps(sops, g_strict)
        st_a, kn_a = S4A.derive_steps(sops, g_all)
        seed_res[sname] = {
            "proved_strict_count": len(kn_s),
            "proved_strict_missing": sorted(set(ALL_28) - kn_s),
            "proved_all_equiv_count": len(kn_a),
            "proved_all_equiv_missing": sorted(set(ALL_28) - kn_a),
            "strict_steps": [
                {"step": s["step"], "target": s["target"], "deps": s["deps"],
                 "source": s["source"], "lean_theorem": s["lean_theorem"]}
                for s in st_s
            ] if sname == "div;mul;sub" else [],
        }

    print("=== EXPLICIT COUPLED SYSTEMS ONLY (NO external-counter series) ===")
    print(f"  proved_strict   : min_size={gs_strict['min_size']} zero_in={gs_strict['zero_in_degree_in_regime']} samples={gs_strict['sample_sets'][:8]}")
    print(f"  proved_all_equiv: min_size={gs_all['min_size']} zero_in={gs_all['zero_in_degree_in_regime']} samples={gs_all['sample_sets'][:8]}")
    for sname, sr in seed_res.items():
        print(f"    seed {sname:16s}: strict={sr['proved_strict_count']:2d}/28 (miss={sr['proved_strict_missing']}) | all={sr['proved_all_equiv_count']:2d}/28 (miss={sr['proved_all_equiv_missing']})")

    print("\n=== Explicit-coupled strict derivation from {div, mul, sub} ===")
    for s in seed_res["div;mul;sub"]["strict_steps"]:
        print(f"  {s['step']:2d}: {s['target']:8s} <- [{', '.join(s['deps'])}] | {s['source']} | {s['lean_theorem']}")

    out = {
        "proved_strict": gs_strict,
        "proved_all_equiv": gs_all,
        "rational_seeds": seed_res,
    }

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
    _point_partial(out)
    (OUT / "stage6b_explicit_coupled_generating_sets.json").write_text(json.dumps(out, indent=2))
    print("\nWrote stage6b_explicit_coupled_generating_sets.json")

if __name__ == "__main__":
    main()
