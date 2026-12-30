#!/usr/bin/env python3
"""Stage 5 generating sets and rational-seed reach by n.
Primary levels contain no hand-supplied bridge. Composition, E1, and the
hand-supplied bridge comparison are separate tiers.
"""
import csv, json, re, sys
sys.dont_write_bytecode = True
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stage4_analysis_lib as S4A
from provenance_stage5 import provenance_of, build_index, check_route, recursion_size, split, HAND_EXPR

OUT = Path(__file__).resolve().parent
S2 = OUT.parent / "operator-map"
S4 = OUT.parent / "operator-map-stage4"
ALL_28 = S4A.ALL_OPS
ZERO_CONSTRUCTIONS = S4A.ZERO_CONSTRUCTIONS

# Copy the verified Stage 4 recursive routes and assign each its actual size.
INHERITED = []
for r in csv.DictReader((S4 / "stage4_alternative_routes.csv").open()):
    if r["evidence_level"] != "proved_lean" or r["target"] not in S4A.OP_SET:
        continue
    expr = r["expr"]
    if r["family"] == "C_accum_rec":
        expr = re.sub(r"\bn\b", "k", expr)
        init = r.get("initialization", "")
        for zname, _ in ZERO_CONSTRUCTIONS:
            if init == "A0=" + zname:
                expr = expr.replace("A0=0,", "A0=" + zname + ",", 1)
    sz = recursion_size(expr)
    theorem = r["lean_theorem"]
    if r["target"] == "sqrt" and expr == "div(add(a, div(x, a)), 2)":
        theorem = "OperatorMapStage4.heron_add_div_sqrt_strict"
    INHERITED.append((r["target"], split(r["used_ops"]), r["equivalence"],
                      f"stage4_n{sz}", expr, theorem))

def inherited(n):
    return [t for t in INHERITED if recursion_size(t[4]) <= n]

# Stage 5 NEW proved routes at n = 3 (COMPLETE, A0 = 1 — no A0 = 0 charge!)
STAGE5_PROVED_N3 = [
    ("exp", {"add", "div", "mul"}, "strict", "stage5_n3_complete",
     "fold(add, A0=1, t0=x, t'=mul(t, div(x, add(k, 1))))",
     "OperatorMapStage5.exp_series_a0_one_strict"),
    ("exp", {"add", "div"}, "domain_guarded", "stage5_n3_complete",
     "fold(add, A0=1, t0=x, t'=div(t, div(add(k, 1), x)))",
     "OperatorMapStage5.exp_series_a0_one_mul_free"),
]

# Stage 5 NEW proved routes at n = 7 (C_sep restricted sub-grammar)
STAGE5_PROVED_N7_CSEP = []
for zname, zops in ZERO_CONSTRUCTIONS:
    STAGE5_PROVED_N7_CSEP.extend([
        ("cos", {"add", "div", "mul", "sqr", "sub"} | set(zops), "strict", "stage5_n7_csep",
         f"fold(add, A0={zname}, t0=1, t'=mul(t, div(sqr(x), add(k, sub(k, sqr(add(k, k)))))))",
         "OperatorMapStage5.cos_series_n7_strict"),
        ("cosh", {"add", "div", "mul", "sqr", "sub"} | set(zops), "strict", "stage5_n7_csep",
         f"fold(add, A0={zname}, t0=1, t'=mul(t, div(sqr(x), mul(k, mul(2, add(k, sub(k, 1)))))))",
         "OperatorMapStage5.cosh_series_n7_strict"),
        ("sinh", {"add", "div", "mul", "sqr"} | set(zops), "strict", "stage5_n7_csep",
         f"fold(add, A0={zname}, t0=x, t'=mul(t, div(sqr(x), add(k, add(k, sqr(add(k, k)))))))",
         "OperatorMapStage5.sinh_series_n7_strict"),
        ("artanh", {"add", "half", "inv", "mul", "sqr", "sub"} | set(zops), "strict", "stage5_n7_csep",
         f"fold(add, A0={zname}, t0=x, t'=mul(t, mul(sqr(x), sub(1, inv(add(k, half(1)))))))",
         "OperatorMapStage5.artanh_series_n7_strict;OperatorMapStage5.artanh_series_n7_tendsto"),
    ])
HAND_BRIDGE = (
    "ln", {"add", "artanh", "div", "mul", "sub"}, "strict", "hand_supplied",
    HAND_EXPR, "OperatorMapStage5.ln_via_artanh_strict;OperatorMapStage5.ln_via_artanh_value",
)

# Stage 5 NEW proved routes at n = 8 (C_sep restricted sub-grammar)
STAGE5_PROVED_N8_CSEP = []
for zname, zops in ZERO_CONSTRUCTIONS:
    STAGE5_PROVED_N8_CSEP.append((
        "sin", {"add", "div", "minus", "mul", "sqr"} | set(zops), "strict", "stage5_n8_csep",
        f"fold(add, A0={zname}, t0=x, t'=mul(t, div(sqr(x), minus(add(k, add(k, sqr(add(k, k))))))))",
        "OperatorMapStage5.sin_series_n8_strict",
    ))

# Separate mechanical composition tier. Only the ln route is added here:
# it is the newly load-bearing composition; other composition matches remain
# recorded as numerical results in stage5_composition_matches.csv.
COMPOSITION = {}
for rn in (7, 8):
    COMPOSITION[rn] = []
    rows = list(csv.DictReader((OUT / "stage5_composition_matches.csv").open()))
    for r in rows:
        if (int(r["n"]) == rn and r["target"] == "ln"
                and r["expr"] == "mul(2, artanh(sub(1, inv(avg(x, 1)))))"
                and r["domain_status"] == "strict_on_grid"):
            COMPOSITION[rn].append(("ln", split(r["used_ops"]), "strict",
                f"composition_n{rn}", r["expr"], "OperatorMapStage5.composition_ln_strict"))

# Separate Extension E1. Admit the strict Newton step only if the enumerator
# actually recorded it; otherwise exclude it rather than adding it by hand.
NEWTON_E1 = ("ln", {"div", "exp", "sub"}, "strict", "extension_e1",
     "sub(a, sub(1, div(x, exp(a))))",
     "OperatorMapStage5.extension_e1_enumerated_newton_ln_strict")

def load_e1():
    rows = list(csv.DictReader((OUT / "stage5_extension_e1_matches.csv").open()))
    return [NEWTON_E1] if any(r["target"] == NEWTON_E1[0] and r["expr"] == NEWTON_E1[4]
                             and r["size"] == "4" for r in rows) else []

def extra_to_graph(tups, strict_only):
    out = []
    for t, ops, eq, src, expr, thm in tups:
        if strict_only and eq != "strict":
            continue
        out.append({
            "source": src, "target": t, "expr": expr, "deps": sorted(ops),
            "equivalence": eq, "evidence_level": "proved_lean",
            "lean_theorem": thm, "domain_theorem": "",
        })
    return out

def main():
    s2_rows = list(csv.DictReader((S2 / "stage2_rebuild_edges.csv").open()))
    s3_rows = list(csv.DictReader((S2 / "stage3/longer_routes.csv").open()))

    base_strict = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=True)
    base_all    = S4A.make_graph(s2_rows, s3_rows, [], include4=False, allowed2={"proved_lean"}, proved_only=True, strict_only=False)

    c3 = inherited(3) + STAGE5_PROVED_N3
    c5 = inherited(5) + STAGE5_PROVED_N3
    r7 = c5 + STAGE5_PROVED_N7_CSEP
    r8 = r7 + STAGE5_PROVED_N8_CSEP
    STAGE5_EXTENSION_E1 = load_e1()
    levels = [
        ("n=1_complete", inherited(1)),
        ("n=2_complete", inherited(2)),
        ("n=3_complete", c3),
        ("n=4_5_complete", c5),
        ("n=7_csep_restricted", r7),
        ("n=8_csep_restricted", r8),
        ("composition_n7_separate", r7 + COMPOSITION[7]),
        ("composition_n8_separate", r8 + COMPOSITION[8]),
        ("hand_bridge_n7_separate", r7 + [HAND_BRIDGE]),
        ("hand_bridge_n8_separate", r8 + [HAND_BRIDGE]),
        ("extension_e1_separate", c5 + STAGE5_EXTENSION_E1),
    ]
    index = build_index()

    seeds_to_track = [
        ("avg;div;mul;sub", ["avg", "div", "mul", "sub"]),
        ("add;div;mul",     ["add", "div", "mul"]),
        ("add;div",         ["add", "div"]),
        ("avg;inv",         ["avg", "inv"]),
    ]

    report = {}
    deriv_rows = []
    for label, extra in levels:
        for t, ops, eq, src, expr, thm in extra:
            check_route({"target": t, "ops": ";".join(sorted(ops)), "src": src, "expr": expr}, index, label)
        g_strict = base_strict + extra_to_graph(extra, strict_only=True)
        g_all    = base_all    + extra_to_graph(extra, strict_only=False)

        e_strict = [(e["target"], frozenset(e["deps"])) for e in g_strict]
        e_all    = [(e["target"], frozenset(e["deps"])) for e in g_all]

        gs_strict = S4A.exact_min_generating_sets(ALL_28, e_strict, max_solutions=10)
        gs_all    = S4A.exact_min_generating_sets(ALL_28, e_all, max_solutions=10)

        seed_res = {}
        for sname, sops in seeds_to_track:
            st_s, kn_s = S4A.derive_steps(sops, g_strict)
            st_a, kn_a = S4A.derive_steps(sops, g_all)
            seed_res[sname] = {
                "proved_strict_count": len(kn_s),
                "proved_strict_ops": sorted(kn_s),
                "proved_all_equiv_count": len(kn_a),
                "proved_all_equiv_ops": sorted(kn_a),
            }
            for step in st_s:
                deriv_rows.append({
                    "level": label, "regime": "proved_strict", "seed": sname,
                    "step": step["step"], "target": step["target"],
                    "deps": ";".join(step["deps"]), "source": step["source"],
                    "equivalence": step["equivalence"], "expr": step["expr"],
                     "lean_theorem": step["lean_theorem"],
                    "provenance": provenance_of(step["source"], step["target"], step["expr"], step["deps"]),
                })
            for step in st_a:
                deriv_rows.append({
                    "level": label, "regime": "proved_all_equiv", "seed": sname,
                    "step": step["step"], "target": step["target"],
                    "deps": ";".join(step["deps"]), "source": step["source"],
                    "equivalence": step["equivalence"], "expr": step["expr"],
                    "lean_theorem": step["lean_theorem"],
                    "provenance": provenance_of(step["source"], step["target"], step["expr"], step["deps"]),
                })

        report[label] = {
            "proved_strict": gs_strict,
            "proved_all_equiv": gs_all,
            "rational_seeds": seed_res,
        }
        print(f"=== {label} ===")
        print(f"  proved_strict   : min_size={gs_strict['min_size']} sample={gs_strict['sample_sets'][:2]}")
        print(f"  proved_all_equiv: min_size={gs_all['min_size']} sample={gs_all['sample_sets'][:2]}")
        for sname, sr in seed_res.items():
            print(f"    seed {{{sname:15s}}}: strict={sr['proved_strict_count']:2d}/28, all_equiv={sr['proved_all_equiv_count']:2d}/28")

    (OUT / "stage5_generating_sets.json").write_text(json.dumps(report, indent=2))
    with (OUT / "stage5_derivations.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["level","regime","seed","step","target","deps","source","equivalence","expr","lean_theorem","provenance"])
        w.writeheader(); w.writerows(deriv_rows)

    manifest = []
    seen = set()
    for _, extra in levels:
        for t, ops, eq, src, expr, thm in extra:
            key = (t, tuple(sorted(ops)), src, expr)
            if key in seen:
                continue
            seen.add(key)
            row = {
                "target": t, "ops": ";".join(sorted(ops)), "eq": eq, "src": src,
                "expr": expr, "lean_theorem": thm,
                "provenance": "hand_supplied" if src == "hand_supplied" else "enumerated",
            }
            hit = check_route(row, index)
            row["enumerator_output"] = hit["file"]
            manifest.append(row)
    (OUT / "stage5_proved_routes_manifest.json").write_text(json.dumps(manifest, indent=2))
    print(f"Wrote stage5_generating_sets.json, stage5_derivations.csv ({len(deriv_rows)} steps), stage5_proved_routes_manifest.json ({len(manifest)} routes)")

if __name__ == "__main__":
    main()
