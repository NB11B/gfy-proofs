#!/usr/bin/env python3
"""
Automated verifier for Stage 5 (operator-map-stage5/):
  1. Recompiles OperatorMapStage5.lean (exit 0, zero warnings/errors).
  2. Checks zero sorry / admit / native_decide / custom axioms.
  3. Runs #print axioms on every Stage 5 theorem (all-n impossibility + all load-bearing routes
     + Extension E1) and verifies only standard Lean axioms {propext, Classical.choice, Quot.sound}.
  4. Ties every Stage 5 proved_lean route in stage5_proved_routes_manifest.json and
     stage5_derivations.csv to an actually compiled, axiom-clean theorem in OperatorMapStage5.lean.
  5. Verifies data files and recomputes Stage 5 rational-seed closures for consistency.
"""
import csv, json, os, re, subprocess, sys
sys.dont_write_bytecode = True
from pathlib import Path

D = Path(__file__).resolve().parent
S2 = D.parent / "operator-map"
GLN_REPO = Path(os.environ.get("GLN_REPO", "/workspace/gln-verify/repo"))
sys.path.insert(0, str(D))
import provenance_stage5 as P
import stage4_analysis_lib as S4A
LEAN_FILE = D / "OperatorMapStage5.lean"
COMPILE_SH = D / "compile.sh"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

ALL_N_THEOREMS = [
    "OperatorMapStage5.ratExpr_poly_repr",
    "OperatorMapStage5.familyA_converges_fixed_point",
    "OperatorMapStage5.familyA_limit_algebraic",
    "OperatorMapStage5.complex_exp_transcendental_on_Ioo",
    "OperatorMapStage5.real_exp_transcendental",
    "OperatorMapStage5.familyA_cannot_reach_exp",
    "OperatorMapStage5.familyA_cannot_reach_ln",
    "OperatorMapStage5.familyA_cannot_reach_sin",
    "OperatorMapStage5.familyA_cannot_reach_cos",
]

ROUTE_THEOREMS = [
    "OperatorMapStage5.exp_series_a0_one_strict",
    "OperatorMapStage5.exp_series_a0_one_mul_free",
    "OperatorMapStage5.cos_series_n7_strict",
    "OperatorMapStage5.cosh_series_n7_strict",
    "OperatorMapStage5.sinh_series_n7_strict",
    "OperatorMapStage5.sin_series_n8_strict",
    "OperatorMapStage5.artanh_series_n7_tendsto",
    "OperatorMapStage5.artanh_series_n7_diverges",
    "OperatorMapStage5.artanh_series_n7_strict",
    "OperatorMapStage5.ln_via_artanh_strict",
    "OperatorMapStage5.ln_via_artanh_value",
    "OperatorMapStage5.extension_e1_newton_ln_strict",
    "OperatorMapStage5.extension_e1_enumerated_newton_ln_strict",
    "OperatorMapStage5.composition_ln_strict",
]


def route_key(row):
    src = row.get("src", row.get("source", ""))
    ops = row.get("ops", row.get("deps", ""))
    return (src, row["target"], row["expr"], tuple(sorted(P.split(ops))),
            row.get("eq", row.get("equivalence", "")), row["lean_theorem"])

def expected_routes():
    """Independent mapping from each admitted route to its proof."""
    expected = {}
    for r in P.read_csv(P.S4 / "stage4_alternative_routes.csv"):
        if r["evidence_level"] != "proved_lean" or r["target"] not in S4A.OP_SET:
            continue
        ex = r["expr"]
        if r["family"] == "C_accum_rec":
            ex = re.sub(r"\bn\b", "k", ex)
            init = r.get("initialization", "")
            if init.startswith("A0=") and init[3:] in P.ZERO:
                ex = ex.replace("A0=0,", init + ",", 1)
        thm = r["lean_theorem"]
        if r["target"] == "sqrt" and ex == "div(add(a, div(x, a)), 2)":
            thm = "OperatorMapStage4.heron_add_div_sqrt_strict"
        row = dict(src=f"stage4_n{P.recursion_size(ex)}", target=r["target"], expr=ex,
                   ops=r["used_ops"], eq=r["equivalence"], lean_theorem=thm)
        expected[route_key(row)[:4]] = (row["eq"], thm)
    import analyze_stage5_generating_sets as A
    routes = (A.STAGE5_PROVED_N3 + A.STAGE5_PROVED_N7_CSEP + A.STAGE5_PROVED_N8_CSEP
              + A.COMPOSITION[7] + A.COMPOSITION[8] + A.load_e1() + [A.HAND_BRIDGE])
    for t, ops, eq, src, ex, thm in routes:
        expected[(src, t, ex, tuple(sorted(ops)))] = (eq, thm)
    return expected

def verify_provenance(manifest, derivs, idx):
    expected = expected_routes()
    keys = set()
    for row in manifest:
        assert "provenance" in row, f"manifest route lacks provenance: {row}"
        P.check_route(row, idx)
        k = route_key(row)
        assert k[:4] in expected, f"unexpected manifest route: {row}"
        assert k[4:] == expected[k[:4]], f"manifest proof or equivalence mismatch: {row}"
        if row["provenance"] == "enumerated":
            assert row.get("enumerator_output"), f"missing enumerator output: {row}"
        assert k not in keys, f"duplicate manifest route: {row}"
        keys.add(k)
    assert {k[:4] for k in keys} == set(expected), "manifest does not contain exactly the admitted routes"

    base = P.baseline_index()
    for row in derivs:
        assert "provenance" in row, f"derivation lacks provenance: {row}"
        P.check_route(row, idx, row["level"])
        k = route_key(row)
        if row["source"] in ("stage2", "stage3", "catalog_sigma"):
            entries = base[(row["source"], row["target"], row["expr"], tuple(sorted(P.split(row["deps"]))))]
            assert any(e["edge"]["lean_theorem"] == row["lean_theorem"]
                       and e["edge"]["equivalence"] == row["equivalence"] for e in entries), row
        else:
            assert k in keys, f"derivation step absent from manifest: {row}"
        if row["regime"] == "proved_strict":
            assert row["equivalence"] == "strict", row

def negative_provenance_tests(idx):
    cases = [
        ("ln", P.HAND_EXPR, "add;artanh;div;mul;sub", "stage5_n7_csep", "n=7_csep_restricted"),
        ("ln", "sub(add(a, div(x, exp(a))), 1)", "add;div;exp;sub", "extension_e1", "extension_e1_separate"),
        ("ln", P.HAND_EXPR, "add;artanh;div;mul;sub", "hand_supplied", "n=7_csep_restricted"),
        ("ln", "mul(2, artanh(sub(1, inv(avg(x, 1)))))", "artanh;avg;inv;mul;sub",
         "composition_n7", "n=7_csep_restricted"),
    ]
    count = 0
    for t, ex, ops, src, level in cases:
        if src == "extension_e1" and (t, P.normalize(ex)) in idx:
            continue
        row = dict(target=t, expr=ex, ops=ops, src=src,
                   provenance="enumerated")
        if src == "hand_supplied":
            row["provenance"] = "hand_supplied"
        try:
            P.check_route(row, idx, level)
        except AssertionError:
            count += 1
        else:
            raise AssertionError(f"verifier failed to reject invalid provenance: {row}")
    print(f"PASS: provenance checker rejected {count} invalid route fixtures")

def main():
    # 1. Source hygiene check
    src = LEAN_FILE.read_text()
    # Strip block and line comments for keyword check
    nocom = re.sub(r"/-.*?-/", "", src, flags=re.S)
    nocom = re.sub(r"--.*", "", nocom)
    for bad in ("sorry", "admit", "native_decide", "axiom "):
        if re.search(rf"\b{bad.strip()}\b", nocom):
            sys.exit(f"FAIL: forbidden token '{bad.strip()}' found in {LEAN_FILE}")
    print("PASS: source hygiene (zero sorry, admit, native_decide, custom axiom)")

    # 2. Recompile OperatorMapStage5.lean
    r = subprocess.run(["bash", str(COMPILE_SH), str(LEAN_FILE)], capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout, r.stderr)
        sys.exit("FAIL: OperatorMapStage5.lean failed to compile")
    print("PASS: OperatorMapStage5.lean compiled cleanly (exit 0)")

    # 3. Check #print axioms for every theorem, including inherited manifest proofs
    manifest = json.loads((D / "stage5_proved_routes_manifest.json").read_text())
    derivs = list(csv.DictReader((D / "stage5_derivations.csv").open()))
    all_thms = list(ALL_N_THEOREMS + ROUTE_THEOREMS)
    for row in manifest + derivs:
        for t in row["lean_theorem"].split(";"):
            if t and t not in all_thms:
                all_thms.append(t)

    modules = sorted({t.split(".")[0] for t in all_thms})
    base_lp = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(GLN_REPO),
        env=dict(os.environ, PATH=str(Path.home() / ".elan/bin") + ":" + os.environ.get("PATH", "")),
        text=True,
    ).strip()
    extra_lp = [p for p in os.environ.get("STAGE5_EXTRA_LEAN_PATH", "").split(":") if p]
    lean_path = ":".join(extra_lp + [
        str(D / "oleans"), str(P.S4 / "oleans"), str(S2 / "oleans"), base_lp,
    ])
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")
    env["LEAN_PATH"] = lean_path
    chk = D / "_verify_axioms.lean"
    verified = set()
    try:
        # Earlier modules are independent and may declare overlapping names;
        # check each group separately.
        groups = {}
        for t in all_thms:
            groups.setdefault(t.split(".")[0], []).append(t)
        for mod, ts in groups.items():
            chk.write_text(f"import {mod}\n" + "\n".join(f"#print axioms {t}" for t in ts) + "\n")
            r = subprocess.run(["lean", str(chk)], cwd=str(GLN_REPO),
                               env=env, capture_output=True, text=True)
            if r.returncode != 0:
                print(r.stdout, r.stderr)
                sys.exit(f"FAIL: axiom check failed for {mod}")
            for block in re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
                                    r.stdout, flags=re.S):
                thm, axs_str, none = block
                axs = {a.strip() for a in axs_str.split(",") if a.strip()}
                extra = axs - ALLOWED_AXIOMS
                if extra:
                    sys.exit(f"FAIL: theorem {thm} uses disallowed axioms {extra}")
                verified.add(thm)
    finally:
        chk.unlink(missing_ok=True)
    missing = set(all_thms) - verified
    if missing:
        sys.exit(f"FAIL: theorems not verified by #print axioms: {missing}")
    print(f"PASS: #print axioms verified {len(verified)} theorems across {len(modules)} modules (standard axioms only)")

    # 4. Every enumerated route must be present in the enumerator output for its tier and level.
    idx = P.build_index()
    verify_provenance(manifest, derivs, idx)
    negative_provenance_tests(idx)
    n_enum = sum(row["provenance"] == "enumerated" for row in manifest)
    d_enum = sum(row["provenance"] == "enumerated" for row in derivs)
    print(f"PASS: provenance and proof links checked for {len(manifest)} manifest routes "
          f"({n_enum} enumerated) and {len(derivs)} derivation steps ({d_enum} enumerated)")

    doc = (D / "STAGE5_SIZE_N.md").read_text()
    assert chr(92) + chr(96) not in doc, "escaped backticks in STAGE5_SIZE_N.md"
    print("PASS: documentation formatting")

    # 5. Check stats and data files exist and are non-empty
    c_stats = json.loads((D / "stage5_complete_stats.json").read_text())
    n5_stats = json.loads((D / "stage5_c_n5_complete_stats.json").read_text())
    sep_stats = json.loads((D / "stage5_c_sep_stats.json").read_text())
    gs = json.loads((D / "stage5_generating_sets.json").read_text())
    assert len(c_stats["A_1var"]) == 5
    assert len(c_stats["B_coupled_2var"]) == 5
    assert len(c_stats["C_accum_rec"]) == 4
    assert n5_stats["n"] == 5 and n5_stats["term_recurrences"] > 15_000_000
    assert len(sep_stats["C_sep"]) == 4
    # Recompute both closures and generating-set sizes from the checked manifest.
    s2 = P.read_csv(S2 / "stage2_rebuild_edges.csv")
    s3 = P.read_csv(S2 / "stage3/longer_routes.csv")
    assert set(gs) == {
        "n=1_complete", "n=2_complete", "n=3_complete", "n=4_5_complete",
        "n=7_csep_restricted", "n=8_csep_restricted",
        "composition_n7_separate", "composition_n8_separate",
        "hand_bridge_n7_separate", "hand_bridge_n8_separate", "extension_e1_separate",
    }
    for level, result in gs.items():
        lim, allowed = P.level_limits(level)
        active = []
        for row in manifest:
            kinds, declared = P.source_rule(row["src"])
            if row["src"] == "hand_supplied":
                if "hand" in allowed:
                    active.append(row)
                continue
            if not (kinds & allowed):
                continue
            if row["src"] != "extension_e1" and declared > lim:
                continue
            P.check_route(row, idx, level)
            active.append(row)
        for regime in ("proved_strict", "proved_all_equiv"):
            strict = regime == "proved_strict"
            graph = S4A.make_graph(s2, s3, [], include4=False, allowed2={"proved_lean"},
                                   proved_only=True, strict_only=strict)
            for row in active:
                if not strict or row["eq"] == "strict":
                    graph.append({"target": row["target"], "deps": sorted(P.split(row["ops"]))})
            edges = [(e["target"], frozenset(e["deps"])) for e in graph]
            computed = S4A.exact_min_generating_sets(S4A.ALL_OPS, edges, max_solutions=1)
            assert computed["min_size"] == result[regime]["min_size"], (level, regime)
            for seed in result[regime]["sample_sets"]:
                assert len(seed) == result[regime]["min_size"]
                assert set(S4A.ALL_OPS) <= S4A.closure(seed, edges)
            for seed, data in result["rational_seeds"].items():
                seed_ops = P.split(seed)
                known = set(seed_ops)
                steps = [r for r in derivs if r["level"] == level and r["regime"] == regime and r["seed"] == seed]
                for row in steps:
                    assert P.split(row["deps"]) <= known, row
                    known.add(row["target"])
                assert known == S4A.closure(seed_ops, edges), (level, regime, seed)
                assert sorted(known) == data[regime + "_ops"]
                assert len(known) == data[regime + "_count"]

    for n, reach in ((7, 18), (8, 20)):
        primary = gs[f"n={n}_csep_restricted"]["rational_seeds"]["avg;div;mul;sub"]
        assert "ln" not in primary["proved_all_equiv_ops"]
        assert primary["proved_strict_count"] == reach
    e1 = json.loads((D / "stage5_extension_e1_stats.json").read_text())
    assert e1["max_n"] == 4 and [x["n"] for x in e1["levels"]] == [1, 2, 3, 4]
    print("PASS: all Stage 5 stats, generating sets, and rational-seed reachability checks passed")

if __name__ == "__main__":
    main()
