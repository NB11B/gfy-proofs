"""Data consistency checks for Stage 4 alternatives, screening, and derivations."""
import csv
import itertools
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

D = Path(__file__).resolve().parent
if str(D) not in sys.path:
    sys.path.insert(0, str(D))

import enumerate_stage4 as E
import pareto_pool as P
import exact_symbolic as S
import recover_alternatives as R
import analyze_stage4_generating_sets as A


def read(name):
    p = D / name
    if not p.exists():
        raise AssertionError(f"Missing file: {name}")
    if p.stat().st_size == 0:
        return []
    with p.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def ops(s):
    return frozenset(A.split_ops(s))


def check_data():
    summary = json.loads((D / "stage4_summary.json").read_text())
    primary = read("stage4_all_routes.csv")
    annotated = read("stage4_routes_annotated.csv")
    self_matches = read("stage4_self_matches.csv")
    recovered = read("stage4_recovered_self_routes.csv")
    alternatives = read("stage4_alternative_routes.csv")

    require(len(primary) == summary["total_matches"], "Primary match count differs from summary")
    require(len(annotated) == len(primary), "Annotated route count differs")
    for p, a in zip(primary, annotated):
        require(all(a[k] == v for k, v in p.items()), f"Annotation differs from primary route: {p['expr']}")
        expected = A.STAGE4_PROVED.get((p["target"], p["expr"]))
        if expected:
            require((a["equivalence"], a["lean_theorem"]) == expected and a["evidence_level"] == "proved_lean",
                    f"Incorrect proof annotation: {p['expr']}")
        else:
            require(a["evidence_level"] == "numerical_only" and not a["lean_theorem"],
                    f"Unproved route labeled as proved: {p['expr']}")
            require(a["equivalence"] != "strict", f"Numerical route labeled strict: {p['expr']}")

    screen = json.loads((D / "stage4_screening_audit.json").read_text())
    count_keys = {"A_1var": ("family_a", "distinct_with_a", "a"),
                  "B_coupled_2var": ("family_b", "pairs_enumerated", "b"),
                  "C_accum_rec": ("family_c", "total_instances", "c")}
    for fam, (key, count_key, letter) in count_keys.items():
        f = summary[key]
        require(sum(f["outcome_counts"].values()) == f[count_key], f"{fam}: outcome counts do not sum")
        require(screen[fam]["original_admitted"] == f["outcome_counts"].get("convergent", 0),
                f"{fam}: original screening count differs")
        got = [(r["expr"], r["target"]) for r in primary if r["family"] == fam and r["screening"] == "widened"]
        want = [(r["expr"], r["target"]) for r in screen[fam]["matches"]]
        require(got == want, f"{fam}: widened matches differ from screening audit")
        fm = read(f"family_{letter}_matches.csv")
        require(fm == [r for r in primary if r["family"] == fam], f"{fam}: family match table differs")

    by_id = {str(i): r for i, r in enumerate(primary, 1)}
    for r in recovered:
        rid = r["route_id"]
        require(rid not in by_id, f"Duplicate recovered route id {rid}")
        base = {k: v for k, v in r.items() if k != "route_id"}
        require(base in self_matches, f"Recovered route {rid} is not a recorded self-match")
        require(r["target"] in ops(r["used_ops"]), f"Recovered route {rid} was not originally a self-match")
        by_id[rid] = base

    groups = defaultdict(list)
    pools = {fam: P.Pool(leaves, g, m) for fam, (leaves, g, m) in P.GRIDS.items()}
    for a in alternatives:
        rid = a["route_id"]
        require(rid in by_id, f"Alternative refers to unknown route {rid}")
        r = by_id[rid]
        fam = r["family"]
        ctx = f"alternative route {rid}: {a['expr']}"
        require((a["family"], a["target"], a["original_expr"]) == (fam, r["target"], r["expr"]), ctx + " metadata differs")
        n1, _, base1, m1 = R.parse_route(r)
        n2, _, base2, m2 = R.parse_route(a)
        require(base1 == base2 and m1 == m2 and len(n1) == len(n2), ctx + " changes accumulation or fold")
        sizes = [R.size(n) for n in n2]
        if fam == "A_1var":
            require(1 <= sizes[0] <= 3 and R.contains_var(n2[0], "a"), ctx + " outside Family A bound")
        elif fam == "B_coupled_2var":
            require((sizes[0] == 1 and 1 <= sizes[1] <= 3) or sizes == [2, 2], ctx + " outside Family B bound")
            require(all(R.contains_var(n, "a") and R.contains_var(n, "b") for n in n2), ctx + " missing coupled variable")
        else:
            require(1 <= sizes[0] <= 2 and (R.contains_var(n2[0], "t") or R.contains_var(n2[0], "n")),
                    ctx + " outside Family C bound")
        leaves = set(P.GRIDS[fam][0])

        def check_tree(n):
            if n[0] == "leaf":
                require(n[1] in leaves, ctx + " uses an undeclared leaf")
            else:
                arity_ok = (n[0] == "u" and n[1] in E.UNARY_OPS) or (n[0] == "b" and n[1] in E.BINARY_OPS)
                require(arity_ok, ctx + " uses an undeclared operator")
                for child in n[2:]:
                    check_tree(child)

        for x, y in zip(n1, n2):
            check_tree(y)
            require(S.compare(x, y) == (True, True), ctx + " differs in function or refusal locus")
        require(a["refusal_locus"] == " | ".join(S.locus_str(S.symbolic(n)[1]) for n in n1),
                ctx + " incorrect refusal locus")
        intrinsic = set(base2)
        for n in n2:
            intrinsic |= A.expression_ops(n)
        require(ops(a["expression_ops"]) == intrinsic, ctx + " incorrect expression operators")
        deps = ops(a["used_ops"])
        require((set(deps), a["initialization"]) in A.initialization_options(fam, n2, base2, m2),
                ctx + " incorrect initialization or counter charge")
        require(ops(a["charged_ops"]) == deps - intrinsic, ctx + " incorrect additional charges")
        uses_n = fam == "C_accum_rec" and R.contains_var(n2[0], "n")
        require(a["counter_cost"] == ("add" if uses_n else "none"), ctx + " incorrect counter cost")
        require(not uses_n or "add" in deps, ctx + " counter increment is not charged")
        require(r["target"] not in deps, ctx + " contains its own target")
        require(a["symbolic_check"] == "exact_same_function_and_refusal_locus", ctx + " lacks symbolic label")
        proof = A.STAGE4_PROVED.get((r["target"], r["expr"]))
        if proof:
            require(a["evidence_level"] == "proved_lean" and (a["equivalence"], a["lean_theorem"]) == proof,
                    ctx + " does not carry the original proof")
        else:
            require(a["evidence_level"] == "numerical_only" and not a["lean_theorem"] and a["equivalence"] != "strict",
                    ctx + " unsupported proof or strict label")
        groups[rid].append(a)

    require(set(groups) == set(by_id), "Some matched routes have no alternative rows")

    # Recompute the antichains from the Pareto pools, including previously skipped self-matches.
    def expected_sets(r):
        fam = r["family"]
        nodes, _, base, meta = R.parse_route(r)
        choices = []
        for comp in nodes:
            fp = tuple(E.eval_ast_rat(comp, pt) for pt in P.GRIDS[fam][1])
            choices.append([(comp, R.size(comp))] + [(n, s) for n, s, _, _ in pools[fam].lookup(fp)])
        valid = []
        for ch, comp in zip(choices, nodes):
            kept = []
            for n, s in ch:
                if s == 0:
                    continue
                if fam == "A_1var" and not R.contains_var(n, "a"):
                    continue
                if fam == "B_coupled_2var" and not (R.contains_var(n, "a") and R.contains_var(n, "b")):
                    continue
                if fam == "C_accum_rec" and not (R.contains_var(n, "t") or R.contains_var(n, "n")):
                    continue
                if S.compare(comp, n) == (True, True):
                    kept.append((n, s))
            valid.append(kept)
        result = set()
        for combo in itertools.product(*valid):
            if fam == "B_coupled_2var":
                ss = [s for _, s in combo]
                if not ((ss[0] == 1 and 1 <= ss[1] <= 3) or ss == [2, 2]):
                    continue
            for deps, _ in A.initialization_options(fam, [n for n, _ in combo], base, meta):
                if r["target"] not in deps:
                    result.add(frozenset(deps))
        return {s for s in result if not any(o < s for o in result)}

    for rid, group in groups.items():
        sets = [ops(a["used_ops"]) for a in group]
        require(len(sets) == len(set(sets)), f"Route {rid}: duplicate operator sets")
        require(all(not x < y for x in sets for y in sets), f"Route {rid}: operator sets are not an antichain")
        require(set(sets) == expected_sets(by_id[rid]), f"Route {rid}: antichain differs from recovered pool")
    recovered_keys = {(tuple((k, v) for k, v in r.items() if k != "route_id")) for r in recovered}
    for r in self_matches:
        if expected_sets(r):
            require(tuple(r.items()) in recovered_keys, f"Self-match has an unrecorded alternative: {r['expr']}")

    # The exponential spelling with the same operator set as the retained representative.
    exp1 = P.parse("mul(t, div(x, n))")
    exp2 = P.parse("div(mul(t, x), n)")
    require(A.expression_ops(exp1) == A.expression_ops(exp2) and S.compare(exp1, exp2) == (True, True),
            "Exponential spellings should be identical")
    require(S.compare(exp1, P.parse("div(t, div(n, x))"))[1] is False,
            "Refusal-locus check failed to distinguish exponential spellings")

    report = json.loads((D / "stage4_generating_sets.json").read_text())
    require(report.get("strict_recursive_convention") == A.CONVENTION, "Strict convention missing from analysis")
    doc = (D / "STAGE4_RECURSION.md").read_text(encoding="utf-8")
    require(A.CONVENTION in doc, "Strict convention missing from documentation")

    s2 = list(csv.DictReader((A.READONLY_BASE / "stage2_rebuild_edges.csv").open(encoding="utf-8")))
    s3 = list(csv.DictReader((A.READONLY_S3 / "longer_routes.csv").open(encoding="utf-8")))
    lean = {"proved_lean"}
    configs = {
        "S4_recursion_proved_strict": True,
        "D4_recursion_proved_all_equiv": False,
    }
    graphs = {name: A.make_graph(s2, s3, alternatives, allowed2=lean, include4=True,
                                 proved_only=True, strict_only=strict)
              for name, strict in configs.items()}

    derivs = defaultdict(list)
    for r in read("stage4_derivations.csv"):
        derivs[r["regime"]].append(r)

    expected_regimes = set(configs)
    for name in configs:
        for seed_name in report["rational_seed_reach"][name]:
            key = f"{name}__from_rational_basis" if seed_name == "stage1_strict_basis_avg_div_mul_sub" else f"{name}__from_{seed_name}"
            reach = report["rational_seed_reach"][name][seed_name]
            if reach["reached_count"] > len(reach["seed"]):
                expected_regimes.add(key)
    require(set(derivs) == expected_regimes, f"Derivation regimes differ: {set(derivs) ^ expected_regimes}")

    step_count = 0
    for regime in sorted(expected_regimes):
        base_regime = regime.split("__")[0]
        strict = configs[base_regime]
        rows = derivs[regime]
        if "__" not in regime:
            expected_seed = report["generating_sets"][base_regime]["sample_sets"][0]
            expected_reached = set(A.ALL_OPS)
        else:
            seed_name = regime.split("__from_", 1)[1]
            if seed_name == "rational_basis":
                seed_name = "stage1_strict_basis_avg_div_mul_sub"
            info = report["rational_seed_reach"][base_regime][seed_name]
            expected_seed = info["seed"]
            expected_reached = set(info["reached_ops"])
        known = set(expected_seed)
        for i, r in enumerate(rows, 1):
            ctx = f"derivation {regime} step {i} ({r['target']})"
            require(r["step"] == str(i), ctx + " out of order")
            require(ops(r["seed"]) == set(expected_seed), ctx + " seed differs")
            require(ops(r["deps"]) <= known, ctx + " uses an unavailable operator")
            require(r["target"] not in known, ctx + " repeats an operator")
            require(r["evidence_level"] == "proved_lean" and bool(r["lean_theorem"]), ctx + " is not proved")
            require(not strict or r["equivalence"] == "strict", ctx + " is not strict")
            found = False
            for e in graphs[base_regime]:
                if (e["target"], e["expr"], set(e["deps"]), e["equivalence"], e["evidence_level"],
                    e["lean_theorem"], e["source"]) == (
                    r["target"], r["expr"], set(ops(r["deps"])), r["equivalence"], r["evidence_level"],
                    r["lean_theorem"], r["source"]):
                    if r.get("initialization", "") == e.get("initialization", "") and r.get("counter_cost", "") == e.get("counter_cost", ""):
                        found = True
                        break
            require(found, ctx + " does not correspond to an edge in this regime")
            known.add(r["target"])
            step_count += 1
        require(known == expected_reached, f"{regime}: derivation ends at {sorted(known)}, expected {sorted(expected_reached)}")
        closure = A.closure(set(expected_seed), [(e["target"], frozenset(e["deps"])) for e in graphs[base_regime]])
        require(known == closure, f"{regime}: derivation does not equal graph closure")

    # Verify recorded closures for every regime, including those without derivation tables.
    all2 = lean | {"exact_symbolic_stage1", "numerical_grid"}
    specs = {
        "S3_baseline_proved_strict": (lean, False, True, True),
        "S4_recursion_proved_strict": (lean, True, True, True),
        "S4_recursion_all_strict": (all2, True, False, True),
        "D1_baseline_proved_all_equiv": (lean, False, True, False),
        "D4_recursion_proved_all_equiv": (lean, True, True, False),
        "D4_recursion_all_all_equiv": (all2, True, False, False),
    }
    for name, (allowed, inc, proved, strict) in specs.items():
        graph = A.make_graph(s2, s3, alternatives, allowed2=allowed, include4=inc, proved_only=proved, strict_only=strict)
        edges = [(e["target"], frozenset(e["deps"])) for e in graph]
        gen = report["generating_sets"][name]
        for seed in gen["sample_sets"]:
            require(len(seed) == gen["min_size"] and A.closure(set(seed), edges) == A.OP_SET,
                    f"{name}: reported generating set is invalid")
        for seed_name, info in report["rational_seed_reach"][name].items():
            reached = A.closure(set(info["seed"]), edges)
            require(reached == set(info["reached_ops"]) and len(reached) == info["reached_count"],
                    f"{name}/{seed_name}: reachability differs")

    print(f"PASS: data checks: {len(primary)} primary matches, {len(recovered)} recovered self-matches, "
          f"{len(alternatives)} alternative operator-set rows, {step_count} derivation steps.")
    return alternatives


if __name__ == "__main__":
    try:
        check_data()
    except AssertionError as e:
        print("FAIL:", e)
        sys.exit(1)
