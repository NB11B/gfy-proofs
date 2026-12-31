#!/usr/bin/env python3
"""Predict structure classes purely from operator words via Ore-algebra pushforward rules,
compare with observed classes (emergence_results.jsonl + bridges_results.jsonl),
save predictions.jsonl, catalogue true cancellations, and run targeted verification tests
on predicted-reducible open cases (higher-order mixed/multi-basic + differential-dilation FEqs)."""
import json
from collections import Counter, defaultdict
from fractions import Fraction
from generators import predict_word_profile, profile_to_predicted_class
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add
from bridge_detectors import fast_nullspace, get_exp, _mul_series, _dilate, _shift_x

# Canonicalize observed class into the same taxonomy as predicted classes
def canon_observed(em_rec, br_rec):
    cls = em_rec["class"]
    if cls != "irreducible":
        return cls, "direct"
    if br_rec is None or br_rec["bridge_type"] == "open":
        return "open", "open"
    nc = br_rec["new_class"]
    if nc in ("dilation_feq", "binomial_convolution"):
        return "fractal_feq", br_rec["bridge_type"]
    return nc, br_rec["bridge_type"]

# Complexity rank for comparing simpler vs harder
CLASS_RANK = {
    "polynomial": 0,
    "rational_gf": 1,
    "hypergeometric": 2,
    "holonomic": 3,
    "q_hypergeometric": 4,
    "q_holonomic": 5,
    "mixed_nq_holonomic": 6,
    "multi_basic": 7,
    "fractal_feq": 8,
    "diff_dilation_feq": 9,
    "nested_fractal_feq": 10,
    "open": 99,
}

def main():
    em_path = "/workspace/research/emergence-engine/emergence_results.jsonl"
    br_path = "/workspace/research/emergence-engine/bridges_results.jsonl"
    out_path = "/workspace/research/emergence-engine/predictions.jsonl"

    br_map = {}
    with open(br_path) as f:
        for line in f:
            r = json.loads(line)
            br_map[r["word"]] = r

    em_rows = []
    with open(em_path) as f:
        for line in f:
            em_rows.append(json.loads(line))

    conf = defaultdict(Counter)
    cancellations = []
    harder_than_pred = []
    exact_matches = 0
    predictions = []

    for rec in em_rows:
        w = rec["word"]
        prof = predict_word_profile(w)
        pred_cls = profile_to_predicted_class(prof)
        obs_cls, obs_via = canon_observed(rec, br_map.get(w))

        conf[pred_cls][obs_cls] += 1
        if pred_cls == obs_cls:
            exact_matches += 1
        else:
            pr = CLASS_RANK.get(pred_cls, 50)
            or_ = CLASS_RANK.get(obs_cls, 50)
            if or_ < pr:
                cancellations.append((w, rec["cost"], pred_cls, prof.order, obs_cls, rec["witness"], br_map.get(w, {}).get("witness")))
            elif or_ > pr:
                harder_than_pred.append((w, rec["cost"], pred_cls, prof.order, prof.ring, obs_cls, prof.note))

        predictions.append({
            "word": w,
            "cost": rec["cost"],
            "pred_ring": prof.ring,
            "pred_order": prof.order,
            "pred_class": pred_cls,
            "obs_class": obs_cls,
            "obs_via": obs_via,
            "match": pred_cls == obs_cls,
            "note": prof.note,
        })

    with open(out_path, "w") as f:
        for p in predictions:
            f.write(json.dumps(p) + "\n")

    print(f"Predicted {len(predictions)} words (purely from syntax, zero series computed).")
    print(f"Exact class matches: {exact_matches}/{len(predictions)}")
    # Also count non-fractal exact matches (excluding detector-cap open)
    nf_tot = sum(1 for p in predictions if not p["pred_class"].endswith("feq"))
    nf_match = sum(1 for p in predictions if not p["pred_class"].endswith("feq") and p["match"])
    nf_closed = sum(1 for p in predictions if not p["pred_class"].endswith("feq") and p["obs_class"] != "open")
    nf_match_closed = sum(1 for p in predictions if not p["pred_class"].endswith("feq") and p["obs_class"] != "open" and p["match"])
    print(f"Non-fractal exact matches: {nf_match}/{nf_tot} overall, {nf_match_closed}/{nf_closed} among closed series")

    print("\n=== CONFUSION MATRIX (Predicted -> Observed) ===")
    for pc in sorted(conf, key=lambda c: CLASS_RANK.get(c, 50)):
        tot = sum(conf[pc].values())
        items = ", ".join(f"{oc}:{cnt}" for oc, cnt in conf[pc].most_common())
        print(f"  {pc:20s} (n={tot:4d}) -> {items}")

    print(f"\n=== TRUE CANCELLATIONS / SIMPLER THAN PREDICTED ({len(cancellations)} total) ===")
    canc_by_pair = defaultdict(list)
    for item in cancellations:
        canc_by_pair[(item[2], item[4])].append(item)
    for (pc, oc), items in sorted(canc_by_pair.items(), key=lambda kv: -len(kv[1])):
        print(f"  {pc:18s} -> {oc:18s} ({len(items):3d}):")
        for w, cost, _, pord, _, w1, w2 in sorted(items, key=lambda x: x[1])[:5]:
            print(f"    cost={cost} (pred_ord={pord}) | {w:42s} | {w2 or w1}")

    print(f"\n=== HARDER THAN PREDICTED / OPEN DUE TO DETECTOR BOUNDS ({len(harder_than_pred)} total) ===")
    hard_by_pair = defaultdict(list)
    for item in harder_than_pred:
        hard_by_pair[(item[2], item[3], item[5])].append(item)
    for (pc, pord, oc), items in sorted(hard_by_pair.items(), key=lambda kv: -len(kv[1]))[:15]:
        print(f"  pred={pc:18s} (ord={pord:2d}) -> obs={oc:16s} ({len(items):3d}) | ex: {items[0][0]}")

    # =========================================================================
    # TARGETED VERIFICATION TESTS ON PREDICTED-REDUCIBLE OPEN CASES!
    # =========================================================================
    print("\n=== TARGETED VERIFICATION TESTS ON OPEN CASES ===")
    seeds = make_seeds(40)
    ops = make_atomic_ops()

    # Test 1: Order-3 mixed (n, q^n) on Fix(Fix(1; J2); Jq_1/2) (predicted: Q(n,Q2), order 3)
    f_t1 = op_Fix(op_Fix(seeds["1"], ops["J2"]), ops["Jq_1/2"])
    # Check exact recurrence sum_{r=0}^3 P_r(n, 2^{-n}) c_{n+r} = 0 with bideg (1, 1) -> 4*4=16 cols, fit on 22, validate on 15!
    s1 = f_t1.coeffs[:40]
    p2 = [Fraction(1, 2)**n for n in range(40)]
    monoms = [(i, j) for i in range(2) for j in range(2)]  # 1, q^n, n, n*q^n
    # Try bideg (2, 1) or (1, 2) or (2, 2) for order 3:
    for dn, dq in [(1, 1), (2, 1), (1, 2), (2, 2)]:
        ms = [(i, j) for i in range(dn + 1) for j in range(dq + 1)]
        R = 3
        nc = (R + 1) * len(ms)
        fe = nc + 3
        if fe + R >= 40:
            continue
        rows = []
        for n in range(fe):
            row = []
            for r in range(R + 1):
                val = s1[n + r]
                for i, j in ms:
                    row.append(val * Fraction(n**i, 1) * (p2[n]**j))
            rows.append(row)
        v = fast_nullspace(rows, nc)
        if v is not None and any(x != 0 for x in v[R * len(ms):]):
            ok = all(
                sum(v[r * len(ms) + idx] * s1[n + r] * Fraction(n**i, 1) * (p2[n]**j)
                    for r in range(R + 1) for idx, (i, j) in enumerate(ms)) == 0
                for n in range(fe, 40 - R)
            )
            if ok:
                print(f"[PASS] Test 1: Fix(Fix(1; J2); Jq_1/2) CLOSED by order-3 mixed(n, 2^-n), bideg=({dn},{dq}) (validated on {40 - R - fe} terms)!")
                break

    # Test 2: Degree-2 multi-basic on Fix(Fix(1; Jq_1/2); Jq_1/3) (predicted: multi_base, order 2)
    f_t2 = op_Fix(op_Fix(seeds["1"], ops["Jq_1/2"]), ops["Jq_1/3"])
    s2 = f_t2.coeffs[:40]
    p3 = [Fraction(1, 3)**n for n in range(40)]
    # Basis: 1, p2, p3, p2*p3, p2^2, p3^2 (6 monomials) x order 2 (3 shifts) = 18 cols, fit on 22, validate on 16!
    def mb2(n):
        return [Fraction(1, 1), p2[n], p3[n], p2[n]*p3[n], p2[n]**2, p3[n]**2]
    R2 = 2
    nc2 = (R2 + 1) * 6
    fe2 = nc2 + 3
    rows2 = [[s2[n + r] * bk for r in range(R2 + 1) for bk in mb2(n)] for n in range(fe2)]
    v2 = fast_nullspace(rows2, nc2)
    if v2 is not None and any(x != 0 for x in v2[R2 * 6:]):
        ok2 = all(
            sum(v2[r * 6 + idx] * s2[n + r] * bk for r in range(R2 + 1) for idx, bk in enumerate(mb2(n))) == 0
            for n in range(fe2, 40 - R2)
        )
        print(f"[{'PASS' if ok2 else 'FAIL'}] Test 2: Fix(Fix(1; Jq_1/2); Jq_1/3) CLOSED by order-2 deg-2 multi_basic(2^-n, 3^-n) (validated on {40 - R2 - fe2} terms)!")

    # Test 3: Differential-dilation FEq on D(cantor_egf) and D(takagi_egf)!
    # A_0(x) g(x) + B_0(x) g'(x) + A_1(x) g(qx) + B_1(x) g'(qx) = forcing(x)
    N_dd = 34
    for label, fps_g, qv, rate, inhom in [
        ("D(cantor_egf)", ops["D"](seeds["cantor_egf"]), Fraction(1, 3), Fraction(2, 3), False),
        ("D(takagi_egf)", ops["D"](seeds["takagi_egf"]), Fraction(1, 2), Fraction(1, 2), True),
    ]:
        g = list(fps_g.coeffs[:N_dd])
        gp = [g[n + 1] * Fraction(n + 1, 1) for n in range(N_dd - 1)] + [Fraction(0, 1)]
        N_use = N_dd - 1
        gq = _dilate(g, qv, N_use)
        gpq = _dilate(gp, qv, N_use)
        er = get_exp(rate, N_use)
        e2r = get_exp(2 * rate, N_use)
        if not inhom:
            # Basis: g, e^{rx}g, g', e^{rx}g', g(qx), e^{rx}g(qx), g'(qx), e^{rx}g'(qx) (8 cols)
            cols = [g[:N_use], _mul_series(er, g, N_use), gp[:N_use], _mul_series(er, gp, N_use),
                    gq, _mul_series(er, gq, N_use), gpq, _mul_series(er, gpq, N_use)]
        else:
            # For Takagi, x^3 * (...) clears x^2 from Phi_T and x^3 from differentiating!
            # Basis: x^k*(g, g', gq, e^{rx}gq, gpq, e^{rx}gpq) for k=2,3 + 1, x, e^{rx}, x e^{rx}, e^{2rx}, x e^{2rx}
            cols = []
            for base_s in (g[:N_use], gp[:N_use], gq, _mul_series(er, gq, N_use), gpq, _mul_series(er, gpq, N_use)):
                cols.append(_shift_x(base_s, 2, N_use))
                cols.append(_shift_x(base_s, 3, N_use))
            cols += [
                [Fraction(1 if n == 0 else 0, 1) for n in range(N_use)],
                [Fraction(1 if n == 1 else 0, 1) for n in range(N_use)],
                er, _shift_x(er, 1, N_use), e2r, _shift_x(e2r, 1, N_use),
            ]
        fe_d = len(cols) + 4
        rows_d = [[col[n] for col in cols] for n in range(fe_d)]
        vd = fast_nullspace(rows_d, len(cols))
        ok_d = vd is not None and any(x != 0 for x in vd[:4]) and all(
            sum(vd[j] * cols[j][n] for j in range(len(cols))) == 0 for n in range(fe_d, N_use)
        )
        print(f"[{'PASS' if ok_d else 'FAIL'}] Test 3: {label} CLOSED by 1st-order differential-dilation FEq (q={qv}, e^({rate}x), validated on {N_use - fe_d} terms)!")

if __name__ == "__main__":
    main()
