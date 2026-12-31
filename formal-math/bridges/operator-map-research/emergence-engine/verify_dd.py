#!/usr/bin/env python3
"""Predict DD(q, K) shapes for all 943 open fractal series, then verify a stratified sample
of open fractal series (at N=68 exact Fraction coefficients) and open non-fractal series
(at Ore-predicted higher bounds), saving dd_results.jsonl."""
import json
import os
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add, FPS
from closure_dd import predict_dd, DDProfile
from generators import predict_word_profile
from bridge_detectors import fast_nullspace, get_exp, _mul_series, _dilate, _shift_x

N_WORK = 76
N_USE = 68  # 68 exact coefficients: fits 52-column equations (like D(takagi_egf)) with 13+ held-out terms!

_SEEDS = make_seeds(N_WORK)
_OPS = make_atomic_ops()
_FIX_INNER = {
    "J": _OPS["J"],
    "J2": _OPS["J2"],
    "Mx": _OPS["Mx"],
    "Jq_1/2": _OPS["Jq_1/2"],
    "Jq_1/3": _OPS["Jq_1/3"],
    "J∘S_1/2": lambda g: _OPS["J"](_OPS["S_1/2"](g)),
    "J∘S_1/3": lambda g: _OPS["J"](_OPS["S_1/3"](g)),
    "J∘S_2/3": lambda g: _OPS["J"](_OPS["S_2/3"](g)),
    "J∘S_2": lambda g: _OPS["J"](_OPS["S_2"](g)),
    "J2∘S_1/2": lambda g: _OPS["J2"](_OPS["S_1/2"](g)),
    "J2∘S_1/3": lambda g: _OPS["J2"](_OPS["S_1/3"](g)),
    "Jq_1/2∘S_1/2": lambda g: _OPS["Jq_1/2"](_OPS["S_1/2"](g)),
    "Jq_1/3∘S_1/3": lambda g: _OPS["Jq_1/3"](_OPS["S_1/3"](g)),
    "Jq_1/2∘S_1/2^2": lambda g: _OPS["Jq_1/2"](_OPS["S_1/2"](_OPS["S_1/2"](g))),
    "Jq_1/3∘S_1/3^2": lambda g: _OPS["Jq_1/3"](_OPS["S_1/3"](_OPS["S_1/3"](g))),
    "Mx∘S_1/2": lambda g: _OPS["Mx"](_OPS["S_1/2"](g)),
    "Mx∘S_1/3": lambda g: _OPS["Mx"](_OPS["S_1/3"](g)),
    "H∘J": lambda g: _OPS["H"](_OPS["J"](g)),
    "J+J∘S_1/2": lambda g: fps_add(_OPS["J"](g), _OPS["J"](_OPS["S_1/2"](g))),
    "J+J∘S_1/3": lambda g: fps_add(_OPS["J"](g), _OPS["J"](_OPS["S_1/3"](g))),
    "J+Jq_1/2": lambda g: fps_add(_OPS["J"](g), _OPS["Jq_1/2"](g)),
}

def eval_word(w: str) -> FPS:
    if w in _SEEDS:
        return _SEEDS[w]
    if w.startswith("Fix(") and w.endswith(")"):
        inner = w[4:-1]
        depth = 0
        split_idx = -1
        for i, ch in enumerate(inner):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ";" and depth == 0:
                split_idx = i
                break
        return op_Fix(eval_word(inner[:split_idx].strip()), _FIX_INNER[inner[split_idx + 1:].strip()])
    lp = w.index("(")
    return _OPS[w[:lp]](eval_word(w[lp + 1:-1]))

def _gamma_unweight_list(c, beta: Fraction):
    out = []
    ratio = Fraction(1, 1)
    for n, val in enumerate(c):
        if n > 0:
            ratio = ratio * (beta + n) / Fraction(n, 1)
        out.append(val * ratio)
    return out

def _derivs(c, max_r: int, N: int):
    ds = [list(c[:N])]
    cur = list(c)
    for _ in range(max_r):
        cur = [cur[n + 1] * Fraction(n + 1, 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    return ds

def search_dd_single_q(c_raw, qv: Fraction, rate: Fraction, r_max: int, s_max: int, dx_max: int, de_max: int, homog_only: bool):
    N = N_USE
    ds = _derivs(c_raw, r_max, N)
    exps = [get_exp(rate * e, N) for e in range(de_max + 1)]
    unit = [Fraction(1 if n == 0 else 0, 1) for n in range(N)]

    candidates = []
    for r in range(0, r_max + 1):
        for s in range(1, s_max + 1):
            dx_list = sorted(set([0, min(1, dx_max), min(2, dx_max), min(3, dx_max), dx_max]))
            de_list = [1, de_max] if de_max > 1 else [de_max]
            for dx in dx_list:
                for de in de_list:
                    if (r, s, dx, de) not in candidates:
                        candidates.append((r, s, dx, de))

    for r, s, dx, de in candidates:
        de_lhs = min(de, 1) if (not homog_only and de <= 2) else min(de, 2)
        lhs_cols = []
        for i in range(r + 1):
            for j in range(s + 1):
                base = _dilate(ds[i], qv**j, N) if j > 0 else ds[i]
                for m in range(de_lhs + 1):
                    eb = _mul_series(exps[m], base, N) if m > 0 else base
                    for k in range(dx + 1):
                        lhs_cols.append(_shift_x(eb, k, N))
        rhs_cols = []
        if not homog_only:
            for m in range(de + 1):
                eb = exps[m] if m > 0 else unit
                for k in range(min(dx, 3) + 1):
                    rhs_cols.append(_shift_x(eb, k, N))
        cols = lhs_cols + rhs_cols
        nc = len(cols)
        if nc > N - 8:
            continue
        fe = nc + 3
        rows = [[col[n] for col in cols] for n in range(fe)]
        v = fast_nullspace(rows, nc)
        if v is None:
            continue
        stride_j = (de_lhs + 1) * (dx + 1)
        has_j0 = any(v[i * (s + 1) * stride_j + t] != 0 for i in range(r + 1) for t in range(stride_j))
        has_j1 = any(v[i * (s + 1) * stride_j + j * stride_j + t] != 0 for i in range(r + 1) for j in range(1, s + 1) for t in range(stride_j))
        if not (has_j0 and has_j1):
            continue
        if all(sum(v[ci] * cols[ci][n] for ci in range(nc)) == 0 for n in range(fe, N)):
            return {"found": True, "shape": [r, s, dx, de], "validated_terms": N - fe, "cols": nc}
    return {"found": False}

def search_dd_two_base(c_raw, q1: Fraction, q2: Fraction, rate: Fraction, r_max: int, dx_max: int, homog_only: bool):
    N = N_USE
    ds = _derivs(c_raw, r_max, N)
    exps = [get_exp(rate, N), get_exp(2 * rate, N)]
    unit = [Fraction(1 if n == 0 else 0, 1) for n in range(N)]
    scales = [Fraction(1, 1), q1, q2, q1 * q2]

    for r in range(0, r_max + 1):
        for dx in range(0, min(dx_max, 2) + 1):
            lhs_cols = []
            for i in range(r + 1):
                for sc in scales:
                    base = _dilate(ds[i], sc, N) if sc != 1 else ds[i]
                    for m in (0, 1):
                        eb = _mul_series(exps[0], base, N) if m == 1 else base
                        for k in range(dx + 1):
                            lhs_cols.append(_shift_x(eb, k, N))
            rhs_cols = []
            if not homog_only:
                for eb in (unit, exps[0], exps[1]):
                    for k in range(min(dx, 2) + 1):
                        rhs_cols.append(_shift_x(eb, k, N))
            cols = lhs_cols + rhs_cols
            nc = len(cols)
            if nc > N - 8:
                continue
            fe = nc + 3
            rows = [[col[n] for col in cols] for n in range(fe)]
            v = fast_nullspace(rows, nc)
            if v is None:
                continue
            st = 2 * (dx + 1)
            has_1 = any(v[i * 4 * st + t] != 0 for i in range(r + 1) for t in range(st))
            has_q = any(v[i * 4 * st + sc_i * st + t] != 0 for i in range(r + 1) for sc_i in (1, 2, 3) for t in range(st))
            if not (has_1 and has_q):
                continue
            if all(sum(v[ci] * cols[ci][n] for ci in range(nc)) == 0 for n in range(fe, N)):
                return {"found": True, "shape": [r, "2-base", dx, 1 if homog_only else 2], "validated_terms": N - fe, "cols": nc}
    return {"found": False}

def search_dd_refined_exp(c_raw, qv: Fraction, sub_rate: Fraction, r_max: int, s_max: int, dx_max: int, homog_only: bool):
    """Exact search in refined exponential ring Q[x, e^{q*rho*x}, e^{rho*x}] for Fix(f; Jq_q)."""
    N = N_USE
    ds = _derivs(c_raw, r_max, N)
    inv_q = int(Fraction(1, 1) / qv)
    e_sub = get_exp(sub_rate, N)
    e_main = get_exp(sub_rate * inv_q, N)
    e_both = _mul_series(e_sub, e_main, N)
    unit = [Fraction(1 if n == 0 else 0, 1) for n in range(N)]
    exp_basis = [unit, e_sub, e_main, e_both]

    for r in range(0, min(r_max, 1) + 1):
        for s in range(1, min(s_max, 2) + 1):
            for dx in range(0, min(dx_max, 2) + 1):
                lhs_cols = []
                for i in range(r + 1):
                    for j in range(s + 1):
                        base = _dilate(ds[i], qv**j, N) if j > 0 else ds[i]
                        for eb in exp_basis:
                            eb_b = _mul_series(eb, base, N) if eb is not unit else base
                            for k in range(dx + 1):
                                lhs_cols.append(_shift_x(eb_b, k, N))
                rhs_cols = []
                if not homog_only:
                    for eb in exp_basis:
                        for k in range(min(dx, 2) + 1):
                            rhs_cols.append(_shift_x(eb, k, N))
                cols = lhs_cols + rhs_cols
                nc = len(cols)
                if nc > N - 8:
                    continue
                fe = nc + 3
                rows = [[col[n] for col in cols] for n in range(fe)]
                v = fast_nullspace(rows, nc)
                if v is None:
                    continue
                st = len(exp_basis) * (dx + 1)
                has_j0 = any(v[i * (s + 1) * st + t] != 0 for i in range(r + 1) for t in range(st))
                has_j1 = any(v[i * (s + 1) * st + j * st + t] != 0 for i in range(r + 1) for j in range(1, s + 1) for t in range(st))
                if not (has_j0 and has_j1):
                    continue
                if all(sum(v[ci] * cols[ci][n] for ci in range(nc)) == 0 for n in range(fe, N)):
                    return {"found": True, "shape": [r, s, dx, "refined_exp"], "validated_terms": N - fe, "cols": nc}
    return {"found": False}

def verify_one_fractal(rec: dict) -> dict:
    w = rec["word"]
    prof = predict_dd(w)
    fps = eval_word(w)
    c = list(fps.coeffs)
    prep = []
    if fps.beta != 0:
        c = _gamma_unweight_list(c, fps.beta)
        prep.append(f"Gamma_unweight({fps.beta})")
    if prof.is_ogf:
        c = [c[n] / Fraction(factorial(n), 1) for n in range(len(c))]
        prep.append("Borel")

    pred_cls = prof.dd_class()
    if len(prof.q_bases) >= 2:
        qs = sorted(prof.q_bases)
        res = search_dd_two_base(c, qs[0], qs[1], prof.exp_rate, min(prof.r, 2), min(prof.dx, 2), prof.is_homog)
    elif prof.exp_refined:
        res = search_dd_refined_exp(c, prof.q_primary, prof.exp_rate, min(prof.r, 1), min(prof.s, 2), min(prof.dx, 2), prof.is_homog)
    else:
        res = search_dd_single_q(c, prof.q_primary, prof.exp_rate, min(prof.r, 4), min(prof.s, 2), min(prof.dx, 4), min(prof.de, 2), prof.is_homog)

    cancelled = False
    if res["found"] and isinstance(res["shape"][1], int):
        obs_r, obs_s, obs_dx, _ = res["shape"]
        if obs_r < prof.r or obs_s < prof.s or obs_dx < prof.dx:
            cancelled = True

    return {
        "kind": "fractal",
        "word": w,
        "depth": rec["depth"],
        "seed": rec["seed"],
        "op_sig": "+".join([x for x in rec["ingredients"] if not x.endswith("_seed")]),
        "pred_class": pred_cls,
        "pred_shape": [prof.r, prof.s, prof.dx, prof.de],
        "exp_rate": str(prof.exp_rate),
        "prep": prep,
        "confirmed": res["found"],
        "obs_shape": res.get("shape"),
        "validated_terms": res.get("validated_terms", 0),
        "cancellation": cancelled,
    }

def verify_one_non_fractal(rec: dict) -> dict:
    w = rec["word"]
    prof = predict_word_profile(w)
    fps = eval_word(w)
    c = list(fps.coeffs[:N_USE])
    v0 = 0
    while v0 < len(c) and c[v0] == 0:
        v0 += 1
    s = c[v0:]
    M = len(s)
    R = min(prof.order, 5)

    if prof.ring == "Q(n)":
        for deg in (2, 3, 4, 5):
            nc = (R + 1) * (deg + 1)
            fe = nc + 3
            if fe + R >= M: continue
            rows = [[s[n + r] * Fraction(n**d, 1) for r in range(R + 1) for d in range(deg + 1)] for n in range(fe)]
            v = fast_nullspace(rows, nc)
            if v is not None and any(x != 0 for x in v[R * (deg + 1):]):
                if all(sum(v[r * (deg + 1) + d] * s[n + r] * Fraction(n**d, 1) for r in range(R + 1) for d in range(deg + 1)) == 0 for n in range(fe, M - R)):
                    return {"kind": "non_fractal", "word": w, "depth": rec["depth"], "pred_ring": prof.ring, "pred_order": prof.order,
                            "confirmed": True, "witness": f"holonomic(ord={R}, deg={deg}, val={M-R-fe})"}
    elif prof.ring in ("Q(Q)", "Q(n,Q)"):
        qb = next(iter(prof.q_bases))
        qv = Fraction(1, 2) if qb == "2" else (Fraction(1, 3) if qb == "3" else Fraction(2, 3))
        qp = [qv**n for n in range(M)]
        specs = [(0, 2), (0, 3), (0, 4)] if prof.ring == "Q(Q)" else [(1, 1), (2, 1), (1, 2), (2, 2), (3, 2)]
        for dn, dq in specs:
            ms = [(i, j) for i in range(dn + 1) for j in range(dq + 1)]
            nc = (R + 1) * len(ms)
            fe = nc + 3
            if fe + R >= M: continue
            rows = [[s[n + r] * Fraction(n**i, 1) * (qp[n]**j) for r in range(R + 1) for i, j in ms] for n in range(fe)]
            v = fast_nullspace(rows, nc)
            if v is not None and any(x != 0 for x in v[R * len(ms):]):
                if all(sum(v[r * len(ms) + idx] * s[n + r] * Fraction(n**i, 1) * (qp[n]**j) for r in range(R + 1) for idx, (i, j) in enumerate(ms)) == 0 for n in range(fe, M - R)):
                    return {"kind": "non_fractal", "word": w, "depth": rec["depth"], "pred_ring": prof.ring, "pred_order": prof.order,
                            "confirmed": True, "witness": f"{prof.ring}(q={qv}, ord={R}, bideg=({dn},{dq}), val={M-R-fe})"}
    elif prof.ring == "multi_base":
        p2 = [Fraction(1, 2)**n for n in range(M)]
        p3 = [Fraction(1, 3)**n for n in range(M)]
        def mb(n):
            return [Fraction(1,1), p2[n], p3[n], p2[n]*p3[n], p2[n]**2, p3[n]**2, p2[n]**2*p3[n], p2[n]*p3[n]**2]
        nc = (R + 1) * 8
        fe = nc + 3
        if fe + R < M:
            rows = [[s[n + r] * bk for r in range(R + 1) for bk in mb(n)] for n in range(1, fe + 1)]
            v = fast_nullspace(rows, nc)
            if v is not None and any(x != 0 for x in v[R * 8:]):
                if all(sum(v[r * 8 + idx] * s[n + r] * bk for r in range(R + 1) for idx, bk in enumerate(mb(n))) == 0 for n in range(fe + 1, M - R)):
                    return {"kind": "non_fractal", "word": w, "depth": rec["depth"], "pred_ring": prof.ring, "pred_order": prof.order,
                            "confirmed": True, "witness": f"multi_basic(ord={R}, deg2, val={M-R-fe-1})"}
    return {"kind": "non_fractal", "word": w, "depth": rec["depth"], "pred_ring": prof.ring, "pred_order": prof.order,
            "confirmed": False, "witness": "open at N=68 cap"}

def main():
    t0 = time.time()
    br_path = "/workspace/research/emergence-engine/bridges_results.jsonl"
    out_path = "/workspace/research/emergence-engine/dd_results.jsonl"

    open_frac, open_nf = [], []
    with open(br_path) as f:
        for line in f:
            r = json.loads(line)
            if r["bridge_type"] == "open":
                (open_frac if r["gap"] == "G1_fractal" else open_nf).append(r)

    pred_counts = Counter()
    pred_by_depth = defaultdict(Counter)
    for r in open_frac:
        p = predict_dd(r["word"])
        c = p.dd_class()
        pred_counts[c] += 1
        pred_by_depth[r["depth"]][c] += 1

    print("=== FULL 943 OPEN FRACTAL PREDICTION BREAKDOWN (REFINED RULES) ===")
    print("By predicted DD class:", dict(pred_counts))
    for d in sorted(pred_by_depth):
        print(f"  depth {d}: {dict(pred_by_depth[d])}")

    by_sig = defaultdict(list)
    for r in open_frac:
        sig = "+".join([x for x in r["ingredients"] if not x.endswith("_seed")])
        by_sig[sig].append(r)

    frac_sample = []
    for sig in sorted(by_sig):
        items = sorted(by_sig[sig], key=lambda x: (x["depth"], 0 if "egf" in x["seed"] else 1, x["word"]))
        frac_sample.extend(items[:3])

    nf_by_key = defaultdict(list)
    for r in open_nf:
        p = predict_word_profile(r["word"])
        nf_by_key[(p.ring, p.order)].append(r)
    nf_sample = []
    for k in sorted(nf_by_key):
        nf_sample.extend(sorted(nf_by_key[k], key=lambda x: x["word"])[:4])

    print(f"\nRunning exact N={N_USE} verification on {len(frac_sample)} fractal + {len(nf_sample)} non-fractal...", flush=True)
    ncpu = min(os.cpu_count() or 4, 8)
    results = []
    with ProcessPoolExecutor(max_workers=ncpu) as ex:
        futs = [ex.submit(verify_one_fractal, r) for r in frac_sample] + [ex.submit(verify_one_non_fractal, r) for r in nf_sample]
        for i, fut in enumerate(as_completed(futs), 1):
            results.append(fut.result())

    results.sort(key=lambda r: (r["kind"], r.get("depth", 0), r["word"]))
    with open(out_path, "w") as f:
        for r in results:
            f.write(json.dumps(r) + "\n")

    fr = [r for r in results if r["kind"] == "fractal"]
    nf = [r for r in results if r["kind"] == "non_fractal"]
    fr_ok = [r for r in fr if r["confirmed"]]
    nf_ok = [r for r in nf if r["confirmed"]]

    print(f"\n=== VERIFICATION SUMMARY ({time.time() - t0:.1f}s) ===")
    print(f"Fractal stratified sample    : {len(fr_ok)}/{len(fr)} CONFIRMED")
    print(f"Non-fractal stratified sample: {len(nf_ok)}/{len(nf)} CONFIRMED")

    print("\n--- Fractal by predicted class ---")
    for cls in sorted(set(r["pred_class"] for r in fr)):
        sub = [r for r in fr if r["pred_class"] == cls]
        ok = [r for r in sub if r["confirmed"]]
        print(f"  {cls:18s}: {len(ok):3d}/{len(sub):3d} confirmed")

    print("\n--- Fractal by depth ---")
    for d in sorted(set(r["depth"] for r in fr)):
        sub = [r for r in fr if r["depth"] == d]
        ok = [r for r in sub if r["confirmed"]]
        print(f"  depth {d}: {len(ok):3d}/{len(sub):3d} confirmed")

    print("\n--- Key Newly Confirmed Cases (D(takagi), Fix(J), Fix(Jq_q), OGF-Borel) ---")
    watch = {"D(takagi_egf)", "D(cantor_ogf)", "J2(cantor_ogf)", "Fix(cantor_egf; J)", "Fix(cantor_ogf; Mx)",
             "Fix(cantor_egf; Jq_1/3)", "Fix(takagi_egf; Jq_1/2)", "D(S_1/2(takagi_egf))", "H(J(takagi_egf))",
             "Fix(cantor_egf; J2)", "D(Mx(takagi_egf))", "Fix(takagi_egf; J)"}
    for r in fr:
        if r["word"] in watch:
            print(f"  {r['word']:32s} | ok={r['confirmed']} | pred={r['pred_class']} {r['pred_shape']} -> obs={r['obs_shape']} (val={r['validated_terms']})")

    print("\n--- Cancellations Found ---")
    cancs = [r for r in fr_ok if r["cancellation"]]
    print(f"  Total cancellations: {len(cancs)}")
    for r in cancs[:20]:
        print(f"  {r['word']:36s} | pred={r['pred_shape']} -> obs={r['obs_shape']} | prep={r['prep']}")

    print("\n--- Non-Fractal Newly Confirmed ---")
    for r in nf_ok:
        print(f"  {r['word']:38s} | {r['witness']}")

if __name__ == "__main__":
    main()
