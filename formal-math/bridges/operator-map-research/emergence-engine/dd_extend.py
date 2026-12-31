#!/usr/bin/env python3
"""Part A (fast 100% mod-p prescreened + exact QQ DomainMatrix verification at N=144, >=20 held-out terms)
for all 45 previously unconfirmed fractal cases + broad stratified batch of the 794 unsampled open fractals.
Writes only dd_extend_results.jsonl."""
import argparse
import json
import os
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add, FPS
from closure_dd import predict_dd
from bridge_detectors import get_exp, _mul_series, _dilate, _shift_x

N_WORK = 152
N_USE = 144
MIN_HELD_OUT = 20
P1 = 1000000007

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

def _mod_p(val: Fraction, p: int) -> int:
    return (val.numerator % p) * pow(val.denominator % p, p - 2, p) % p

def _derivs_mod(c_mod, max_r: int, N: int, p: int):
    ds = [c_mod[:N]]
    cur = list(c_mod)
    for _ in range(max_r):
        cur = [(cur[n + 1] * (n + 1)) % p for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    return ds

def _dilate_mod(a, sc_mod: int, N: int, p: int):
    out = [0] * N
    pw = 1
    for n in range(N):
        out[n] = (a[n] * pw) % p
        pw = (pw * sc_mod) % p
    return out

def _mul_mod(a, b, N: int, p: int):
    out = [0] * N
    for n in range(N):
        s = 0
        for k in range(n + 1):
            s += a[k] * b[n - k]
        out[n] = s % p
    return out

def _shift_mod(a, k: int, N: int):
    if k == 0:
        return a
    return [0] * k + a[:N - k]

def _nullspace_mod_p(cols_mod, nc: int, fe: int, p: int):
    A = [[cols_mod[j][i] for j in range(nc)] for i in range(fe)]
    pivots = []
    row = 0
    for col in range(nc):
        piv = -1
        for r in range(row, fe):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[row], A[piv] = A[piv], A[row]
        inv = pow(A[row][col], p - 2, p)
        prow = A[row]
        for j in range(col, nc):
            prow[j] = (prow[j] * inv) % p
        for r in range(fe):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                ar = A[r]
                for j in range(col, nc):
                    ar[j] = (ar[j] - f * prow[j]) % p
        pivots.append(col)
        row += 1
        if row == fe:
            break
    if len(pivots) == nc:
        return []
    piv_set = set(pivots)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * nc
        vec[fc] = 1
        for r_idx, pc in enumerate(pivots):
            vec[pc] = (-A[r_idx][fc]) % p
        basis.append(vec)
    return basis

def _verify_exact_winner(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r: int, dx: int, homog: bool, N: int):
    """Build exact Fraction columns ONCE for the mod-p winning shape and confirm via DomainMatrix over QQ
    + exact zero residual on ALL N - fe >= 20 held-out terms."""
    ds = [list(c_raw[:N])]
    cur = list(c_raw)
    for _ in range(r):
        cur = [cur[n + 1] * Fraction(n + 1, 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    exp_cache = {}
    for rt in set(exp_rates_lhs + exp_rates_rhs):
        if rt != 0:
            exp_cache[rt] = get_exp(rt, N)
    lhs_cols = []
    j0_idx, j1_idx = set(), set()
    for i in range(r + 1):
        for s_idx, sc in enumerate(scales):
            base = _dilate(ds[i], sc, N) if sc != 1 else ds[i]
            for rt in exp_rates_lhs:
                eb_b = _mul_series(exp_cache[rt], base, N) if rt != 0 else base
                for k in range(dx + 1):
                    idx = len(lhs_cols)
                    lhs_cols.append(_shift_x(eb_b, k, N))
                    if s_idx == 0:
                        j0_idx.add(idx)
                    else:
                        j1_idx.add(idx)
    rhs_cols = []
    if not homog:
        unit = [Fraction(1 if n == 0 else 0, 1) for n in range(N)]
        for rt in exp_rates_rhs:
            base = exp_cache[rt] if rt != 0 else unit
            for k in range(dx + 1):
                rhs_cols.append(_shift_x(base, k, N))
    cols = lhs_cols + rhs_cols
    nc = len(cols)
    fe = nc + 4
    if N - fe < MIN_HELD_OUT:
        return None
    rows_qq = [[QQ(cols[j][i].numerator, cols[j][i].denominator) for j in range(nc)] for i in range(fe)]
    dm = DomainMatrix(rows_qq, (fe, nc), QQ)
    ns = dm.nullspace()
    if ns.shape[0] == 0:
        return None
    for raw_vec in ns.to_list():
        v = [Fraction(int(x.numerator), int(x.denominator)) for x in raw_vec]
        if not (any(v[i] != 0 for i in j0_idx) and any(v[i] != 0 for i in j1_idx)):
            continue
        if all(sum(v[ci] * cols[ci][n] for ci in range(nc)) == 0 for n in range(fe, N)):
            return N - fe
    return None

def _extract_extra_bases_and_rates(w: str, prof):
    q_bases = set(prof.q_bases)
    rates = {prof.exp_rate}
    if "Fix(" in w:
        if "S_1/2" in w or "Jq_1/2" in w:
            if prof.q_primary != Fraction(1, 2):
                q_bases.add(Fraction(1, 2))
            if "Jq_1/2" in w:
                rates.add(prof.exp_rate * Fraction(1, 2))
        if "S_1/3" in w or "Jq_1/3" in w:
            if prof.q_primary != Fraction(1, 3):
                q_bases.add(Fraction(1, 3))
            if "Jq_1/3" in w:
                rates.add(prof.exp_rate * Fraction(1, 3))
    return sorted(q_bases), sorted(rates)

def verify_extended(rec: dict) -> dict:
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

    q_bases, rates = _extract_extra_bases_and_rates(w, prof)
    r_hi = min(max(prof.r + 2, 3), 6 if (prof.is_ogf and "H∘J" in w) else 5)
    dx_hi = min(max(prof.dx + 2, 3), 6)
    s_hi = min(max(prof.s, 1), 3)

    # Convert c to mod P1 ONCE
    c_mod = [_mod_p(x, P1) for x in c]
    ds_mod = _derivs_mod(c_mod, r_hi, N_USE, P1)

    if prof.exp_refined or len(rates) > 1:
        r_small = min(rates)
        r_main = max(rates)
        if r_small == r_main:
            inv_q = int(Fraction(1, 1) / prof.q_primary)
            r_main = r_small * inv_q
        exp_rates_lhs = [Fraction(0, 1), r_small, r_main, r_small + r_main]
        exp_rates_rhs = list(exp_rates_lhs) if not prof.is_homog else []
        exp_tag = "refined_exp"
    else:
        exp_rates_lhs = [Fraction(0, 1), prof.exp_rate]
        exp_rates_rhs = [Fraction(0, 1), prof.exp_rate, 2 * prof.exp_rate] if not prof.is_homog else []
        exp_tag = str(prof.de)

    # Precompute exp series mod P1 ONCE
    exp_mod = {}
    for rt in set(exp_rates_lhs + exp_rates_rhs):
        if rt != 0:
            exp_mod[rt] = [_mod_p(x, P1) for x in get_exp(rt, N_USE)]
    unit_mod = [1 if n == 0 else 0 for n in range(N_USE)]

    scale_families = []
    if len(q_bases) == 1:
        q = q_bases[0]
        for s in range(1, s_hi + 1):
            scale_families.append((s, [q**j for j in range(s + 1)]))
    else:
        q1, q2 = q_bases[0], q_bases[1]
        scale_families.append(("2-base(4)", [Fraction(1,1), q1, q2, q1*q2]))
        if prof.s >= 3:
            sc_set = sorted(set([Fraction(1,1), q1, q2, q1*q1, q1*q2, q2*q2, q1*q1*q2, q1*q2*q2]), reverse=True)
            scale_families.append(("2-base(8)", sc_set))

    # Precompute ALL base mod-P1 vectors (i, sc, rt) ONCE!
    all_scales = set()
    for _, scs in scale_families:
        all_scales.update(scs)
    base_mod_cache = {}
    for i in range(r_hi + 1):
        for sc in all_scales:
            d_sc = _dilate_mod(ds_mod[i], _mod_p(sc, P1), N_USE, P1) if sc != 1 else ds_mod[i]
            for rt in exp_rates_lhs:
                base_mod_cache[(i, sc, rt)] = _mul_mod(exp_mod[rt], d_sc, N_USE, P1) if rt != 0 else d_sc

    cands = []
    for s_label, scales in scale_families:
        for r in range(0, r_hi + 1):
            for dx in range(0, dx_hi + 1):
                est_cols = (r + 1) * len(scales) * len(exp_rates_lhs) * (dx + 1) + (0 if prof.is_homog else len(exp_rates_rhs) * (dx + 1))
                cands.append((est_cols, r, s_label, scales, dx))
    cands.sort(key=lambda t: (t[0], t[1], t[4]))

    saw_capped = False
    tested_pred_or_above = False

    for est_cols, r, s_label, scales, dx in cands:
        fe = est_cols + 4
        if N_USE - fe < MIN_HELD_OUT:
            if r <= prof.r + 1 and dx <= prof.dx + 1:
                saw_capped = True
            continue
        lhs_cols_p = []
        j0_idx, j1_idx = set(), set()
        for i in range(r + 1):
            for s_idx, sc in enumerate(scales):
                for rt in exp_rates_lhs:
                    bvec = base_mod_cache[(i, sc, rt)]
                    for k in range(dx + 1):
                        idx = len(lhs_cols_p)
                        lhs_cols_p.append(_shift_mod(bvec, k, N_USE))
                        if s_idx == 0:
                            j0_idx.add(idx)
                        else:
                            j1_idx.add(idx)
        rhs_cols_p = []
        if not prof.is_homog:
            for rt in exp_rates_rhs:
                bvec = exp_mod[rt] if rt != 0 else unit_mod
                for k in range(dx + 1):
                    rhs_cols_p.append(_shift_mod(bvec, k, N_USE))
        cols_p = lhs_cols_p + rhs_cols_p
        nc = len(cols_p)
        basis = _nullspace_mod_p(cols_p, nc, fe, P1)
        passed_p = False
        for vec in basis:
            if not (any(vec[i] != 0 for i in j0_idx) and any(vec[i] != 0 for i in j1_idx)):
                continue
            if all(sum(vec[ci] * cols_p[ci][n] for ci in range(nc)) % P1 == 0 for n in range(fe, N_USE)):
                passed_p = True
                break
        if passed_p:
            val = _verify_exact_winner(c, scales, exp_rates_lhs, exp_rates_rhs, r, dx, prof.is_homog, N_USE)
            if val is not None:
                cancelled = (r < prof.r or (isinstance(s_label, int) and s_label < prof.s) or dx < prof.dx)
                return {
                    "word": w, "depth": rec["depth"], "seed": rec["seed"],
                    "op_sig": "+".join([x for x in rec["ingredients"] if not x.endswith("_seed")]),
                    "pred_class": prof.dd_class(),
                    "pred_shape": [prof.r, prof.s, prof.dx, prof.de],
                    "status": "confirmed",
                    "obs_shape": [r, s_label, dx, exp_tag],
                    "cols": nc,
                    "validated_terms": val,
                    "cancellation": cancelled,
                    "prep": prep,
                }
        if r >= prof.r and dx >= prof.dx:
            tested_pred_or_above = True

    final_status = "still_capped" if (saw_capped or not tested_pred_or_above) else "counterexample"
    return {
        "word": w, "depth": rec["depth"], "seed": rec["seed"],
        "op_sig": "+".join([x for x in rec["ingredients"] if not x.endswith("_seed")]),
        "pred_class": prof.dd_class(),
        "pred_shape": [prof.r, prof.s, prof.dx, prof.de],
        "status": final_status,
        "obs_shape": None,
        "cols": 0,
        "validated_terms": 0,
        "cancellation": False,
        "prep": prep,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=["unconfirmed", "unsampled"], required=True)
    ap.add_argument("--limit", type=int, default=200)
    args = ap.parse_args()

    t0 = time.time()
    br_path = "/workspace/research/emergence-engine/bridges_results.jsonl"
    dd_path = "/workspace/research/emergence-engine/dd_results.jsonl"
    out_path = "/workspace/research/emergence-engine/dd_extend_results.jsonl"

    by_word = {}
    with open(br_path) as f:
        for line in f:
            r = json.loads(line)
            if r["bridge_type"] == "open" and r["gap"] == "G1_fractal":
                by_word[r["word"]] = r

    sampled_words = set()
    unconf_words = []
    with open(dd_path) as f:
        for line in f:
            r = json.loads(line)
            if r["kind"] == "fractal":
                sampled_words.add(r["word"])
                if not r["confirmed"]:
                    unconf_words.append(r["word"])

    already_done = set()
    if os.path.exists(out_path):
        with open(out_path) as f:
            for line in f:
                already_done.add(json.loads(line)["word"])

    if args.phase == "unconfirmed":
        todo = [by_word[w] for w in unconf_words if w not in already_done]
    else:
        by_sig = defaultdict(list)
        for w, r in by_word.items():
            if w not in sampled_words and w not in already_done:
                sig = "+".join([x for x in r["ingredients"] if not x.endswith("_seed")])
                by_sig[sig].append(r)
        todo = []
        queues = {sig: sorted(items, key=lambda x: (x["depth"], 0 if "egf" in x["seed"] else 1, x["word"]))
                  for sig, items in by_sig.items()}
        sigs = sorted(queues.keys())
        while len(todo) < args.limit:
            added = False
            for sig in sigs:
                if queues[sig] and len(todo) < args.limit:
                    todo.append(queues[sig].pop(0))
                    added = True
            if not added:
                break

    print(f"=== PHASE {args.phase.upper()}: testing {len(todo)} open fractals at N={N_USE} (min {MIN_HELD_OUT} held-out) ===", flush=True)
    ncpu = min(os.cpu_count() or 4, 8)
    results = []
    with ProcessPoolExecutor(max_workers=ncpu) as ex:
        futs = {ex.submit(verify_extended, rec): rec["word"] for rec in todo}
        for i, fut in enumerate(as_completed(futs), 1):
            res = fut.result()
            res["phase"] = args.phase
            results.append(res)
            with open(out_path, "a") as out_f:
                out_f.write(json.dumps(res) + "\n")
            if i % 20 == 0 or i == len(todo):
                c = Counter(r["status"] for r in results)
                print(f"  [{i}/{len(todo)}] ({time.time()-t0:.1f}s) status={dict(c)}", flush=True)

    c = Counter(r["status"] for r in results)
    print(f"\n=== PHASE {args.phase.upper()} SUMMARY ({time.time()-t0:.1f}s) ===")
    print("Status counts:", dict(c))
    print("By pred_class:")
    for cls in sorted(set(r["pred_class"] for r in results)):
        sub = [r for r in results if r["pred_class"] == cls]
        print(f"  {cls:16s}: {dict(Counter(r['status'] for r in sub))}")
    print("By depth:")
    for d in sorted(set(r["depth"] for r in results)):
        sub = [r for r in results if r["depth"] == d]
        print(f"  depth {d}: {dict(Counter(r['status'] for r in sub))}")
    cancs = [r for r in results if r["status"] == "confirmed" and r["cancellation"]]
    print(f"Cancellations among confirmed: {len(cancs)}/{c.get('confirmed', 0)}")
    cexs = [r for r in results if r["status"] == "counterexample"]
    if cexs:
        print("COUNTEREXAMPLES:")
        for r in cexs:
            print(f"  {r['word']:42s} | pred={r['pred_class']} {r['pred_shape']} | prep={r['prep']}")
    caps = [r for r in results if r["status"] == "still_capped"]
    if caps:
        print(f"STILL CAPPED ({len(caps)}, first 15):")
        for r in caps[:15]:
            print(f"  {r['word']:42s} | pred={r['pred_class']} {r['pred_shape']}")

if __name__ == "__main__":
    main()
