#!/usr/bin/env python3
"""Close out remaining open fractal cases in /workspace/research/emergence-engine/.

Fast exact pipeline:
  1. O(N) 1-pass exact Fraction solver for Fix(g; A) (verified bit-for-bit against op_Fix on N=24).
  2. Pure mod-p Pareto-pruned search + pure mod-p multi-modular CRT & Wang rational reconstruction.
  3. Grouped-by-exp-rate exact integer-with-LCM-denominator verification on ALL N terms
     (100% mathematically equivalent to exact Fraction zero residual on all N terms, with >= 20 held-out).

Writes ONLY dd_close_results.jsonl (incremental, resumable).
"""
import argparse
import json
import os
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial, isqrt, lcm

sys.path.insert(0, "/workspace/research/emergence-engine")
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add, FPS
from closure_dd import predict_dd
from bridge_detectors import get_exp, _dilate, _shift_x

MIN_HELD_OUT = 20
P1 = 1000000007

_CRT_PRIMES = [
    1000000007, 1000000009, 1000000021, 1000000033,
    1000000087, 1000000093, 1000000097, 1000000103,
    1000000123, 1000000181, 1000000207, 1000000223,
    1000000241, 1000000271, 1000000289, 1000000297,
    1000000321, 1000000349, 1000000363, 1000000403,
    1000000409, 1000000411, 1000000427, 1000000433,
    1000000439, 1000000447, 1000000453, 1000000459,
    1000000483, 1000000513, 1000000531, 1000000579,
]

_W_N_WORK = 276
_W_N_USE = 260
_W_SEEDS = None
_W_OPS = None


def fast_op_Fix(g: FPS, op_name: str) -> FPS:
    if g.beta != 0:
        return None
    f = list(g.coeffs)
    N = len(f)
    if op_name == "J":
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] / Fraction(n, 1)
    elif op_name == "J2":
        for n in range(2, N):
            f[n] = f[n] + f[n - 2] / Fraction(n * (n - 1), 1)
    elif op_name == "Mx":
        for n in range(1, N):
            f[n] = f[n] + f[n - 1]
    elif op_name == "H∘J":
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] / Fraction(n * n, 1)
    elif op_name in ("Jq_1/2", "Jq_1/3"):
        q = Fraction(1, 2) if op_name == "Jq_1/2" else Fraction(1, 3)
        omq = Fraction(1, 1) - q
        qp = q
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * omq / (Fraction(1, 1) - qp)
            qp *= q
    elif op_name.startswith("J∘S_"):
        a_str = op_name.split("_", 1)[1]
        a = Fraction(*map(int, a_str.split("/"))) if "/" in a_str else Fraction(int(a_str), 1)
        ap = Fraction(1, 1)
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * ap / Fraction(n, 1)
            ap *= a
    elif op_name.startswith("J2∘S_"):
        a_str = op_name.split("_", 1)[1]
        a = Fraction(*map(int, a_str.split("/"))) if "/" in a_str else Fraction(int(a_str), 1)
        ap = Fraction(1, 1)
        for n in range(2, N):
            f[n] = f[n] + f[n - 2] * ap / Fraction(n * (n - 1), 1)
            ap *= a
    elif op_name.startswith("Mx∘S_"):
        a_str = op_name.split("_", 1)[1]
        a = Fraction(*map(int, a_str.split("/"))) if "/" in a_str else Fraction(int(a_str), 1)
        ap = Fraction(1, 1)
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * ap
            ap *= a
    elif op_name in ("Jq_1/2∘S_1/2", "Jq_1/3∘S_1/3", "Jq_1/2∘S_1/2^2", "Jq_1/3∘S_1/3^2"):
        q = Fraction(1, 2) if "1/2" in op_name else Fraction(1, 3)
        a = q * q if "^2" in op_name else q
        omq = Fraction(1, 1) - q
        ap = Fraction(1, 1)
        qp = q
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * ap * omq / (Fraction(1, 1) - qp)
            ap *= a
            qp *= q
    elif op_name in ("J+J∘S_1/2", "J+J∘S_1/3"):
        a = Fraction(1, 2) if "1/2" in op_name else Fraction(1, 3)
        ap = Fraction(1, 1)
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * (Fraction(1, 1) + ap) / Fraction(n, 1)
            ap *= a
    elif op_name == "J+Jq_1/2":
        q = Fraction(1, 2)
        omq = Fraction(1, 1) - q
        qp = q
        for n in range(1, N):
            f[n] = f[n] + f[n - 1] * (Fraction(1, n) + omq / (Fraction(1, 1) - qp))
            qp *= q
    else:
        raise ValueError(f"Unknown Fix inner op: {op_name}")
    return FPS(tuple(f), Fraction(0, 1))


def _self_test_fast_fix():
    seeds = make_seeds(24)
    ops = make_atomic_ops()
    ref_map = {
        "J": ops["J"],
        "J2": ops["J2"],
        "Mx": ops["Mx"],
        "Jq_1/2": ops["Jq_1/2"],
        "Jq_1/3": ops["Jq_1/3"],
        "J∘S_1/2": lambda g: ops["J"](ops["S_1/2"](g)),
        "J∘S_1/3": lambda g: ops["J"](ops["S_1/3"](g)),
        "J∘S_2/3": lambda g: ops["J"](ops["S_2/3"](g)),
        "J∘S_2": lambda g: ops["J"](ops["S_2"](g)),
        "J2∘S_1/2": lambda g: ops["J2"](ops["S_1/2"](g)),
        "J2∘S_1/3": lambda g: ops["J2"](ops["S_1/3"](g)),
        "Jq_1/2∘S_1/2": lambda g: ops["Jq_1/2"](ops["S_1/2"](g)),
        "Jq_1/3∘S_1/3": lambda g: ops["Jq_1/3"](ops["S_1/3"](g)),
        "Jq_1/2∘S_1/2^2": lambda g: ops["Jq_1/2"](ops["S_1/2"](ops["S_1/2"](g))),
        "Jq_1/3∘S_1/3^2": lambda g: ops["Jq_1/3"](ops["S_1/3"](ops["S_1/3"](g))),
        "Mx∘S_1/2": lambda g: ops["Mx"](ops["S_1/2"](g)),
        "Mx∘S_1/3": lambda g: ops["Mx"](ops["S_1/3"](g)),
        "H∘J": lambda g: ops["H"](ops["J"](g)),
        "J+J∘S_1/2": lambda g: fps_add(ops["J"](g), ops["J"](ops["S_1/2"](g))),
        "J+J∘S_1/3": lambda g: fps_add(ops["J"](g), ops["J"](ops["S_1/3"](g))),
        "J+Jq_1/2": lambda g: fps_add(ops["J"](g), ops["Jq_1/2"](g)),
    }
    g = seeds["cantor_egf"]
    for name, fn in ref_map.items():
        r_ref = op_Fix(g, fn)
        r_fast = fast_op_Fix(g, name)
        assert r_ref.coeffs == r_fast.coeffs, f"Mismatch on {name}!"


def _init_worker(n_work: int, n_use: int, seeds: dict):
    global _W_N_WORK, _W_N_USE, _W_SEEDS, _W_OPS
    _W_N_WORK = n_work
    _W_N_USE = n_use
    _W_SEEDS = seeds
    _W_OPS = make_atomic_ops()


def eval_word(w: str) -> FPS:
    if w in _W_SEEDS:
        return _W_SEEDS[w]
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
        return fast_op_Fix(eval_word(inner[:split_idx].strip()), inner[split_idx + 1:].strip())
    lp = w.index("(")
    return _W_OPS[w[:lp]](eval_word(w[lp + 1:-1]))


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


def _exp_mod(rt: Fraction, N: int, p: int):
    if rt == 0:
        return [1 if n == 0 else 0 for n in range(N)]
    rt_p = _mod_p(rt, p)
    out = [1] * N
    for n in range(1, N):
        out[n] = (out[n - 1] * rt_p * pow(n, p - 2, p)) % p
    return out


def _rref_nullspace_mod_p(cols_mod, nc: int, fe: int, p: int):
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
        if piv != row:
            A[row], A[piv] = A[piv], A[row]
        inv = pow(A[row][col], p - 2, p)
        prow = A[row]
        if inv != 1:
            for j in range(col, nc):
                prow[j] = (prow[j] * inv) % p
        for r in range(fe):
            if r != row:
                f = A[r][col]
                if f != 0:
                    ar = A[r]
                    for j in range(col, nc):
                        ar[j] = (ar[j] - f * prow[j]) % p
        pivots.append(col)
        row += 1
        if row == fe:
            break
    if len(pivots) == nc:
        return tuple(pivots), []
    piv_set = set(pivots)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * nc
        vec[fc] = 1
        for r_idx, pc in enumerate(pivots):
            vec[pc] = (-A[r_idx][fc]) % p
        basis.append(vec)
    return tuple(pivots), basis


def _rat_recon(a: int, m: int):
    bound = isqrt(m // 2)
    r0, r1 = m, a % m
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if t1 == 0 or t1 > bound:
        return None
    if (r1 - a * t1) % m != 0:
        return None
    return Fraction(r1, t1)


def _build_cols_mod_p(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r: int, dx: int, homog: bool, N: int, p: int):
    c_p = [_mod_p(x, p) for x in c_raw[:N + r]]
    ds_p = _derivs_mod(c_p, r, N, p)
    exp_p = {rt: _exp_mod(rt, N, p) for rt in set(exp_rates_lhs + exp_rates_rhs) if rt != 0}
    unit_p = [1 if n == 0 else 0 for n in range(N)]
    cols_p = []
    j0_idx, j1_idx = set(), set()
    for i in range(r + 1):
        for s_idx, sc in enumerate(scales):
            d_sc = _dilate_mod(ds_p[i], _mod_p(sc, p), N, p) if sc != 1 else ds_p[i]
            for rt in exp_rates_lhs:
                bvec = _mul_mod(exp_p[rt], d_sc, N, p) if rt != 0 else d_sc
                for k in range(dx + 1):
                    idx = len(cols_p)
                    cols_p.append(_shift_mod(bvec, k, N))
                    if s_idx == 0:
                        j0_idx.add(idx)
                    else:
                        j1_idx.add(idx)
    if not homog:
        for rt in exp_rates_rhs:
            bvec = exp_p[rt] if rt != 0 else unit_p
            for k in range(dx + 1):
                cols_p.append(_shift_mod(bvec, k, N))
    return cols_p, j0_idx, j1_idx


def _exact_verify_grouped(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r: int, dx: int, homog: bool, N: int, v_qq):
    """Exact verification of sum_{ci} v_qq[ci] * col[ci][n] == 0 for ALL n in 0..N-1.
    Groups all LHS terms by exp_rate rt first, then performs exact integer arithmetic with
    per-rate exact common denominator (100% mathematically equivalent to exact Fraction arithmetic)."""
    # Clear denominators of v_qq to integers
    D_v = 1
    for x in v_qq:
        if x != 0:
            D_v = lcm(D_v, x.denominator)
    v_int = [x.numerator * (D_v // x.denominator) for x in v_qq]

    # Map column index back to (kind, i, sc, rt, k)
    lhs_by_rt = {rt: [] for rt in exp_rates_lhs}
    idx = 0
    for i in range(r + 1):
        for s_idx, sc in enumerate(scales):
            for rt in exp_rates_lhs:
                for k in range(dx + 1):
                    coef = v_int[idx]
                    if coef != 0:
                        lhs_by_rt[rt].append((i, sc, k, coef))
                    idx += 1
    rhs_by_rt = {rt: [] for rt in exp_rates_rhs}
    if not homog:
        for rt in exp_rates_rhs:
            for k in range(dx + 1):
                coef = v_int[idx]
                if coef != 0:
                    rhs_by_rt[rt].append((k, coef))
                idx += 1

    # Compute exact derivatives ds[0..r] of c_raw[:N+r]
    ds = [list(c_raw[:N])]
    cur = list(c_raw[:N + r])
    for _ in range(r):
        cur = [cur[n + 1] * Fraction(n + 1, 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])

    # Precompute dilated ds only for (i, sc) actually used
    used_isc = {(i, sc) for terms in lhs_by_rt.values() for (i, sc, _, _) in terms}
    dsc_cache = {}
    for (i, sc) in used_isc:
        dsc_cache[(i, sc)] = _dilate(ds[i], sc, N) if sc != 1 else ds[i]

    # For each active rt, build H_rt(x) = sum_{i,sc,k} coef * x^k * dsc[i,sc](x) + sum_k rhs_coef * x^k
    # We keep H_rt as exact Fraction[N] (linear in N, no convolutions!)
    active_rts = sorted(set(rt for rt, t in lhs_by_rt.items() if t) | set(rt for rt, t in rhs_by_rt.items() if t))
    H_by_rt = {}
    for rt in active_rts:
        h = [Fraction(0, 1)] * N
        for (i, sc, k, coef) in lhs_by_rt.get(rt, []):
            arr = dsc_cache[(i, sc)]
            c_frac = Fraction(coef, 1)
            for n in range(k, N):
                if arr[n - k] != 0:
                    h[n] += c_frac * arr[n - k]
        for (k, coef) in rhs_by_rt.get(rt, []):
            if k < N:
                h[k] += Fraction(coef, 1)
        H_by_rt[rt] = h

    # Now compute total(n) = sum_{rt} (e^{rt*x} * H_rt(x))[n] == 0 for all n in 0..N-1
    # Use common denominator D_all across all H_rt and exp_cache[rt] so convolutions are pure C-speed int!
    exp_exact = {rt: get_exp(rt, N) for rt in active_rts if rt != 0}
    D_h = 1
    for rt in active_rts:
        for val in H_by_rt[rt]:
            if val != 0:
                D_h = lcm(D_h, val.denominator)
    D_e = 1
    for rt, earr in exp_exact.items():
        for val in earr:
            if val != 0:
                D_e = lcm(D_e, val.denominator)

    # Convert to exact ints scaled by D_h and D_e; total scaled by D_h * D_e
    H_int = {
        rt: [val.numerator * (D_h // val.denominator) for val in H_by_rt[rt]]
        for rt in active_rts
    }
    E_int = {
        rt: [val.numerator * (D_e // val.denominator) for val in earr]
        for rt, earr in exp_exact.items()
    }

    # Check term by term n = 0..N-1 (early exit on first mismatch!)
    for n in range(N):
        tot = 0
        for rt in active_rts:
            hi = H_int[rt]
            if rt == 0:
                tot += hi[n] * D_e
            else:
                ei = E_int[rt]
                s = 0
                for k in range(n + 1):
                    s += ei[k] * hi[n - k]
                tot += s
        if tot != 0:
            return False
    return True


def _verify_exact_winner(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r: int, dx: int, homog: bool, N: int):
    nc = (r + 1) * len(scales) * len(exp_rates_lhs) * (dx + 1) + (0 if homog else len(exp_rates_rhs) * (dx + 1))
    fe = nc + 4
    if N - fe < MIN_HELD_OUT:
        return None

    p_chk = 1000000787  # verified prime
    cols_chk, _, _ = _build_cols_mod_p(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N, p_chk)

    mod_M = 1
    acc_vecs = None
    piv0 = None
    j0_idx = j1_idx = None
    for p in _CRT_PRIMES:
        cols_p, j0_p, j1_p = _build_cols_mod_p(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, fe, p)
        if j0_idx is None:
            j0_idx, j1_idx = j0_p, j1_p
        pivs, basis = _rref_nullspace_mod_p(cols_p, nc, fe, p)
        if not basis:
            return None
        if piv0 is None:
            piv0 = pivs
            acc_vecs = [list(v) for v in basis]
            mod_M = p
        else:
            if pivs != piv0:
                continue
            inv_M = pow(mod_M % p, p - 2, p)
            for bi in range(len(acc_vecs)):
                av = acc_vecs[bi]
                bv = basis[bi]
                for ci in range(nc):
                    k = ((bv[ci] - av[ci]) * inv_M) % p
                    av[ci] = av[ci] + mod_M * k
            mod_M *= p

        for v_crt in acc_vecs:
            v_qq = [_rat_recon(x, mod_M) for x in v_crt]
            if any(x is None for x in v_qq):
                continue
            if not (any(v_qq[i] != 0 for i in j0_idx) and any(v_qq[i] != 0 for i in j1_idx)):
                continue
            v_chk = [_mod_p(x, p_chk) for x in v_qq]
            if not all(sum(v_chk[ci] * cols_chk[ci][n] for ci in range(nc)) % p_chk == 0 for n in range(N)):
                continue
            if _exact_verify_grouped(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N, v_qq):
                return N - fe

    return None


def _extract_q_bases(w: str, prof):
    q_bases = set(prof.q_bases)
    if "S_1/2" in w or "Jq_1/2" in w:
        q_bases.add(Fraction(1, 2))
    if "S_1/3" in w or "Jq_1/3" in w:
        q_bases.add(Fraction(1, 3))
    if "S_2/3" in w:
        q_bases.add(Fraction(2, 3))
    if "S_2)" in w or "S_2;" in w or "S_2(" in w:
        q_bases.add(Fraction(2, 1))
    if "S_3)" in w or "S_3;" in w or "S_3(" in w:
        q_bases.add(Fraction(3, 1))
    return sorted(q_bases)


def _check_box_mod_p(base_mod_cache, exp_mod, unit_mod, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE):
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
    if not homog:
        for rt in exp_rates_rhs:
            bvec = exp_mod[rt] if rt != 0 else unit_mod
            for k in range(dx + 1):
                rhs_cols_p.append(_shift_mod(bvec, k, N_USE))
    cols_p = lhs_cols_p + rhs_cols_p
    nc = len(cols_p)
    fe = nc + 4
    if N_USE - fe < MIN_HELD_OUT:
        return None
    _, basis = _rref_nullspace_mod_p(cols_p, nc, fe, P1)
    for vec in basis:
        if not (any(vec[i] != 0 for i in j0_idx) and any(vec[i] != 0 for i in j1_idx)):
            continue
        if all(sum(vec[ci] * cols_p[ci][n] for ci in range(nc)) % P1 == 0 for n in range(fe, N_USE)):
            return nc
    return None


def _search_family(c, ds_mod, unit_mod, scale_families, exp_rates_lhs, exp_rates_rhs,
                   r_hi, dx_hi, homog, N_USE, exp_tag, prof):
    exp_mod = {}
    for rt in set(exp_rates_lhs + exp_rates_rhs):
        if rt != 0:
            exp_mod[rt] = _exp_mod(rt, N_USE, P1)

    all_scales = set()
    for _, scs in scale_families:
        all_scales.update(scs)
    base_mod_cache = {}
    for i in range(r_hi + 1):
        for sc in all_scales:
            d_sc = _dilate_mod(ds_mod[i], _mod_p(sc, P1), N_USE, P1) if sc != 1 else ds_mod[i]
            for rt in exp_rates_lhs:
                base_mod_cache[(i, sc, rt)] = _mul_mod(exp_mod[rt], d_sc, N_USE, P1) if rt != 0 else d_sc

    max_nc = N_USE - MIN_HELD_OUT - 4
    saw_capped = False

    for s_label, scales in scale_families:
        fitting = []
        for r in range(0, r_hi + 1):
            for dx in range(0, dx_hi + 1):
                est_cols = (r + 1) * len(scales) * len(exp_rates_lhs) * (dx + 1) + (
                    0 if homog else len(exp_rates_rhs) * (dx + 1)
                )
                if est_cols <= max_nc:
                    fitting.append((est_cols, r, dx))
                else:
                    saw_capped = True
        if not fitting:
            continue

        pareto = []
        for est_cols, r, dx in fitting:
            if not any((r2 >= r and dx2 >= dx and (r2 > r or dx2 > dx)) for _, r2, dx2 in fitting):
                pareto.append((est_cols, r, dx))
        pareto.sort(key=lambda t: t[0])

        hit_boxes = []
        for _, r_max, dx_max in pareto:
            if _check_box_mod_p(base_mod_cache, exp_mod, unit_mod, scales,
                                exp_rates_lhs, exp_rates_rhs, r_max, dx_max, homog, N_USE) is not None:
                hit_boxes.append((r_max, dx_max))

        if not hit_boxes:
            continue

        sub_cands = [
            (est_cols, r, dx) for est_cols, r, dx in fitting
            if any(r <= rm and dx <= dm for rm, dm in hit_boxes)
        ]
        sub_cands.sort(key=lambda t: (t[0], t[1], t[2]))
        for est_cols, r, dx in sub_cands:
            nc = _check_box_mod_p(base_mod_cache, exp_mod, unit_mod, scales,
                                  exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE)
            if nc is not None:
                val = _verify_exact_winner(c, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE)
                if val is not None:
                    return ("confirmed", [r, s_label, dx, exp_tag], nc, val, saw_capped)

    return ("miss", None, 0, 0, saw_capped)


def _build_scale_families(q_bases, s_hi: int, deep_mode: bool = False):
    scale_families = []
    if len(q_bases) == 1:
        q = q_bases[0]
        for s in range(1, s_hi + 1):
            scale_families.append((s, [q**j for j in range(s + 1)]))
    elif len(q_bases) == 2:
        q1, q2 = q_bases[0], q_bases[1]
        scale_families.append(("2-base(4)", [Fraction(1, 1), q1, q2, q1 * q2]))
        sc6a = sorted(set([Fraction(1, 1), q1, q2, q1 * q1, q1 * q2, q1 * q1 * q2]), reverse=True)
        sc6b = sorted(set([Fraction(1, 1), q1, q2, q2 * q2, q1 * q2, q1 * q2 * q2]), reverse=True)
        sc8 = sorted(set([Fraction(1, 1), q1, q2, q1 * q1, q1 * q2, q2 * q2, q1 * q1 * q2, q1 * q2 * q2]), reverse=True)
        scale_families.append(("2-base(6a)", sc6a))
        if sc6b != sc6a:
            scale_families.append(("2-base(6b)", sc6b))
        scale_families.append(("2-base(8)", sc8))
        if deep_mode:
            sc9 = sorted(set([q1**a * q2**b for a in range(3) for b in range(3)]), reverse=True)
            scale_families.append(("2-base(9)", sc9))
    else:
        q1, q2, q3 = q_bases[0], q_bases[1], q_bases[2]
        sc8 = sorted(set([Fraction(1, 1), q1, q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3]), reverse=True)
        scale_families.append(("3-base(8)", sc8))
    return scale_families


def verify_case_close(rec: dict, deep_mode: bool = False) -> dict:
    w = rec["word"]
    t0 = time.time()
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

    N_USE = _W_N_USE
    q_bases = _extract_q_bases(w, prof)
    is_cantor = "cantor" in w
    seed_rate = Fraction(2, 3) if is_cantor else Fraction(1, 2)
    q_seed = Fraction(1, 3) if is_cantor else Fraction(1, 2)

    if deep_mode:
        r_hi = 9 if prof.is_ogf else max(prof.r + 4, 6)
        dx_hi = 12 if (prof.is_ogf or not is_cantor) else max(prof.dx + 4, 6)
        s_hi = 5 if len(q_bases) == 1 else 4
    else:
        r_hi = min(max(prof.r + 4, 7 if prof.is_ogf else 5), 8)
        dx_hi = min(max(prof.dx + 4, 8 if (prof.is_ogf or not is_cantor) else 5), 10)
        s_hi = min(max(prof.s + 2, 3), 4)

    c_mod = [_mod_p(x, P1) for x in c]
    ds_mod = _derivs_mod(c_mod, r_hi, N_USE, P1)
    unit_mod = [1 if n == 0 else 0 for n in range(N_USE)]
    scale_families = _build_scale_families(q_bases, s_hi, deep_mode=deep_mode)

    attempts = []

    if prof.exp_refined or ("Fix(" in w and ("Jq_1/2" in w or "Jq_1/3" in w)):
        r1 = seed_rate * q_seed
        if is_cantor and len(q_bases) == 1:
            e_a = [Fraction(0, 1), r1, 2 * r1, 3 * r1]
            e_b = [Fraction(0, 1), r1, 3 * r1, 4 * r1]
            e_c = [k * r1 for k in range(5)]
            attempts.append((e_a, [] if prof.is_homog else e_c, prof.is_homog, "ref_2/9_0123", r_hi, dx_hi, None))
            attempts.append((e_b, [] if prof.is_homog else e_c, prof.is_homog, "ref_2/9_0134", r_hi, dx_hi, None))
            attempts.append((e_c, [] if prof.is_homog else e_c, prof.is_homog, "ref_2/9_full5", r_hi, dx_hi, None))
            if prof.is_homog:
                attempts.append((e_c, e_c, False, "ref_2/9_full5+inhomog", r_hi, dx_hi, None))
            r2 = r1 * q_seed
            e_2a = [Fraction(0, 1), r2, 3 * r2, 4 * r2, 9 * r2, 10 * r2, 12 * r2, 13 * r2]
            e_2b = [k * r2 for k in range(10)]
            attempts.append((e_2a, [] if prof.is_homog else e_2a, prof.is_homog, "ref_2/27_sparse", min(r_hi, 3), min(dx_hi, 4), None))
            attempts.append((e_2b, [] if prof.is_homog else e_2b, prof.is_homog, "ref_2/27_full10", min(r_hi, 2), min(dx_hi, 3), None))
        elif (not is_cantor) and len(q_bases) == 1:
            e_lhs4 = [k * r1 for k in range(4)]
            e_rhs6 = [k * r1 for k in range(6)]
            e_lhs5 = [k * r1 for k in range(5)]
            e_rhs7 = [k * r1 for k in range(7)]
            attempts.append((e_lhs4, e_rhs6, False, "ref_1/4_4x6", r_hi, dx_hi, None))
            attempts.append((e_lhs5, e_rhs7, False, "ref_1/4_5x7", r_hi, dx_hi, None))
            r2 = r1 * q_seed
            e_2lhs = [k * r2 for k in range(8)]
            e_2rhs = [k * r2 for k in range(10)]
            attempts.append((e_2lhs, e_2rhs, False, "ref_1/8_8x10", min(r_hi, 2), min(dx_hi, 4), None))
        else:
            p_fix = Fraction(1, 2) if "Jq_1/2" in w else Fraction(1, 3)
            r_1 = seed_rate * p_fix
            e_1 = sorted(set([Fraction(0, 1), r_1, seed_rate, r_1 + seed_rate]))
            attempts.append((e_1, [] if prof.is_homog else e_1, prof.is_homog, f"ref_mb1({r_1})", r_hi, dx_hi, None))
            if prof.is_homog:
                attempts.append((e_1, e_1, False, f"ref_mb1({r_1})+inhomog", r_hi, dx_hi, None))
            r_fine = seed_rate * p_fix * p_fix
            max_k = int((seed_rate + p_fix * seed_rate) / r_fine)
            e_2nd = [r_fine * k for k in range(max_k + 1)]
            sc_6 = sorted(set([Fraction(1, 1), p_fix, q_seed, p_fix * p_fix, p_fix * q_seed, p_fix * p_fix * q_seed]), reverse=True)
            attempts.append((e_2nd, [] if prof.is_homog else e_2nd, prof.is_homog, f"2nd_ref({r_fine})", min(r_hi, 4), min(dx_hi, 4), [("2-base(6)", sc_6)]))
            if prof.is_homog:
                attempts.append((e_2nd, e_2nd, False, f"2nd_ref({r_fine})+inhomog", min(r_hi, 4), min(dx_hi, 4), [("2-base(6)", sc_6)]))
    else:
        e_lhs = [Fraction(0, 1), seed_rate]
        e_rhs = [Fraction(0, 1), seed_rate, 2 * seed_rate]
        attempts.append((e_lhs, [] if prof.is_homog else e_rhs, prof.is_homog, str(prof.de), r_hi, dx_hi, None))
        if prof.is_homog:
            attempts.append((e_lhs, e_rhs, False, f"{prof.de}+inhomog", r_hi, dx_hi, None))
        if deep_mode:
            e_lhs3 = [Fraction(0, 1), seed_rate, 2 * seed_rate]
            e_rhs4 = [Fraction(0, 1), seed_rate, 2 * seed_rate, 3 * seed_rate]
            attempts.append((e_lhs3, [] if prof.is_homog else e_rhs4, prof.is_homog, f"{prof.de}_lhs3", r_hi, dx_hi, None))
            if prof.is_homog:
                attempts.append((e_lhs3, e_rhs4, False, f"{prof.de}_lhs3+inhomog", r_hi, dx_hi, None))

    saw_cap_any = False
    st = "miss"
    obs = None
    nc = 0
    val = 0
    extra_note = None

    for e_lhs, e_rhs, is_h, tag, r_lim, dx_lim, sf_ov in attempts:
        sf = sf_ov if sf_ov is not None else scale_families
        st_i, obs_i, nc_i, val_i, cap_i = _search_family(
            c, ds_mod, unit_mod, sf, e_lhs, e_rhs,
            r_lim, dx_lim, is_h, N_USE, tag, prof
        )
        saw_cap_any = saw_cap_any or cap_i
        if st_i == "confirmed":
            st, obs, nc, val = st_i, obs_i, nc_i, val_i
            extra_note = tag
            break

    dt = round(time.time() - t0, 2)
    base_res = {
        "word": w,
        "depth": rec["depth"],
        "seed": rec["seed"],
        "op_sig": "+".join([x for x in rec["ingredients"] if not x.endswith("_seed")]),
        "pred_class": prof.dd_class(),
        "pred_shape": [prof.r, prof.s, prof.dx, prof.de],
        "N_USE": N_USE,
        "prep": prep,
        "elapsed_s": dt,
        "deep_mode": deep_mode,
    }
    if st == "confirmed":
        r_obs, s_obs, dx_obs, _ = obs
        cancelled = (r_obs < prof.r or (isinstance(s_obs, int) and s_obs < prof.s) or dx_obs < prof.dx)
        base_res.update({
            "status": "confirmed",
            "obs_shape": obs,
            "cols": nc,
            "validated_terms": val,
            "cancellation": cancelled,
            "extra_note": extra_note,
        })
    else:
        base_res.update({
            "status": "still_capped" if saw_cap_any else "counterexample",
            "obs_shape": None,
            "cols": 0,
            "validated_terms": 0,
            "cancellation": False,
            "extra_note": f"checked_up_to(r={r_hi},dx={dx_hi},s={s_hi},N={N_USE})",
        })
    return base_res


def _load_existing_state(close_out: str):
    base_dir = "/workspace/research/emergence-engine"
    with open(f"{base_dir}/bridges_results.jsonl") as f:
        open_frac = [json.loads(l) for l in f if l.strip()]
    open_frac = [r for r in open_frac if r.get("bridge_type") == "open" and r.get("gap") == "G1_fractal"]
    open_set = {r["word"] for r in open_frac}

    confirmed = set()
    flagged = set()
    capped = set()
    sweep_map = {}

    for fn in ["dd_results.jsonl", "dd_extend_results.jsonl", "dd_sweep_results.jsonl"]:
        p = f"{base_dir}/{fn}"
        if not os.path.exists(p):
            continue
        with open(p) as f:
            for l in f:
                if not l.strip():
                    continue
                r = json.loads(l)
                w = r["word"]
                if w not in open_set:
                    continue
                if r.get("confirmed") is True or r.get("status") == "confirmed":
                    confirmed.add(w)
                elif fn == "dd_sweep_results.jsonl":
                    prev = sweep_map.get(w)
                    if prev is None or r.get("N_USE", 0) >= prev.get("N_USE", 0):
                        sweep_map[w] = r

    close_done = {}
    if os.path.exists(close_out):
        with open(close_out) as f:
            for l in f:
                if not l.strip():
                    continue
                r = json.loads(l)
                w = r["word"]
                if w not in open_set:
                    continue
                if r.get("status") == "confirmed":
                    confirmed.add(w)
                prev = close_done.get(w)
                if prev is None or r.get("N_USE", 0) >= prev.get("N_USE", 0):
                    close_done[w] = r

    untested = set()
    for r in open_frac:
        w = r["word"]
        if w in confirmed:
            continue
        if w not in sweep_map:
            untested.add(w)
        elif sweep_map[w].get("status") == "counterexample":
            flagged.add(w)
        else:
            capped.add(w)

    return open_frac, confirmed, flagged, untested, capped, close_done


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=["flagged", "capped_priority", "capped_single_q", "all_open", "words"], required=True)
    ap.add_argument("--n-use", type=int, default=260)
    ap.add_argument("--workers", type=int, default=7)
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--words", nargs="*", default=[])
    ap.add_argument("--out", default="/workspace/research/emergence-engine/dd_close_results.jsonl")
    args = ap.parse_args()

    _self_test_fast_fix()

    n_use = args.n_use
    n_work = n_use + 16
    open_frac, confirmed, flagged, untested, capped, close_done = _load_existing_state(args.out)

    if args.phase == "words":
        wset = set(args.words)
        todo = [r for r in open_frac if r["word"] in wset]
    elif args.phase == "flagged":
        todo = [r for r in open_frac if (r["word"] in flagged or r["word"] in untested) and r["word"] not in confirmed]
        todo.sort(key=lambda r: (r["depth"], r["word"]))
    elif args.phase == "capped_priority":
        cls_order = {"DD_refined_exp": 0, "DD_gamma_gauge": 1, "DD_multi_base": 2}
        todo = []
        for r in open_frac:
            w = r["word"]
            if w in confirmed:
                continue
            prev = close_done.get(w)
            if prev and prev.get("N_USE", 0) >= n_use and (not args.deep or prev.get("deep_mode")):
                continue
            cls = predict_dd(w).dd_class()
            if cls in cls_order:
                todo.append((cls_order[cls], r["depth"], w, r))
        todo.sort(key=lambda t: (t[0], t[1], t[2]))
        todo = [t[3] for t in todo]
    elif args.phase == "capped_single_q":
        todo = []
        for r in open_frac:
            w = r["word"]
            if w in confirmed:
                continue
            prev = close_done.get(w)
            if prev and prev.get("N_USE", 0) >= n_use and (not args.deep or prev.get("deep_mode")):
                continue
            if predict_dd(w).dd_class() == "DD_single_q":
                todo.append(r)
        todo.sort(key=lambda r: (r["depth"], r["word"]))
    else:
        todo = []
        for r in open_frac:
            w = r["word"]
            if w in confirmed:
                continue
            prev = close_done.get(w)
            if prev and prev.get("N_USE", 0) >= n_use and (not args.deep or prev.get("deep_mode")):
                continue
            todo.append(r)
        todo.sort(key=lambda r: (r["depth"], r["word"]))

    print(f"=== DD CLOSE phase={args.phase} N_USE={n_use} deep={args.deep} workers={args.workers} ===", flush=True)
    print(f"confirmed={len(confirmed)}/943 flagged={len(flagged)} untested={len(untested)} capped={len(capped)} todo={len(todo)}", flush=True)
    if not todo:
        print("Nothing to do!", flush=True)
        return

    t_seed = time.time()
    seeds = make_seeds(n_work)
    print(f"Computed make_seeds({n_work}) once in {time.time()-t_seed:.2f}s (fast_fix self-test passed)", flush=True)

    t0 = time.time()
    counts = Counter()
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker, initargs=(n_work, n_use, seeds)) as ex:
        futs = {ex.submit(verify_case_close, rec, args.deep): rec["word"] for rec in todo}
        for i, fut in enumerate(as_completed(futs), 1):
            w = futs[fut]
            try:
                res = fut.result()
            except Exception as e:
                res = {"word": w, "status": "error", "error": str(e), "N_USE": n_use}
            res["phase"] = args.phase
            counts[res["status"]] += 1
            with open(args.out, "a") as out_f:
                out_f.write(json.dumps(res) + "\n")
                out_f.flush()
            tag = f"obs={res.get('obs_shape')} cols={res.get('cols')} val={res.get('validated_terms')}" if res["status"] == "confirmed" else res.get("extra_note", "")
            print(f"  [{i}/{len(todo)}] ({time.time()-t0:.1f}s) {res['status']:14s} | {w} | {tag}", flush=True)

    print(f"=== PHASE {args.phase} DONE in {time.time()-t0:.1f}s: {dict(counts)} ===", flush=True)


if __name__ == "__main__":
    main()
