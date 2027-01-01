#!/usr/bin/env python3
"""Parallel sweep over all untested and previously capped/unconfirmed open fractal series
in bridges_results.jsonl (G1_fractal).

Two-tier escalation:
  Tier 1: N_USE=144 (N_WORK=152), >=20 held-out exact QQ terms, fast mod-p prescreen.
  Tier 2: N_USE=240 (N_WORK=250), >=20 held-out exact QQ terms, for still_capped / flagged cases.

Includes:
  - Inhomogeneous RHS fallback when homogeneous search fails (e.g. J o D on f(0) != 0 seeds).
  - Second-level exponential refinement Q[x, e^{p^2*rho*x}] + 6-scale 2-base for incommensurate Fix(.; Jq_p).
  - Borel r_hi=6 for OGFs with H o J or high predicted r.

Writes only dd_sweep_results.jsonl (incremental, resumable).
"""
import argparse
import json
import os
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

sys.path.insert(0, "/workspace/research/emergence-engine")
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add, FPS
from closure_dd import predict_dd
from bridge_detectors import get_exp, _mul_series, _dilate, _shift_x

MIN_HELD_OUT = 20
P1 = 1000000007

# Worker-local globals initialized per process
_W_N_WORK = 152
_W_N_USE = 144
_W_SEEDS = None
_W_OPS = None
_W_FIX_INNER = None


def _init_worker(n_work: int, n_use: int):
    global _W_N_WORK, _W_N_USE, _W_SEEDS, _W_OPS, _W_FIX_INNER
    _W_N_WORK = n_work
    _W_N_USE = n_use
    _W_SEEDS = make_seeds(n_work)
    _W_OPS = make_atomic_ops()
    _W_FIX_INNER = {
        "J": _W_OPS["J"],
        "J2": _W_OPS["J2"],
        "Mx": _W_OPS["Mx"],
        "Jq_1/2": _W_OPS["Jq_1/2"],
        "Jq_1/3": _W_OPS["Jq_1/3"],
        "J∘S_1/2": lambda g: _W_OPS["J"](_W_OPS["S_1/2"](g)),
        "J∘S_1/3": lambda g: _W_OPS["J"](_W_OPS["S_1/3"](g)),
        "J∘S_2/3": lambda g: _W_OPS["J"](_W_OPS["S_2/3"](g)),
        "J∘S_2": lambda g: _W_OPS["J"](_W_OPS["S_2"](g)),
        "J2∘S_1/2": lambda g: _W_OPS["J2"](_W_OPS["S_1/2"](g)),
        "J2∘S_1/3": lambda g: _W_OPS["J2"](_W_OPS["S_1/3"](g)),
        "Jq_1/2∘S_1/2": lambda g: _W_OPS["Jq_1/2"](_W_OPS["S_1/2"](g)),
        "Jq_1/3∘S_1/3": lambda g: _W_OPS["Jq_1/3"](_W_OPS["S_1/3"](g)),
        "Jq_1/2∘S_1/2^2": lambda g: _W_OPS["Jq_1/2"](_W_OPS["S_1/2"](_W_OPS["S_1/2"](g))),
        "Jq_1/3∘S_1/3^2": lambda g: _W_OPS["Jq_1/3"](_W_OPS["S_1/3"](_W_OPS["S_1/3"](g))),
        "Mx∘S_1/2": lambda g: _W_OPS["Mx"](_W_OPS["S_1/2"](g)),
        "Mx∘S_1/3": lambda g: _W_OPS["Mx"](_W_OPS["S_1/3"](g)),
        "H∘J": lambda g: _W_OPS["H"](_W_OPS["J"](g)),
        "J+J∘S_1/2": lambda g: fps_add(_W_OPS["J"](g), _W_OPS["J"](_W_OPS["S_1/2"](g))),
        "J+J∘S_1/3": lambda g: fps_add(_W_OPS["J"](g), _W_OPS["J"](_W_OPS["S_1/3"](g))),
        "J+Jq_1/2": lambda g: fps_add(_W_OPS["J"](g), _W_OPS["Jq_1/2"](g)),
    }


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
        return op_Fix(eval_word(inner[:split_idx].strip()), _W_FIX_INNER[inner[split_idx + 1:].strip()])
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


from math import isqrt

_CRT_PRIMES = [
    1000000007, 1000000009, 1000000021, 1000000033,
    1000000087, 1000000093, 1000000097, 1000000103,
    1000000123, 1000000181, 1000000207, 1000000223,
    1000000241, 1000000271, 1000000289, 1000000297,
]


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


def _verify_exact_winner(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r: int, dx: int, homog: bool, N: int):
    """Build exact Fraction columns ONCE for the mod-p winning shape, recover exact QQ nullspace
    via multi-modular CRT + Wang rational reconstruction, and verify exact zero residual on ALL N terms
    (fe fit rows + N - fe >= 20 held-out terms)."""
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

    mod_M = 1
    acc_vecs = None
    piv0 = None
    for p in _CRT_PRIMES:
        cols_p = [[(val.numerator % p) * pow(val.denominator % p, p - 2, p) % p for val in col[:fe]] for col in cols]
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
            # Check exact zero residual on ALL N terms (fit + held-out!)
            if all(sum(v_qq[ci] * cols[ci][n] for ci in range(nc)) == 0 for n in range(N)):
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
        if "S_2/3" in w and prof.q_primary != Fraction(2, 3):
            q_bases.add(Fraction(2, 3))
        if "S_2)" in w or "S_2;" in w:
            if prof.q_primary != Fraction(2, 1):
                q_bases.add(Fraction(2, 1))
    return sorted(q_bases), sorted(rates)


def _check_box_mod_p(ds_mod, base_mod_cache, exp_mod, unit_mod, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE):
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
    basis = _nullspace_mod_p(cols_p, nc, fe, P1)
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
            exp_mod[rt] = [_mod_p(x, P1) for x in get_exp(rt, N_USE)]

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

    # Build Pareto-maximal fitting (r, dx) boxes for each scale family to prune immediately!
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
                    if (r <= prof.r + 2 and dx <= prof.dx + 2) or prof.is_ogf:
                        saw_capped = True
        if not fitting:
            continue

        # Pareto frontier of maximal (r, dx) in fitting
        pareto = []
        for est_cols, r, dx in fitting:
            if not any((r2 >= r and dx2 >= dx and (r2 > r or dx2 > dx)) for _, r2, dx2 in fitting):
                pareto.append((est_cols, r, dx))
        pareto.sort(key=lambda t: t[0])

        # Check if ANY Pareto-maximal box has a valid mod-p witness
        hit_boxes = []
        for _, r_max, dx_max in pareto:
            if _check_box_mod_p(ds_mod, base_mod_cache, exp_mod, unit_mod, scales,
                                exp_rates_lhs, exp_rates_rhs, r_max, dx_max, homog, N_USE) is not None:
                hit_boxes.append((r_max, dx_max))

        if not hit_boxes:
            continue

        # Shrink to minimal (est_cols, r, dx) among boxes dominated by a hit Pareto box!
        sub_cands = [
            (est_cols, r, dx) for est_cols, r, dx in fitting
            if any(r <= rm and dx <= dm for rm, dm in hit_boxes)
        ]
        sub_cands.sort(key=lambda t: (t[0], t[1], t[2]))
        for est_cols, r, dx in sub_cands:
            nc = _check_box_mod_p(ds_mod, base_mod_cache, exp_mod, unit_mod, scales,
                                  exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE)
            if nc is not None:
                val = _verify_exact_winner(c, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N_USE)
                if val is not None:
                    return ("confirmed", [r, s_label, dx, exp_tag], nc, val, saw_capped)

    return ("miss", None, 0, 0, saw_capped)

def verify_case(rec: dict) -> dict:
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
    q_bases, rates = _extract_extra_bases_and_rates(w, prof)
    if N_USE >= 200:
        r_hi = min(max(prof.r + 3, 4), 7)
        dx_hi = min(max(prof.dx + 3, 4), 8)
        s_hi = min(max(prof.s + 1, 2), 4)
    else:
        r_hi = min(max(prof.r + 2, 3), 6 if (prof.is_ogf and ("H∘J" in w or prof.r >= 4)) else 5)
        dx_hi = min(max(prof.dx + 2, 3), 6)
        s_hi = min(max(prof.s, 1), 3)

    c_mod = [_mod_p(x, P1) for x in c]
    ds_mod = _derivs_mod(c_mod, r_hi, N_USE, P1)
    unit_mod = [1 if n == 0 else 0 for n in range(N_USE)]

    if prof.exp_refined or len(rates) > 1:
        r_small = min(rates)
        r_main = max(rates)
        if r_small == r_main:
            inv_q = int(Fraction(1, 1) / prof.q_primary)
            r_main = r_small * inv_q
        exp_rates_lhs = [Fraction(0, 1), r_small, r_main, r_small + r_main]
        exp_rates_rhs = list(exp_rates_lhs)
        exp_tag = "refined_exp"
    else:
        exp_rates_lhs = [Fraction(0, 1), prof.exp_rate]
        exp_rates_rhs = [Fraction(0, 1), prof.exp_rate, 2 * prof.exp_rate]
        exp_tag = str(prof.de)

    scale_families = []
    if len(q_bases) == 1:
        q = q_bases[0]
        for s in range(1, s_hi + 1):
            scale_families.append((s, [q**j for j in range(s + 1)]))
    else:
        q1, q2 = q_bases[0], q_bases[1]
        scale_families.append(("2-base(4)", [Fraction(1, 1), q1, q2, q1 * q2]))
        if prof.s >= 3:
            sc_set = sorted(
                set([Fraction(1, 1), q1, q2, q1 * q1, q1 * q2, q2 * q2, q1 * q1 * q2, q1 * q2 * q2]),
                reverse=True,
            )
            scale_families.append(("2-base(8)", sc_set))

    # Pass 1: predicted homogeneity
    st, obs, nc, val, saw_cap = _search_family(
        c, ds_mod, unit_mod, scale_families, exp_rates_lhs,
        [] if prof.is_homog else exp_rates_rhs,
        r_hi, dx_hi, prof.is_homog, N_USE, exp_tag, prof
    )
    extra_note = None

    # Pass 2: inhomogeneous fallback if predicted homogeneous failed
    if st != "confirmed" and prof.is_homog:
        st2, obs2, nc2, val2, saw_cap2 = _search_family(
            c, ds_mod, unit_mod, scale_families, exp_rates_lhs,
            exp_rates_rhs, r_hi, dx_hi, False, N_USE, exp_tag + "+inhomog", prof
        )
        saw_cap = saw_cap or saw_cap2
        if st2 == "confirmed":
            st, obs, nc, val = st2, obs2, nc2, val2
            extra_note = "inhomog_fallback"

    # Pass 3: second-level exponential refinement for incommensurate Fix(.; Jq_p)
    if st != "confirmed" and "Fix(" in w and len(q_bases) >= 2 and ("Jq_1/2" in w or "Jq_1/3" in w):
        p_fix = Fraction(1, 2) if "Jq_1/2" in w else Fraction(1, 3)
        q_seed = prof.q_primary
        r_fine = prof.exp_rate * p_fix * p_fix
        # Multiples of r_fine up to exp_rate + p_fix * exp_rate
        max_k = int((prof.exp_rate + p_fix * prof.exp_rate) / r_fine)
        exp_rates_2nd = [r_fine * k for k in range(max_k + 1)]
        sc_6 = sorted(set([Fraction(1, 1), p_fix, q_seed, p_fix * p_fix, p_fix * q_seed, p_fix * p_fix * q_seed]), reverse=True)
        sf_2nd = [("2-base(6)", sc_6)]
        st3, obs3, nc3, val3, saw_cap3 = _search_family(
            c, ds_mod, unit_mod, sf_2nd, exp_rates_2nd,
            [] if prof.is_homog else exp_rates_2nd,
            min(r_hi, 2), min(dx_hi, 3), prof.is_homog, N_USE, f"2nd_ref({r_fine})", prof
        )
        saw_cap = saw_cap or saw_cap3
        if st3 == "confirmed":
            st, obs, nc, val = st3, obs3, nc3, val3
            extra_note = f"second_level_exp({r_fine})"

    # Pass 4: deeper exponential refinement for S_q^2 inside Fix (e.g. Jq_1/3 o S_1/3^2 -> e^{2x/27})
    if st != "confirmed" and ("S_1/3^2" in w or "S_1/2^2" in w):
        q_sq = Fraction(1, 3) if "S_1/3^2" in w else Fraction(1, 2)
        r_deep = prof.exp_rate * q_sq * q_sq * q_sq if prof.exp_refined else prof.exp_rate * q_sq * q_sq
        # Wait: prof.exp_rate is already refined by 1 power of q if prof.exp_refined
        # e.g. for cantor_egf (2/3), Jq_1/3 sets exp_rate = 2/9; S_1/3^2 needs 2/27 = (2/9)*(1/3)!
        r_base = prof.exp_rate * q_sq if prof.exp_refined else prof.exp_rate * q_sq * q_sq
        exp_rates_deep = [Fraction(0, 1), r_base, r_base * int(Fraction(1,1)/q_sq), r_base * (int(Fraction(1,1)/q_sq)**2)]
        exp_rates_deep = sorted(set(exp_rates_deep + [r_base + r_base * int(Fraction(1,1)/q_sq)]))
        sf_deep = [(3, [q_sq**j for j in range(4)])] if len(q_bases) == 1 else scale_families
        st4, obs4, nc4, val4, saw_cap4 = _search_family(
            c, ds_mod, unit_mod, sf_deep, exp_rates_deep,
            [] if prof.is_homog else exp_rates_deep,
            min(r_hi, 2), min(dx_hi, 3), prof.is_homog, N_USE, f"deep_ref({r_base})", prof
        )
        saw_cap = saw_cap or saw_cap4
        if st4 == "confirmed":
            st, obs, nc, val = st4, obs4, nc4, val4
            extra_note = f"deep_exp({r_base})"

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
            "status": "still_capped" if saw_cap else "counterexample",
            "obs_shape": None,
            "cols": 0,
            "validated_terms": 0,
            "cancellation": False,
            "extra_note": extra_note,
        })
    return base_res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=7)
    ap.add_argument("--tier", type=int, choices=[1, 2], default=1)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--out", default="/workspace/research/emergence-engine/dd_sweep_results.jsonl")
    args = ap.parse_args()

    # Load all 943 open fractals
    with open("/workspace/research/emergence-engine/bridges_results.jsonl") as f:
        open_frac = [
            json.loads(l) for l in f if l.strip()
        ]
    open_frac = [r for r in open_frac if r.get("bridge_type") == "open" and r.get("gap") == "G1_fractal"]

    # Load previously confirmed from dd_results.jsonl and dd_extend_results.jsonl
    prev_confirmed = set()
    for fn in ["dd_results.jsonl", "dd_extend_results.jsonl"]:
        p = f"/workspace/research/emergence-engine/{fn}"
        if os.path.exists(p):
            with open(p) as f:
                for l in f:
                    if not l.strip():
                        continue
                    r = json.loads(l)
                    if r.get("confirmed") is True or r.get("status") == "confirmed":
                        prev_confirmed.add(r["word"])

    # Load already-done from dd_sweep_results.jsonl
    sweep_done = {}
    if os.path.exists(args.out):
        with open(args.out) as f:
            for l in f:
                if not l.strip():
                    continue
                r = json.loads(l)
                w = r["word"]
                # Keep confirmed or higher N_USE
                if w not in sweep_done or r["status"] == "confirmed" or r.get("N_USE", 0) > sweep_done[w].get("N_USE", 0):
                    sweep_done[w] = r

    if args.tier == 1:
        n_work, n_use = 152, 144
        todo = [r for r in open_frac if r["word"] not in prev_confirmed and r["word"] not in sweep_done]
        # Order by depth ascending so fast cases confirm first
        todo.sort(key=lambda r: (r["depth"], r["word"]))
    else:
        n_work, n_use = 256, 240
        todo = [
            r for r in open_frac
            if r["word"] not in prev_confirmed
            and (r["word"] not in sweep_done or (sweep_done[r["word"]]["status"] != "confirmed" and sweep_done[r["word"]].get("N_USE", 0) < 200))
        ]
        todo.sort(key=lambda r: (r["depth"], r["word"]))

    if args.limit > 0:
        todo = todo[:args.limit]

    print(f"=== DD SWEEP TIER {args.tier} (N_USE={n_use}, workers={args.workers}) ===", flush=True)
    print(f"Total open_frac={len(open_frac)}, prev_confirmed={len(prev_confirmed)}, sweep_done={len(sweep_done)}, todo={len(todo)}", flush=True)
    if not todo:
        print("Nothing to do!", flush=True)
        return

    t0 = time.time()
    counts = Counter()
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker, initargs=(n_work, n_use)) as ex:
        futs = {ex.submit(verify_case, rec): rec["word"] for rec in todo}
        for i, fut in enumerate(as_completed(futs), 1):
            w = futs[fut]
            try:
                res = fut.result()
            except Exception as e:
                res = {"word": w, "status": "error", "error": str(e), "N_USE": n_use}
            res["tier"] = args.tier
            counts[res["status"]] += 1
            with open(args.out, "a") as out_f:
                out_f.write(json.dumps(res) + "\n")
                out_f.flush()
            if i % 25 == 0 or i == len(todo):
                print(f"  [{i}/{len(todo)}] ({time.time()-t0:.1f}s) counts={dict(counts)}", flush=True)

    print(f"=== TIER {args.tier} DONE in {time.time()-t0:.1f}s: {dict(counts)} ===", flush=True)


if __name__ == "__main__":
    main()
