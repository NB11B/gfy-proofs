#!/usr/bin/env python3
"""Recompute and SAVE exact equation coefficients for dd_close confirmations.

Series are rebuilt with the plain series_ops operators (op_Fix and the atomic ops),
NOT dd_close.fast_op_Fix.

Method: the ansatz columns are formed modulo several primes; the nullspace on the
fit rows (cols + 4) is lifted by CRT and Wang rational reconstruction to exact
Fractions; a candidate is accepted only if the exact residual vanishes on ALL N
coefficients (checked in exact integer arithmetic after clearing denominators),
with at least 20 held-out coefficients. Output: dd_close_equations.jsonl.

Column order (same as dd_close / dd_sweep):
  LHS: for i in 0..r, for scale in scales, for rate in exp_lhs, for k in 0..dx:
         x^k * exp(rate*x) * (D^i f)(scale * x)
  RHS (inhomogeneous only): for rate in exp_rhs, for k in 0..dx:
         x^k * exp(rate*x)
The equation is  sum_j coeff_j * column_j  =  0.
"""
import json
import sys
import time
from fractions import Fraction
from math import factorial, isqrt, lcm
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "/workspace/research/emergence-engine")
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add

BASE = "/workspace/research/emergence-engine"
N_USE = 260
N_WORK = N_USE + 16
PRIMES = [1000000007, 1000000009, 1000000021, 1000000033, 1000000087, 1000000093,
          1000000097, 1000000103, 1000000123, 1000000181, 1000000207, 1000000223,
          1000000241, 1000000271, 1000000289, 1000000297, 1000000321, 1000000349]

_SEEDS = None
_OPS = None
_FIX = None


def _init():
    global _SEEDS, _OPS, _FIX
    _SEEDS = make_seeds(N_WORK)
    _OPS = make_atomic_ops()
    O = _OPS
    _FIX = {
        "J": O["J"], "J2": O["J2"], "Mx": O["Mx"],
        "Jq_1/2": O["Jq_1/2"], "Jq_1/3": O["Jq_1/3"],
        "J∘S_1/2": lambda g: O["J"](O["S_1/2"](g)),
        "J∘S_1/3": lambda g: O["J"](O["S_1/3"](g)),
        "J∘S_2/3": lambda g: O["J"](O["S_2/3"](g)),
        "J∘S_2": lambda g: O["J"](O["S_2"](g)),
        "J2∘S_1/2": lambda g: O["J2"](O["S_1/2"](g)),
        "J2∘S_1/3": lambda g: O["J2"](O["S_1/3"](g)),
        "Jq_1/2∘S_1/2": lambda g: O["Jq_1/2"](O["S_1/2"](g)),
        "Jq_1/3∘S_1/3": lambda g: O["Jq_1/3"](O["S_1/3"](g)),
        "Jq_1/2∘S_1/2^2": lambda g: O["Jq_1/2"](O["S_1/2"](O["S_1/2"](g))),
        "Jq_1/3∘S_1/3^2": lambda g: O["Jq_1/3"](O["S_1/3"](O["S_1/3"](g))),
        "Mx∘S_1/2": lambda g: O["Mx"](O["S_1/2"](g)),
        "Mx∘S_1/3": lambda g: O["Mx"](O["S_1/3"](g)),
        "H∘J": lambda g: O["H"](O["J"](g)),
        "J+J∘S_1/2": lambda g: fps_add(O["J"](g), O["J"](O["S_1/2"](g))),
        "J+J∘S_1/3": lambda g: fps_add(O["J"](g), O["J"](O["S_1/3"](g))),
        "J+Jq_1/2": lambda g: fps_add(O["J"](g), O["Jq_1/2"](g)),
    }


def eval_word(w):
    if w in _SEEDS:
        return _SEEDS[w]
    if w.startswith("Fix(") and w.endswith(")"):
        inner = w[4:-1]
        depth, split_idx = 0, -1
        for i, ch in enumerate(inner):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ";" and depth == 0:
                split_idx = i
                break
        return op_Fix(eval_word(inner[:split_idx].strip()), _FIX[inner[split_idx + 1:].strip()])
    lp = w.index("(")
    return _OPS[w[:lp]](eval_word(w[lp + 1:-1]))


def gamma_unweight(c, beta):
    out, ratio = [], Fraction(1)
    for n, val in enumerate(c):
        if n > 0:
            ratio = ratio * (beta + n) / n
        out.append(val * ratio)
    return out


def q_bases_of(w, seed):
    qb = {Fraction(1, 3) if "cantor" in seed else Fraction(1, 2)}
    if "S_1/2" in w or "Jq_1/2" in w:
        qb.add(Fraction(1, 2))
    if "S_1/3" in w or "Jq_1/3" in w:
        qb.add(Fraction(1, 3))
    if "S_2/3" in w:
        qb.add(Fraction(2, 3))
    if "S_2)" in w or "S_2;" in w or "S_2(" in w:
        qb.add(Fraction(2))
    return sorted(qb)


def scales_for(label, w, seed):
    qb = q_bases_of(w, seed)
    if isinstance(label, int):
        assert len(qb) == 1, (w, qb)
        return [qb[0] ** j for j in range(label + 1)]
    q1, q2 = qb
    if label == "2-base(4)":
        return [Fraction(1), q1, q2, q1 * q2]
    if label == "2-base(6a)":
        return sorted({Fraction(1), q1, q2, q1 * q1, q1 * q2, q1 * q1 * q2}, reverse=True)
    if label == "2-base(6b)":
        return sorted({Fraction(1), q1, q2, q2 * q2, q1 * q2, q1 * q2 * q2}, reverse=True)
    if label == "2-base(8)":
        return sorted({Fraction(1), q1, q2, q1 * q1, q1 * q2, q2 * q2, q1 * q1 * q2, q1 * q2 * q2}, reverse=True)
    if label == "2-base(6)":
        p_fix = Fraction(1, 2) if "Jq_1/2" in w else Fraction(1, 3)
        q_seed = Fraction(1, 3) if "cantor" in seed else Fraction(1, 2)
        return sorted({Fraction(1), p_fix, q_seed, p_fix * p_fix, p_fix * q_seed, p_fix * p_fix * q_seed}, reverse=True)
    raise ValueError(label)


def exp_rates_for(tag, w, seed, homog_pred):
    cantor = "cantor" in seed
    seed_rate = Fraction(2, 3) if cantor else Fraction(1, 2)
    if tag in ("1", "2"):
        lhs = [Fraction(0), seed_rate]
        rhs = [] if homog_pred else [Fraction(0), seed_rate, 2 * seed_rate]
        return lhs, rhs, homog_pred
    if "+inhomog" in tag:
        raise ValueError(tag)
    r1 = Fraction(2, 9) if cantor else Fraction(1, 4)
    if tag == "ref_2/9_0123":
        lhs = [k * r1 for k in (0, 1, 2, 3)]
    elif tag == "ref_2/9_0134":
        lhs = [k * r1 for k in (0, 1, 3, 4)]
    elif tag == "ref_2/9_full5":
        lhs = [k * r1 for k in range(5)]
    elif tag == "ref_2/27_sparse":
        r2 = Fraction(2, 27)
        lhs = [k * r2 for k in (0, 1, 3, 4, 9, 10, 12, 13)]
    elif tag == "ref_1/4_4x6":
        return [k * r1 for k in range(4)], [k * r1 for k in range(6)], False
    elif tag == "ref_1/4_5x7":
        return [k * r1 for k in range(5)], [k * r1 for k in range(7)], False
    elif tag.startswith("2nd_ref("):
        p_fix = Fraction(1, 2) if "Jq_1/2" in w else Fraction(1, 3)
        r_fine = seed_rate * p_fix * p_fix
        max_k = int((seed_rate + p_fix * seed_rate) / r_fine)
        lhs = [r_fine * k for k in range(max_k + 1)]
    else:
        raise ValueError(tag)
    return lhs, ([] if homog_pred else list(lhs)), homog_pred


def modp(x, p):
    return (x.numerator % p) * pow(x.denominator % p, p - 2, p) % p


def columns_mod(c, scales, lhs, rhs, r, dx, homog, N, p):
    cp = [modp(x, p) for x in c[: N + r + 1]]
    ds = [cp[:N]]
    cur = cp
    for _ in range(r):
        cur = [cur[n + 1] * (n + 1) % p for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    exps = {}
    for rt in set(lhs + rhs):
        if rt == 0:
            continue
        rp = modp(rt, p)
        e = [1] * N
        for n in range(1, N):
            e[n] = e[n - 1] * rp % p * pow(n, p - 2, p) % p
        exps[rt] = e
    cols, desc, j0, j1 = [], [], set(), set()

    def conv(a, b):
        return [sum(a[k] * b[n - k] for k in range(n + 1)) % p for n in range(N)]

    def sh(a, k):
        return a if k == 0 else [0] * k + a[: N - k]

    for i in range(r + 1):
        for s_idx, sc in enumerate(scales):
            if sc != 1:
                scp = modp(sc, p)
                d = []
                pw = 1
                for n in range(N):
                    d.append(ds[i][n] * pw % p)
                    pw = pw * scp % p
            else:
                d = ds[i]
            for rt in lhs:
                b = conv(exps[rt], d) if rt != 0 else d
                for k in range(dx + 1):
                    idx = len(cols)
                    cols.append(sh(b, k))
                    desc.append({"side": "lhs", "deriv": i, "scale": str(sc), "exp_rate": str(rt), "x_power": k})
                    (j0 if s_idx == 0 else j1).add(idx)
    if not homog:
        for rt in rhs:
            b = exps[rt] if rt != 0 else [1] + [0] * (N - 1)
            for k in range(dx + 1):
                cols.append(sh(b, k))
                desc.append({"side": "rhs", "exp_rate": str(rt), "x_power": k})
    return cols, desc, j0, j1


def nullspace_mod(cols, nc, rows, p):
    A = [[cols[j][i] for j in range(nc)] for i in range(rows)]
    piv, row = [], 0
    for col in range(nc):
        pr = -1
        for rr in range(row, rows):
            if A[rr][col]:
                pr = rr
                break
        if pr < 0:
            continue
        A[row], A[pr] = A[pr], A[row]
        inv = pow(A[row][col], p - 2, p)
        A[row] = [v * inv % p for v in A[row]]
        for rr in range(rows):
            if rr != row and A[rr][col]:
                f = A[rr][col]
                Ar, Arow = A[rr], A[row]
                A[rr] = [(Ar[j] - f * Arow[j]) % p for j in range(nc)]
        piv.append(col)
        row += 1
        if row == rows:
            break
    ps = set(piv)
    basis = []
    for fc in range(nc):
        if fc in ps:
            continue
        v = [0] * nc
        v[fc] = 1
        for ri, pc in enumerate(piv):
            v[pc] = (-A[ri][fc]) % p
        basis.append(v)
    return tuple(piv), basis


def rat_recon(a, m):
    bound = isqrt(m // 2)
    r0, r1, t0, t1 = m, a % m, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if t1 == 0 or t1 > bound or (r1 - a * t1) % m != 0:
        return None
    return Fraction(r1, t1)


def exact_residual_zero(c, scales, lhs, rhs, r, dx, homog, N, desc, v):
    """Exact check: sum_j v_j col_j[n] == 0 for all n < N, integer arithmetic."""
    ds = [list(c[:N])]
    cur = list(c[: N + r + 1])
    for _ in range(r):
        cur = [cur[n + 1] * (n + 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    # group coefficients by exp rate: H_rate(x) = sum coef * x^k * dilate(D^i f, scale)
    H = {}
    for d, coef in zip(desc, v):
        if coef == 0:
            continue
        rt = Fraction(d["exp_rate"])
        h = H.setdefault(rt, [Fraction(0)] * N)
        k = d["x_power"]
        if d["side"] == "lhs":
            arr = ds[d["deriv"]]
            sc = Fraction(d["scale"])
            pw = Fraction(1)
            for n in range(k, N):
                h[n] += coef * arr[n - k] * (sc ** (n - k))
        else:
            h[k] += coef
    rates = [rt for rt in H if any(x != 0 for x in H[rt])]
    if not rates:
        return False, "zero vector"
    exps = {}
    for rt in rates:
        if rt != 0:
            e = [Fraction(1)]
            for n in range(1, N):
                e.append(e[-1] * rt / n)
            exps[rt] = e
    D = 1
    for rt in rates:
        for x in H[rt]:
            D = lcm(D, x.denominator)
        for x in exps.get(rt, []):
            D = lcm(D, x.denominator)
    Hi = {rt: [x.numerator * (D // x.denominator) for x in H[rt]] for rt in rates}
    Ei = {rt: [x.numerator * (D // x.denominator) for x in exps[rt]] for rt in exps}
    for n in range(N):
        tot = 0
        for rt in rates:
            if rt == 0:
                tot += Hi[rt][n] * D
            else:
                e, h = Ei[rt], Hi[rt]
                tot += sum(e[k] * h[n - k] for k in range(n + 1))
        if tot != 0:
            return False, f"nonzero residual at n={n}"
    return True, "zero"


def fs(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def recover(rec, group):
    t0 = time.time()
    w = rec["word"]
    r, s_label, dx, tag = rec["obs_shape"]
    fps = eval_word(w)
    c = list(fps.coeffs)
    prep = []
    if fps.beta != 0:
        c = gamma_unweight(c, fps.beta)
        prep.append(f"Gamma_unweight({fps.beta})")
    if "ogf" in rec["seed"]:
        c = [c[n] / factorial(n) for n in range(len(c))]
        prep.append("Borel")
    scales = scales_for(s_label, w, rec["seed"])
    homog_pred = "cantor" in rec["seed"]
    lhs, rhs, homog = exp_rates_for(tag, w, rec["seed"], homog_pred)
    chosen, desc_keep, nc, fe, nullity = None, None, None, None, None
    mod_M, acc, piv0 = 1, None, None
    for p in PRIMES:
        cols, desc, j0, j1 = columns_mod(c, scales, lhs, rhs, r, dx, homog, N_USE, p)
        nc = len(cols)
        fe = nc + 4
        piv, basis = nullspace_mod(cols, nc, fe, p)
        if not basis:
            break
        if piv0 is None:
            piv0, acc, mod_M = piv, [list(v) for v in basis], p
        elif piv == piv0:
            inv = pow(mod_M % p, p - 2, p)
            for bi in range(len(acc)):
                for ci in range(nc):
                    k = (basis[bi][ci] - acc[bi][ci]) * inv % p
                    acc[bi][ci] += mod_M * k
            mod_M *= p
        else:
            continue
        nullity = len(basis)
        for vc in acc:
            vq = [rat_recon(x, mod_M) for x in vc]
            if any(x is None for x in vq):
                continue
            if not (any(vq[i] != 0 for i in j0) and any(vq[i] != 0 for i in j1)):
                continue
            ok, why = exact_residual_zero(c, scales, lhs, rhs, r, dx, homog, N_USE, desc, vq)
            if ok:
                chosen, desc_keep = vq, desc
                break
        if chosen is not None:
            break
    return {
        "word": w, "group": group, "phase": rec["phase"], "seed": rec["seed"],
        "prep": prep, "prep_matches_record": prep == rec["prep"],
        "obs_shape": rec["obs_shape"], "r": r, "scale_label": s_label,
        "scales": [str(s) for s in scales], "dx": dx, "exp_tag": tag,
        "exp_rates_lhs": [str(x) for x in lhs], "exp_rates_rhs": [str(x) for x in rhs],
        "homogeneous": homog, "cols": nc, "recorded_cols": rec["cols"],
        "fit_rows": fe, "N": N_USE, "held_out": (N_USE - fe) if fe else None,
        "nullity_on_fit_rows": nullity,
        "status": "saved" if chosen is not None else "NO_EQUATION",
        "column_order": "lhs: deriv i, scale, exp_rate, x_power; then rhs: exp_rate, x_power",
        "terms": [dict(d, coeff=fs(chosen[j])) for j, d in enumerate(desc_keep)] if chosen is not None else [],
        "elapsed_s": round(time.time() - t0, 1),
    }


def main():
    rows = [json.loads(l) for l in open(f"{BASE}/dd_close_results.jsonl") if l.strip()]
    phase1 = [r for r in rows if r["phase"] == "flagged" and r["status"] == "confirmed"]
    sample_words = [
        "Fix(takagi_egf; Jq_1/2)",
        "Fix(takagi_egf; Jq_1/2∘S_1/2^2)",
        "Fix(Fix(cantor_egf; Jq_1/3); Jq_1/3)",
        "Fix(cantor_ogf; Jq_1/3∘S_1/3)",
        "Fix(Fix(cantor_egf; Jq_1/3); J)",
        "Fix(cantor_ogf; Jq_1/2)",
        "Jq_1/2(Jq_1/3(J(cantor_ogf)))",
        "Fix(takagi_ogf; J∘S_2)",
        "J2(J2(cantor_ogf))",
        "Fix(takagi_egf; J2∘S_1/2)",
    ]
    byw = {r["word"]: r for r in rows}
    targets = [(r, "phase1") for r in phase1] + [(byw[w], "sample") for w in sample_words]
    out = f"{BASE}/dd_close_equations.jsonl"
    open(out, "w").close()
    done = []
    with ProcessPoolExecutor(max_workers=7, initializer=_init) as ex:
        futs = {ex.submit(recover, rec, g): rec["word"] for rec, g in targets}
        for fut in as_completed(futs):
            res = fut.result()
            done.append(res)
            with open(out, "a") as f:
                f.write(json.dumps(res, ensure_ascii=False) + "\n")
            print(res["group"], res["status"], res["word"], "cols", res["cols"], "rec", res["recorded_cols"],
                  "held", res["held_out"], "nullity", res["nullity_on_fit_rows"], "t", res["elapsed_s"], flush=True)
    print("done", len(done), "saved", sum(1 for d in done if d["status"] == "saved"), flush=True)


if __name__ == "__main__":
    main()
