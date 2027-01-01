#!/usr/bin/env python3
"""Fast exact modular/CRT + bivariate evaluation-interpolation Cramer nullspace
and mixed (D^m S_q^n) Ore elimination for the last 6 open fractal words."""
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe

x = oe.x

CRT_PRIMES = [
    1000000007, 1000000009, 1000000021, 1000000033,
    1000000087, 1000000093, 1000000097, 1000000103,
    1000000123, 1000000181, 1000000207, 1000000223,
    1000000241, 1000000271, 1000000289, 1000000297,
    1000000321, 1000000349, 1000000363, 1000000403,
    1000000409, 1000000411, 1000000427, 1000000433,
    1000000439, 1000000447, 1000000453, 1000000459,
    1000000483, 1000000513, 1000000531, 1000000579,
]


def _rref_and_left_null_mod(mat, p):
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        row_r = A[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    return r, piv_cols


def _cramer_nullvec_mod(sub_mat, p):
    k = len(sub_mat[0])
    assert len(sub_mat) == k + 1
    A = [[sub_mat[j][i] % p for j in range(k)] + [(-sub_mat[k][i]) % p] for i in range(k)]
    det = 1
    for c in range(k):
        piv = -1
        for i in range(c, k):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return None
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = (-det) % p
        pv = A[c][c]
        det = (det * pv) % p
        inv = pow(pv, -1, p)
        row_c = A[c]
        for j in range(c, k + 1):
            row_c[j] = (row_c[j] * inv) % p
        for i in range(k):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, k + 1):
                    row_i[j] = (row_i[j] - f * row_c[j]) % p
    v = [(A[j][k] * det) % p for j in range(k)] + [det % p]
    return v


def _poly_to_dict(expr, x_sym, E_sym):
    expr = sp.expand(expr)
    if expr == 0:
        return {}
    p = sp.Poly(expr, x_sym, E_sym, domain="QQ")
    out = {}
    for (dx, dE), coeff in p.terms():
        out[(dx, dE)] = Fraction(int(coeff.p), int(coeff.q))
    return out


def _interp_1d_mod(xs, ys, p):
    n = len(xs)
    dd = ys[:]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * pow((xs[i] - xs[i - j]) % p, -1, p)) % p
    coeffs = [0] * n
    coeffs[0] = dd[n - 1]
    for k in range(n - 2, -1, -1):
        xk = xs[k]
        for i in range(n - 1, 0, -1):
            coeffs[i] = (coeffs[i - 1] - xk * coeffs[i]) % p
        coeffs[0] = (dd[k] - xk * coeffs[0]) % p
    return coeffs


def _check_exact_zero(vec_dicts, mat_int_dicts):
    m = len(mat_int_dicts)
    n = len(mat_int_dicts[0])
    for c in range(n):
        acc = defaultdict(int)
        for r in range(m):
            vr = vec_dicts[r]
            mc = mat_int_dicts[r][c]
            if not vr or not mc:
                continue
            for (dx1, dE1), c1 in vr.items():
                for (dx2, dE2), c2 in mc.items():
                    acc[(dx1 + dx2, dE1 + dE2)] += c1 * c2
        for v in acc.values():
            if v != 0:
                return False
    return True


def modular_left_nullvector(rows, E_sym):
    """Exact left nullvector of rows over Q(x, E) via modular Cramer evaluation-interpolation + CRT.
    100% certified by exact polynomial verification in Z[x, E].
    """
    m = len(rows)
    n = len(rows[0])

    # 1. Clear per-row denominators in Q[x, E] so each row is in Z[x, E]
    row_cds = []
    mat_int = []
    row_deg_x = []
    row_deg_E = []
    for row in rows:
        dens = []
        nums = []
        for v in row:
            num, den = sp.fraction(sp.together(v))
            nums.append(num)
            dens.append(den)
        cd = sp.Integer(1)
        for d in dens:
            if d != 1:
                cd = sp.lcm(cd, d)
        fdicts = []
        int_den = 1
        for num, den in zip(nums, dens):
            expr = sp.expand(num * sp.cancel(cd / den))
            fd = _poly_to_dict(expr, x, E_sym)
            for c in fd.values():
                int_den = lcm(int_den, c.denominator)
            fdicts.append(fd)
        row_cds.append(cd * sp.Integer(int_den))
        idicts = []
        rx, rE = 0, 0
        for fd in fdicts:
            idict = {}
            for (dx, dE), c in fd.items():
                val = int(c * int_den)
                if val != 0:
                    idict[(dx, dE)] = val
                    if dx > rx: rx = dx
                    if dE > rE: rE = dE
            idicts.append(idict)
        mat_int.append(idicts)
        row_deg_x.append(rx)
        row_deg_E.append(rE)

    max_entry_dx = max(row_deg_x) if row_deg_x else 0
    max_entry_dE = max(row_deg_E) if row_deg_E else 0

    # 2. Fast rank check at a random point mod p0
    p0 = CRT_PRIMES[0]
    xv0 = [pow(37, i, p0) for i in range(max_entry_dx + 1)]
    Ev0 = [pow(53, i, p0) for i in range(max_entry_dE + 1)]
    M0 = [[sum((c % p0) * xv0[dx] * Ev0[dE] for (dx, dE), c in mat_int[r][c].items()) % p0 for c in range(n)] for r in range(m)]
    rank, piv_cols = _rref_and_left_null_mod(M0, p0)
    if rank == m:
        return None

    k = rank
    if k == 0:
        vec = [sp.Integer(1)] + [sp.Integer(0)] * (m - 1)
        return [sp.cancel(v * cd_r) for v, cd_r in zip(vec, row_cds)]

    # Pick k linearly independent rows + 1 dependent row on piv_cols
    sub_all = [[M0[r][c] for c in piv_cols] for r in range(m)]
    AT = [[sub_all[r][c] for r in range(m)] for c in range(k)]
    indep_rows = []
    rr = 0
    for col_r in range(m):
        piv = -1
        for i in range(rr, k):
            if AT[i][col_r] != 0:
                piv = i
                break
        if piv == -1:
            continue
        AT[rr], AT[piv] = AT[piv], AT[rr]
        inv = pow(AT[rr][col_r], -1, p0)
        for j in range(col_r, m):
            AT[rr][j] = (AT[rr][j] * inv) % p0
        for i in range(rr + 1, k):
            f = AT[i][col_r]
            if f:
                for j in range(col_r, m):
                    AT[i][j] = (AT[i][j] - f * AT[rr][j]) % p0
        indep_rows.append(col_r)
        rr += 1
        if rr == k:
            break
    dep_row = next(r for r in range(m) if r not in indep_rows)
    sel_rows = indep_rows + [dep_row]

    # Tight degree bounds for Cramer cofactors on sel_rows
    sum_dx = sum(row_deg_x[r] for r in sel_rows)
    sum_dE = sum(row_deg_E[r] for r in sel_rows)
    min_dx = min(row_deg_x[r] for r in sel_rows)
    min_dE = min(row_deg_E[r] for r in sel_rows)
    deg_x_bound = sum_dx - min_dx
    deg_E_bound = sum_dE - min_dE
    nx = deg_x_bound + 1
    nE = deg_E_bound + 1

    sub_tuples = [[list((dx, dE, c) for (dx, dE), c in mat_int[r][c].items()) for c in piv_cols] for r in sel_rows]

    # 3. Multi-modular CRT loop
    M_crt = 1
    crt_polys = [{} for _ in range(k + 1)]
    prev_signed = None

    for p in CRT_PRIMES:
        sub_p = [[[(dx, dE, c % p) for (dx, dE, c) in sub_tuples[i][j] if c % p != 0] for j in range(k)] for i in range(k + 1)]

        E_pts = []
        e_cand = 11
        x_interp_by_E = []
        bad_prime = False
        while len(E_pts) < nE:
            e_cand += 1
            if e_cand > 5000:
                bad_prime = True
                break
            Ev = [pow(e_cand, d, p) for d in range(max_entry_dE + 1)]
            sub_x = []
            for i in range(k + 1):
                row_x = []
                for j in range(k):
                    acc = {}
                    for dx, dE, c in sub_p[i][j]:
                        acc[dx] = (acc.get(dx, 0) + c * Ev[dE]) % p
                    row_x.append([(dx, v) for dx, v in acc.items() if v != 0])
                sub_x.append(row_x)

            xs = []
            vs = [[] for _ in range(k + 1)]
            x_cand = 7
            while len(xs) < nx:
                x_cand += 1
                if x_cand > 5000:
                    break
                xv = [pow(x_cand, d, p) for d in range(max_entry_dx + 1)]
                ev_mat = [[sum(v * xv[dx] for dx, v in sub_x[i][j]) % p for j in range(k)] for i in range(k + 1)]
                nv = _cramer_nullvec_mod(ev_mat, p)
                if nv is None:
                    continue
                xs.append(x_cand)
                for j in range(k + 1):
                    vs[j].append(nv[j])
            if len(xs) < nx:
                continue
            if nx == 1:
                x_coeffs = [[vs[j][0]] for j in range(k + 1)]
            else:
                x_coeffs = [_interp_1d_mod(xs, vs[j], p) for j in range(k + 1)]
            E_pts.append(e_cand)
            x_interp_by_E.append(x_coeffs)

        if bad_prime:
            continue

        mod_polys = [{} for _ in range(k + 1)]
        for j in range(k + 1):
            for dx in range(nx):
                ys = [x_interp_by_E[b][j][dx] for b in range(nE)]
                if not any(ys):
                    continue
                if nE == 1:
                    e_coeffs = [ys[0]]
                else:
                    e_coeffs = _interp_1d_mod(E_pts, ys, p)
                for dE, c in enumerate(e_coeffs):
                    if c != 0:
                        mod_polys[j][(dx, dE)] = c

        if M_crt == 1:
            crt_polys = mod_polys
            M_crt = p
        else:
            inv_M = pow(M_crt % p, -1, p)
            new_M = M_crt * p
            for j in range(k + 1):
                keys = set(crt_polys[j].keys()) | set(mod_polys[j].keys())
                new_d = {}
                for key in keys:
                    a = crt_polys[j].get(key, 0)
                    b = mod_polys[j].get(key, 0)
                    t = ((b - a) * inv_M) % p
                    val = a + M_crt * t
                    if val != 0:
                        new_d[key] = val
                crt_polys[j] = new_d
            M_crt = new_M

        half = M_crt // 2
        signed = []
        for j in range(k + 1):
            sd = {}
            for key, val in crt_polys[j].items():
                sv = val - M_crt if val > half else val
                if sv != 0:
                    sd[key] = sv
            signed.append(sd)

        if prev_signed is not None and signed == prev_signed:
            full_dicts = [{} for _ in range(m)]
            for idx_j, orig_r in enumerate(sel_rows):
                full_dicts[orig_r] = signed[idx_j]
            if _check_exact_zero(full_dicts, mat_int):
                g_int = 0
                for d in full_dicts:
                    for v in d.values():
                        g_int = gcd(g_int, abs(v))
                if g_int > 1:
                    full_dicts = [{k2: v // g_int for k2, v in d.items()} for d in full_dicts]
                vec = []
                for r_idx in range(m):
                    d = full_dicts[r_idx]
                    if not d:
                        vec.append(sp.Integer(0))
                    else:
                        poly = sp.Integer(0)
                        for (dx, dE), cv in d.items():
                            poly += sp.Integer(cv) * (x ** dx) * (E_sym ** dE)
                        vec.append(sp.expand(poly * row_cds[r_idx]))
                # Divide out common polynomial GCD over QQ[x, E] using fast polynomial ring
                gens = [g for g in (x, E_sym) if any(v.has(g) for v in vec)]
                if gens:
                    ring = sp.QQ.poly_ring(*gens)
                    rpolys = [ring.from_sympy(v) for v in vec]
                    g_poly = ring.zero
                    for rp in rpolys:
                        if rp != ring.zero:
                            g_poly = rp if g_poly == ring.zero else ring.gcd(g_poly, rp)
                    if g_poly != ring.zero:
                        rpolys = [rp // g_poly for rp in rpolys]
                    vec = [ring.to_sympy(rp) for rp in rpolys]
                return vec
        prev_signed = signed

    raise RuntimeError("modular_left_nullvector exhausted CRT_PRIMES without stabilizing")


def elim_right_one_minus_Sq_mixed(L: oe.OreOp, R: oe.ExpRat, q: Fraction, weight_q_pow: int = 0):
    """Mixed (D^m S_q^n) left-elimination for (I - q^{weight_q_pow} S_q).
    Caps S_q powers at n <= K (number of q-orbits of scales in L), and increases
    D powers m = 0, 1, ..., until a left nullvector exists!
    """
    base_orbits = sorted({oe._q_orbit_key(a, q)[0] for (_, a) in L.terms})
    K = len(base_orbits)
    r0 = max(i for (i, _) in L.terms)
    E_sym = sp.Symbol("E")

    S_L = [L]
    S_R = [R]
    for _ in range(K):
        S_L.append(S_L[-1].left_mul_S(q))
        S_R.append(S_R[-1].dilate(q))

    all_rts = set()
    for Ln in S_L:
        all_rts |= Ln.rates()
    for Rn in S_R:
        all_rts |= Rn.rates()
    br = oe.base_exp_rate(all_rts)

    ops_list = []
    cur_L = list(S_L)
    cur_R = list(S_R)

    for m in range(K * r0 + 3):
        if m > 0:
            cur_L = [Op.left_mul_D() for Op in cur_L]
            cur_R = [Ro.deriv() for Ro in cur_R]
        for n in range(K + 1):
            ops_list.append((m, n, cur_L[n], cur_R[n]))

        max_r = r0 + m
        n_constraints = K * (max_r + 1)
        if len(ops_list) <= n_constraints:
            continue

        cols = [(i, b) for i in range(max_r + 1) for b in base_orbits]
        rows = []
        for _, _, Op, _ in ops_list:
            row = []
            for (i, base) in cols:
                s = sp.Integer(0)
                for (ii, a), er in Op.terms.items():
                    if ii != i:
                        continue
                    b, k_orb = oe._q_orbit_key(a, q)
                    if b == base:
                        fac = oe.frac_to_sp(q ** (-(i + weight_q_pow) * k_orb))
                        s += fac * er.to_sympy(E_sym, br)
                row.append(sp.cancel(s))
            rows.append(row)

        nv = oe.left_nullvector_sympy(rows, E_sym)
        if nv is not None:
            QL = oe.OreOp()
            QR = oe.ExpRat.zero()
            for idx, qk in enumerate(nv):
                if qk != 0:
                    q_er = oe.ExpRat.from_sympy(qk, E_sym, br)
                    QL = QL + ops_list[idx][2].left_mul_expr(q_er)
                    QR = QR + (q_er * ops_list[idx][3])
            L_tilde_terms = {}
            by_orb = defaultdict(dict)
            for (i, a), er in QL.terms.items():
                b, k_orb = oe._q_orbit_key(a, q)
                by_orb[(i, b)][k_orb] = er
            for (i, b), kmap in by_orb.items():
                kmin, kmax = min(kmap), max(kmap)
                cq = oe.frac_to_sp(q ** (i + weight_q_pow))
                B_prev = oe.ExpRat.zero()
                for k_orb in range(kmin, kmax + 1):
                    Ck = kmap.get(k_orb, oe.ExpRat.zero())
                    Bk = Ck + (B_prev * cq)
                    if k_orb < kmax:
                        if not Bk.is_zero():
                            L_tilde_terms[(i, b * (q ** k_orb))] = Bk
                    else:
                        assert Bk.is_zero(), f"Right division remainder nonzero at k={k_orb}!"
                    B_prev = Bk
            return oe.OreOp(L_tilde_terms), QR

    raise RuntimeError("elim_right_one_minus_Sq_mixed did not find nullvector")


if __name__ == "__main__":
    OUT = "/workspace/research/coefficient-patterns"
    eq_by_word = {}
    for fname in ["open_129_closed_equations.jsonl", "corpus.jsonl"]:
        for l in open(f"{OUT}/{fname}"):
            if l.strip():
                e = json.loads(l)
                eq_by_word[e["word"]] = e

    # Step 2A: Exact reproduction with SAME elimination (just swapping DomainMatrix -> modular_left_nullvector)
    oe.left_nullvector_sympy = modular_left_nullvector
    NEIGHBORS = [
        "Fix(Fix(cantor_egf; Jq_1/2); J)",
        "Fix(Fix(cantor_egf; Jq_1/3); Jq_1/2)",
        "Fix(Fix(cantor_egf; J2); Jq_1/3)",
        "Fix(Fix(takagi_egf; J∘S_1/3); Jq_1/3)",
    ]
    print("=== STEP 2A: EXACT REPRODUCTION OF 4 SOLVED NEIGHBORS (modular_left_nullvector) ===", flush=True)
    for w in NEIGHBORS:
        t0 = time.monotonic()
        pe = oe.predict_equation(w)
        dt = time.monotonic() - t0
        ref = eq_by_word[w]
        p_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in pe["terms"]}
        r_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in ref["terms"] if t["coeff"] != "0"}
        same = (p_map == r_map)
        print(f"  {w:42s} | time={dt:5.2f}s | nz={len(p_map):5d} | EXACT_MATCH={same}", flush=True)
        assert same, f"Mismatch on {w}!"

    # Step 2B: Mixed (D^m S_q^n) elimination benchmark
    print("\n=== STEP 2B: MIXED (D^m S_q^n) ELIMINATION BENCHMARK ===", flush=True)
    oe.elim_right_one_minus_Sq = elim_right_one_minus_Sq_mixed
    for w in ["Fix(cantor_ogf; Jq_1/2)", "Fix(Fix(cantor_egf; J2); Jq_1/3)", "Fix(Fix(takagi_egf; J∘S_1/3); Jq_1/3)"]:
        t0 = time.monotonic()
        pe = oe.predict_equation(w)
        dt = time.monotonic() - t0
        dx = max(t["x_power"] for t in pe["terms"])
        n_sc = len({t["scale"] for t in pe["terms"] if t["side"] == "lhs"})
        print(f"  {w:42s} | time={dt:5.2f}s | r={pe['r']:2d} dx={dx:2d} sc={n_sc:2d} nz={len(pe['terms']):5d}", flush=True)
