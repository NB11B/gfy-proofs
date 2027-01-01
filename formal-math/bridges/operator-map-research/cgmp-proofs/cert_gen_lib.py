#!/usr/bin/env python3
"""Untrusted certificate generator library for check_certs.c.
Wraps ore_engine_v2.py and engine_general.py to record exact operator-level
certificates (Q, L_tilde, B, A, L_next, R_next) at every pushforward step."""
import sys
from collections import defaultdict
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/structure-universality")

import ore_engine_v2 as oe2
from ore_engine_v2 import x, ExpRat, OreOp, frac_to_sp, base_exp_rate, left_nullvector_sympy, _q_orbit_key, _parse_frac
import engine_general as eg
from engine_general import MahlerOreOp, mahler_left_nullvector

ID_DIL = OreOp({(0, Fraction(1)): ExpRat.const(1)})
D_DIL  = OreOp({(1, Fraction(1)): ExpRat.const(1)})
DXD_DIL = OreOp({(2, Fraction(1)): ExpRat.const(x), (1, Fraction(1)): ExpRat.const(1)})
INV_X_DIL = OreOp({(0, Fraction(1)): ExpRat.const(1 / x)})

# ==================== Exact plain-text serializers ====================

def fmt_frac(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"

def fmt_poly(expr) -> str:
    expr = sp.expand(expr)
    if expr == 0:
        return "-1"
    p = sp.Poly(expr, x, domain='QQ')
    deg = p.degree()
    parts = [str(deg)]
    for i in range(deg + 1):
        r = sp.Rational(p.nth(i))
        parts.append(str(r.p) if r.q == 1 else f"{r.p}/{r.q}")
    return " ".join(parts)

def fmt_rat(expr) -> str:
    c = sp.cancel(expr)
    if c == 0:
        return "N -1 D 0 1"
    num, den = sp.fraction(c)
    return f"N {fmt_poly(num)} D {fmt_poly(den)}"

def fmt_er(er: ExpRat) -> str:
    items = [(r, sp.cancel(v)) for r, v in er.terms.items()]
    items = [(r, v) for r, v in items if v != 0]
    items.sort(key=lambda kv: kv[0])
    parts = [str(len(items))]
    for r, v in items:
        parts.append(f"{fmt_frac(r)} {fmt_rat(v)}")
    return " ".join(parts)

def fmt_dil_op(op: OreOp) -> str:
    items = sorted(op.terms.items(), key=lambda kv: (kv[0][0], kv[0][1]))
    parts = [str(len(items))]
    for (i, s), er in items:
        parts.append(f"{i} {fmt_frac(s)} {fmt_er(er)}")
    return " ".join(parts)

def fmt_mah_op(op: MahlerOreOp) -> str:
    items = sorted(op.terms.items(), key=lambda kv: (kv[0][0], kv[0][1]))
    parts = [str(len(items))]
    for (i, m), c in items:
        parts.append(f"{i} {m} {fmt_rat(c)}")
    return " ".join(parts)

def sanitize_token(s: str) -> str:
    return "".join(ch if (ch.isalnum() or ch in "_-./,:+^()[]") else "_" for ch in s.replace(" ", ""))

# ==================== Elimination with explicit Q ====================

def elim_right_D_cert(L: OreOp, R: ExpRat):
    """Return (Q, L_tilde, R_tilde) with Q * L = L_tilde * D and R_tilde = Q(R)."""
    scales0 = sorted({a for (i, a) in L.terms if i == 0})
    if not scales0:
        L_tilde = OreOp({(i - 1, a): c for (i, a), c in L.terms.items()})
        return ID_DIL, L_tilde, R

    L_list = [L]
    R_list = [R]
    E_sym = sp.Symbol("E")
    br = base_exp_rate(L.rates() | R.rates())
    rows = []
    for m in range(len(scales0) + 2):
        if m > 0:
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(R_list[-1].deriv())
        row = [L_list[m].terms.get((0, a), ExpRat.zero()).to_sympy(E_sym, br) for a in scales0]
        rows.append(row)
        if m >= 1:
            nv = left_nullvector_sympy(rows, E_sym)
            if nv is not None:
                Q_terms = {}
                QL = OreOp()
                QR = ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = ExpRat.from_sympy(qk, E_sym, br)
                        Q_terms[(k, Fraction(1))] = q_er
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                assert all(i >= 1 for (i, _) in QL.terms)
                L_tilde = OreOp({(i - 1, a): c for (i, a), c in QL.terms.items()})
                return OreOp(Q_terms), L_tilde, QR
    raise RuntimeError("elim_right_D_cert did not find nullvector")

def elim_right_xD_plus_beta_cert(L: OreOp, R: ExpRat, beta: Fraction):
    """Return (Q, L_tilde, R_tilde) with Q * L = L_tilde * (x D + beta)."""
    sb = frac_to_sp(beta)
    scales = sorted({a for (_, a) in L.terms})
    E_sym = sp.Symbol("E")
    br = base_exp_rate(L.rates() | R.rates())

    def rem_vec(Op: OreOp):
        row = []
        for a in scales:
            s = sp.Integer(0)
            sa = frac_to_sp(a)
            for (i, aa), er in Op.terms.items():
                if aa != a:
                    continue
                rf = sp.Integer(1)
                for j in range(i):
                    rf *= -(sb + j)
                rf = rf / ((sa * x) ** i)
                s += er.to_sympy(E_sym, br) * rf
            row.append(sp.cancel(s))
        return row

    L_list = [L]
    R_list = [R]
    rows = [rem_vec(L)]
    if all(v == 0 for v in rows[0]):
        Q, QL, QR = ID_DIL, L, R
    else:
        QL = None
        Q = None
        for _ in range(1, len(scales) + 2):
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(R_list[-1].deriv())
            rows.append(rem_vec(L_list[-1]))
            nv = left_nullvector_sympy(rows, E_sym)
            if nv is not None:
                Q_terms = {}
                QL = OreOp()
                QR = ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = ExpRat.from_sympy(qk, E_sym, br)
                        Q_terms[(k, Fraction(1))] = q_er
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                Q = OreOp(Q_terms)
                break
        if QL is None:
            raise RuntimeError("elim_right_xD_plus_beta_cert failed")

    out_terms = {}
    by_scale = defaultdict(dict)
    for (i, a), er in QL.terms.items():
        by_scale[a][i] = er
    for a, imap in by_scale.items():
        sa = frac_to_sp(a)
        imax = max(imap)
        cur = dict(imap)
        for k in range(imax - 1, -1, -1):
            top = cur.get(k + 1, ExpRat.zero())
            if not top.is_zero():
                Bk = top * ExpRat.const(1 / (sa * x))
                out_terms[(k, a)] = Bk
                cur[k] = cur.get(k, ExpRat.zero()) - (Bk * (sp.Integer(k) + sb))
        assert cur.get(0, ExpRat.zero()).is_zero()
    return Q, OreOp(out_terms), QR

def elim_right_one_minus_Sq_cert(L: OreOp, R: ExpRat, q: Fraction, weight_q_pow: int = 0):
    """Return (Q, L_tilde, R_tilde) with Q * L = L_tilde * (1 - q^{weight_q_pow} S_q)."""
    orbits = sorted({(i, _q_orbit_key(a, q)[0]) for (i, a) in L.terms})
    L_list = [L]
    R_list = [R]
    E_sym = sp.Symbol("E")
    for M in range(1, len(orbits) + 3):
        L_list.append(L_list[-1].left_mul_S(q))
        R_list.append(R_list[-1].dilate(q))
        all_rts = set()
        for Lm in L_list:
            all_rts |= Lm.rates()
        for Rm in R_list:
            all_rts |= Rm.rates()
        br = base_exp_rate(all_rts)

        rows = []
        for Lm in L_list:
            row = []
            for (i, base) in orbits:
                s = sp.Integer(0)
                for (ii, a), er in Lm.terms.items():
                    if ii != i:
                        continue
                    b, k = _q_orbit_key(a, q)
                    if b == base:
                        fac = frac_to_sp(q ** (-(i + weight_q_pow) * k))
                        s += fac * er.to_sympy(E_sym, br)
                row.append(sp.cancel(s))
            rows.append(row)

        nv = left_nullvector_sympy(rows, E_sym)
        if nv is not None:
            Q_terms = {}
            QL = OreOp()
            QR = ExpRat.zero()
            for n, qn in enumerate(nv):
                if qn != 0:
                    q_er = ExpRat.from_sympy(qn, E_sym, br)
                    Q_terms[(0, q ** n)] = q_er
                    QL = QL + L_list[n].left_mul_expr(q_er)
                    QR = QR + (q_er * R_list[n])
            L_tilde_terms = {}
            by_orb = defaultdict(dict)
            for (i, a), er in QL.terms.items():
                b, k = _q_orbit_key(a, q)
                by_orb[(i, b)][k] = er
            for (i, b), kmap in by_orb.items():
                kmin, kmax = min(kmap), max(kmap)
                cq = frac_to_sp(q ** (i + weight_q_pow))
                B_prev = ExpRat.zero()
                for k in range(kmin, kmax + 1):
                    Ck = kmap.get(k, ExpRat.zero())
                    Bk = Ck + (B_prev * cq)
                    if k < kmax:
                        if not Bk.is_zero():
                            L_tilde_terms[(i, b * (q ** k))] = Bk
                    else:
                        assert Bk.is_zero()
                    B_prev = Bk
            return OreOp(Q_terms), OreOp(L_tilde_terms), QR
    raise RuntimeError("elim_right_one_minus_Sq_cert failed")

def mahler_elim_right_D_cert(L: MahlerOreOp, R):
    """Return (Q, L_tilde, R_tilde) with Q * L = L_tilde * D."""
    k = L.k
    ID_M = MahlerOreOp(k, {(0, 0): sp.Integer(1)})
    ms = sorted({m for (_, m) in L.terms})
    def rem_vec(Op: MahlerOreOp):
        return [sp.cancel(Op.terms.get((0, m), sp.Integer(0))) for m in ms]
    L_list = [L]
    R_list = [sp.cancel(R)]
    rows = [rem_vec(L)]
    if all(v == 0 for v in rows[0]):
        Q, QL, QR = ID_M, L, sp.cancel(R)
    else:
        QL = None
        Q = None
        for _ in range(len(ms) + 2):
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(sp.cancel(sp.diff(R_list[-1], x)))
            rows.append(rem_vec(L_list[-1]))
            nv = mahler_left_nullvector(rows)
            if nv is not None:
                Q_terms = {}
                QL = MahlerOreOp(k)
                QR = sp.Integer(0)
                for j, (qj, Lj, Rj) in enumerate(zip(nv, L_list, R_list)):
                    if qj != 0:
                        Q_terms[(j, 0)] = sp.cancel(qj)
                        QL = QL + Lj.left_mul_expr(qj)
                        QR = sp.cancel(QR + qj * Rj)
                Q = MahlerOreOp(k, Q_terms)
                break
        if QL is None:
            raise RuntimeError("mahler_elim_right_D_cert failed")
    L_tilde = MahlerOreOp(k, {(i - 1, m): c for (i, m), c in QL.terms.items() if i > 0})
    return Q, L_tilde, QR

# ==================== Step executors recording substeps ====================

def step_v2_cert(L: OreOp, R: ExpRat, is_ogf: bool, beta: Fraction, op: str):
    """Execute one step of ore_engine_v2 / engine_general dilation and return
    (L_new, R_new, is_ogf, new_beta, steps_list) where each item in steps_list is
    (label, B, A, Q, L_tilde, L_next, R_next)."""
    steps = []

    def do_right(label, M):
        nonlocal L, R
        L_next = L.compose(M)
        steps.append((label, ID_DIL, M, ID_DIL, L, L_next, R))
        L = L_next

    def do_elim_D(label, post_A=None):
        nonlocal L, R
        Q, L_t, R_n = elim_right_D_cert(L, R)
        A = ID_DIL if post_A is None else post_A
        L_next = L_t if post_A is None else L_t.compose(A)
        steps.append((label, D_DIL, A, Q, L_t, L_next, R_n))
        L, R = L_next, R_n

    def do_elim_Sq(label, q, wpow, post_A=None):
        nonlocal L, R
        B = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-frac_to_sp(q ** wpow))})
        Q, L_t, R_n = elim_right_one_minus_Sq_cert(L, R, q, wpow)
        A = ID_DIL if post_A is None else post_A
        L_next = L_t if post_A is None else L_t.compose(A)
        steps.append((label, B, A, Q, L_t, L_next, R_n))
        L, R = L_next, R_n

    # Dq_q (from engine_general)
    if op.startswith("Dq_"):
        q = _parse_frac(op[3:])
        omq = frac_to_sp(Fraction(1) - q)
        A = OreOp({(0, Fraction(1)): ExpRat.const(omq * x)})
        do_elim_Sq(op, q, 0, A)
        return L, R, is_ogf, beta, steps

    if op in ("J12", "J13") or (beta != 0 and op in ("J", "J2")):
        alpha = {"J12": Fraction(1, 2), "J13": Fraction(1, 3), "J": Fraction(1), "J2": Fraction(2)}[op]
        nb = beta + alpha
        m = int(nb)
        r = nb - m
        for idx in range(m):
            do_right(f"{op}_step{idx}", DXD_DIL if is_ogf else D_DIL)
        return L, R, is_ogf, r, steps

    if op == "H":
        M = OreOp({(1, Fraction(1)): ExpRat.const(x), (0, Fraction(1)): ExpRat.const(frac_to_sp(beta))})
        do_right("H", M)
        return L, R, is_ogf, beta, steps

    if op == "Mx":
        if beta == 0:
            do_right("Mx", D_DIL if is_ogf else INV_X_DIL)
            return L, R, is_ogf, beta, steps
        else:
            b1 = beta + Fraction(1)
            B = OreOp({(1, Fraction(1)): ExpRat.const(x), (0, Fraction(1)): ExpRat.const(frac_to_sp(b1))})
            Q, L_t, R_n = elim_right_xD_plus_beta_cert(L, R, b1)
            A = DXD_DIL if is_ogf else D_DIL
            L_next = L_t.compose(A)
            steps.append(("Mx_beta", B, A, Q, L_t, L_next, R_n))
            return L_next, R_n, is_ogf, beta, steps

    assert beta == 0, f"Unexpected op {op} with beta={beta}"

    if op == "J":
        do_right("J", DXD_DIL if is_ogf else D_DIL)
        return L, R, is_ogf, beta, steps
    if op == "J2":
        if is_ogf:
            do_right("J2_1", DXD_DIL)
            do_right("J2_2", DXD_DIL)
        else:
            do_right("J2", OreOp({(2, Fraction(1)): ExpRat.const(1)}))
        return L, R, is_ogf, beta, steps
    if op.startswith("S_"):
        a = _parse_frac(op[2:])
        Sa = OreOp({(0, a): ExpRat.const(1)})
        L_next = L.left_mul_S(a).right_mul_S(Fraction(1) / a)
        R_next = R.dilate(a)
        steps.append((op, Sa, ID_DIL, Sa, L_next, L_next, R_next))
        return L_next, R_next, is_ogf, beta, steps
    if op.startswith("Jq_"):
        q = _parse_frac(op[3:])
        omq = frac_to_sp(Fraction(1) - q)
        if is_ogf:
            M = OreOp({(1, Fraction(1)): ExpRat.const(1 / omq), (1, q): ExpRat.const(-frac_to_sp(q) / omq)})
        else:
            M = OreOp({(0, Fraction(1)): ExpRat.const(1 / (omq * x)), (0, q): ExpRat.const(-1 / (omq * x))})
        do_right(op, M)
        return L, R, is_ogf, beta, steps
    if op == "D":
        if not is_ogf:
            do_elim_D("D")
        else:
            do_elim_D("D_ogf_1", INV_X_DIL)
            do_elim_D("D_ogf_2")
        return L, R, is_ogf, beta, steps

    if op.startswith("Fix:"):
        A_str = op[4:]
        if not is_ogf:
            if A_str == "Mx":
                do_right(op, OreOp({(0, Fraction(1)): ExpRat.const(1 - x)}))
            elif A_str.startswith("Mx∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_right(op, OreOp({(0, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-x)}))
            elif A_str == "J":
                do_elim_D(op, OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)}))
            elif A_str.startswith("J∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_elim_D(op, OreOp({(1, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)}))
            elif A_str in ("J+J∘S_1/2", "J+J∘S_1/3"):
                a = Fraction(1, 2) if "1/2" in A_str else Fraction(1, 3)
                do_elim_D(op, OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1), (0, a): ExpRat.const(-1)}))
            elif A_str == "J2":
                do_elim_D(f"{op}_1")
                do_elim_D(f"{op}_2", OreOp({(2, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)}))
            elif A_str.startswith("J2∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_elim_D(f"{op}_1")
                do_elim_D(f"{op}_2", OreOp({(2, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)}))
            elif A_str == "H∘J":
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2", DXD_DIL - ID_DIL)
            elif A_str.startswith("Jq_") and "∘" not in A_str:
                q = _parse_frac(A_str[3:])
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(0, Fraction(1)): ExpRat.const(1 - omq * x), (0, q): ExpRat.const(-1)})
                do_elim_Sq(op, q, 0, M)
            elif A_str.startswith("Jq_") and "∘S_" in A_str:
                left, right = A_str.split("∘S_", 1)
                q = _parse_frac(left[3:])
                pw = 1
                if "^" in right:
                    right, e = right.split("^", 1)
                    pw = int(e)
                a = _parse_frac(right) ** pw
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1)}) - OreOp({(0, a): ExpRat.const(omq * x)})
                do_elim_Sq(op, q, 0, M)
            elif A_str == "J+Jq_1/2":
                q = Fraction(1, 2)
                do_elim_D(f"{op}_1")
                M1 = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(sp.Rational(-1, 2))})
                M = M1.compose(D_DIL - ID_DIL) - OreOp({(0, Fraction(1)): ExpRat.const(sp.Rational(1, 2)), (1, Fraction(1)): ExpRat.const(x / 2)})
                do_elim_Sq(f"{op}_2", q, 1, M)
            else:
                raise NotImplementedError(f"EGF Fix {A_str}")
        else:
            if A_str == "Mx":
                do_elim_D(op, D_DIL - ID_DIL)
            elif A_str.startswith("Mx∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_elim_D(op, OreOp({(1, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)}))
            elif A_str == "J":
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2", DXD_DIL - ID_DIL)
            elif A_str.startswith("J∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2", DXD_DIL - OreOp({(0, a): ExpRat.const(1)}))
            elif A_str in ("J+J∘S_1/2", "J+J∘S_1/3"):
                a = Fraction(1, 2) if "1/2" in A_str else Fraction(1, 3)
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2", DXD_DIL - ID_DIL - OreOp({(0, a): ExpRat.const(1)}))
            elif A_str == "J2":
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2")
                do_elim_D(f"{op}_3", INV_X_DIL)
                do_elim_D(f"{op}_4", DXD_DIL.compose(DXD_DIL) - ID_DIL)
            elif A_str.startswith("J2∘S_"):
                a = _parse_frac(A_str.split("_", 1)[1])
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2")
                do_elim_D(f"{op}_3", INV_X_DIL)
                do_elim_D(f"{op}_4", DXD_DIL.compose(DXD_DIL) - OreOp({(0, a): ExpRat.const(1)}))
            elif A_str == "H∘J":
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2", INV_X_DIL)
                XD = OreOp({(1, Fraction(1)): ExpRat.const(x)})
                N_op = D_DIL.compose(XD).compose(XD)
                do_elim_D(f"{op}_3", N_op - ID_DIL)
            elif A_str.startswith("Jq_") and "∘" not in A_str:
                q = _parse_frac(A_str[3:])
                omq = frac_to_sp(Fraction(1) - q)
                do_elim_D(f"{op}_1")
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (1, q): ExpRat.const(-frac_to_sp(q)), (0, Fraction(1)): ExpRat.const(-omq)})
                do_elim_Sq(f"{op}_2", q, 1, M)
            elif A_str.startswith("Jq_") and "∘S_" in A_str:
                left, right = A_str.split("∘S_", 1)
                q = _parse_frac(left[3:])
                pw = 1
                if "^" in right:
                    right, e = right.split("^", 1)
                    pw = int(e)
                a = _parse_frac(right) ** pw
                omq = frac_to_sp(Fraction(1) - q)
                do_elim_D(f"{op}_1")
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (1, q): ExpRat.const(-frac_to_sp(q)), (0, a): ExpRat.const(-omq)})
                do_elim_Sq(f"{op}_2", q, 1, M)
            elif A_str == "J+Jq_1/2":
                q = Fraction(1, 2)
                do_elim_D(f"{op}_1", INV_X_DIL)
                do_elim_D(f"{op}_2")
                M1 = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(sp.Rational(-1, 2))})
                M = M1.compose(DXD_DIL - ID_DIL) - OreOp({(0, Fraction(1)): ExpRat.const(sp.Rational(1, 2)), (1, Fraction(1)): ExpRat.const(x / 2)})
                do_elim_Sq(f"{op}_3", q, 1, M)
            else:
                raise NotImplementedError(f"OGF Fix {A_str}")
        return L, R, is_ogf, beta, steps

    raise NotImplementedError(f"Unsupported op {op}")

def step_mahler_cert(L: MahlerOreOp, R, op: str):
    """Execute one step of Mahler pushforward and return (L_new, R_new, steps_list)."""
    k = L.k
    ID_M = MahlerOreOp(k, {(0, 0): sp.Integer(1)})
    D_M = MahlerOreOp(k, {(1, 0): sp.Integer(1)})
    SIG_M = MahlerOreOp(k, {(0, 1): sp.Integer(1)})
    steps = []

    def do_right(label, M):
        nonlocal L, R
        L_next = L.compose(M)
        steps.append((label, ID_M, M, ID_M, L, L_next, R))
        L = L_next

    def do_elim_D(label, post_A=None):
        nonlocal L, R
        Q, L_t, R_n = mahler_elim_right_D_cert(L, R)
        A = ID_M if post_A is None else post_A
        L_next = L_t if post_A is None else L_t.compose(A)
        steps.append((label, D_M, A, Q, L_t, L_next, R_n))
        L, R = L_next, R_n

    if op == "J":
        do_right("J", D_M)
    elif op == "J2":
        do_right("J2", MahlerOreOp(k, {(2, 0): sp.Integer(1)}))
    elif op == "Mx":
        do_right("Mx", MahlerOreOp(k, {(0, 0): 1 / x}))
    elif op == "H":
        do_right("H", MahlerOreOp(k, {(1, 0): x}))
    elif op == "D":
        do_elim_D("D")
    elif op == "sigma":
        L_t = L.sigma_on_left_commute_right()
        R_n = sp.cancel(R.subs(x, x ** k))
        steps.append(("sigma", SIG_M, ID_M, SIG_M, L_t, L_t, R_n))
        L, R = L_t, R_n
    elif op.startswith("Fix:"):
        A_str = op[4:]
        if A_str == "Mx":
            do_right(op, MahlerOreOp(k, {(0, 0): 1 - x}))
        elif A_str == "J":
            do_elim_D(op, D_M - ID_M)
        elif A_str == "J2":
            do_elim_D(f"{op}_1")
            do_elim_D(f"{op}_2", MahlerOreOp(k, {(2, 0): sp.Integer(1), (0, 0): sp.Integer(-1)}))
        elif A_str == "Mx∘sigma":
            do_right(op, ID_M - SIG_M.left_mul_expr(x))
        elif A_str == "J∘sigma":
            do_elim_D(op, D_M - SIG_M)
        else:
            raise NotImplementedError(f"Mahler Fix {A_str}")
    else:
        raise NotImplementedError(f"Mahler op {op}")
    return L, R, steps

# ==================== Certificate writers ====================

def write_dil_cert(fp, cert_id: str, seed_name: str, L0: OreOp, R0: ExpRat, steps, L_final: OreOp, R_final: ExpRat):
    fp.write(f"CERT {sanitize_token(cert_id)} DILATION {sanitize_token(seed_name)} {len(steps)}\n")
    fp.write(f"  SEED_L {fmt_dil_op(L0)}\n")
    fp.write(f"  SEED_R {fmt_er(R0)}\n")
    for idx, (label, B, A, Q, L_t, L_n, R_n) in enumerate(steps):
        fp.write(f"  STEP {idx} {sanitize_token(label)}\n")
        fp.write(f"    B {fmt_dil_op(B)}\n")
        fp.write(f"    A {fmt_dil_op(A)}\n")
        fp.write(f"    Q {fmt_dil_op(Q)}\n")
        fp.write(f"    L_TILDE {fmt_dil_op(L_t)}\n")
        fp.write(f"    L_NEXT {fmt_dil_op(L_n)}\n")
        fp.write(f"    R_NEXT {fmt_er(R_n)}\n")
        fp.write(f"  END_STEP\n")
    fp.write(f"  FINAL_L {fmt_dil_op(L_final)}\n")
    fp.write(f"  FINAL_R {fmt_er(R_final)}\n")
    fp.write(f"END_CERT\n")

def write_mah_cert(fp, cert_id: str, k: int, seed_name: str, L0: MahlerOreOp, R0, steps, L_final: MahlerOreOp, R_final):
    fp.write(f"CERT {sanitize_token(cert_id)} MAHLER {k} {sanitize_token(seed_name)} {len(steps)}\n")
    fp.write(f"  SEED_L {fmt_mah_op(L0)}\n")
    fp.write(f"  SEED_R {fmt_rat(R0)}\n")
    for idx, (label, B, A, Q, L_t, L_n, R_n) in enumerate(steps):
        fp.write(f"  STEP {idx} {sanitize_token(label)}\n")
        fp.write(f"    B {fmt_mah_op(B)}\n")
        fp.write(f"    A {fmt_mah_op(A)}\n")
        fp.write(f"    Q {fmt_mah_op(Q)}\n")
        fp.write(f"    L_TILDE {fmt_mah_op(L_t)}\n")
        fp.write(f"    L_NEXT {fmt_mah_op(L_n)}\n")
        fp.write(f"    R_NEXT {fmt_rat(R_n)}\n")
        fp.write(f"  END_STEP\n")
    fp.write(f"  FINAL_L {fmt_mah_op(L_final)}\n")
    fp.write(f"  FINAL_R {fmt_rat(R_final)}\n")
    fp.write(f"END_CERT\n")
