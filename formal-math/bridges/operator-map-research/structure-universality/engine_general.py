#!/usr/bin/env python3
"""General exact Ore-algebra pushforward & verification engine.

Supports:
  1. Dilation / q-shift / rho=0 D-finite algebra: Q(x)[e^{rho x}]<D, S_a>
     (wraps/extends ore_engine_v2.py with custom seeds and D_q pushforward).
  2. Mahler algebra: Q(x)<D, sigma_k> with NON-CONSTANT twist D * sigma_k = k * x^{k-1} * sigma_k * D.
  3. Independent exact Fraction power-series verification (no shortcuts, no decimals).
"""
import os
import sys
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial, gcd, lcm
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine_v2 as oe2

x = oe2.x
ExpRat = oe2.ExpRat
OreOp = oe2.OreOp
frac_to_sp = oe2.frac_to_sp


# ============================================================================
# Part 1: Exact Fraction Power-Series Operations (beta = 0, exact over Q)
# ============================================================================

def ps_add(a, b):
    n = min(len(a), len(b))
    return [a[i] + b[i] for i in range(n)]


def ps_sub(a, b):
    n = min(len(a), len(b))
    return [a[i] - b[i] for i in range(n)]


def ps_scale(a, c: Fraction):
    return [v * c for v in a]


def _clear_denoms(a, N):
    """Return (int_list, D) such that a[i] == Fraction(int_list[i], D) for i < N."""
    L = min(N, len(a))
    D = 1
    for i in range(L):
        d = a[i].denominator
        if d != 1:
            D = lcm(D, d)
    ints = [a[i].numerator * (D // a[i].denominator) for i in range(L)]
    return ints, D


def ps_mul(a, b, N=None):
    if N is None:
        N = min(len(a), len(b))
    ai, Da = _clear_denoms(a, N)
    bi, Db = _clear_denoms(b, N)
    out = [0] * N
    for i, av in enumerate(ai):
        if av == 0:
            continue
        lim = min(N - i, len(bi))
        for j in range(lim):
            bv = bi[j]
            if bv != 0:
                out[i + j] += av * bv
    D = Da * Db
    return [Fraction(v, D) for v in out]


def ps_D(a):
    """d/dx of sum a_n x^n -> length len(a)-1 exact."""
    return [a[n + 1] * (n + 1) for n in range(len(a) - 1)]


def ps_J(a):
    """int_0^x f(t) dt -> length len(a)+1 (truncated to len(a))."""
    N = len(a)
    out = [Fraction(0)] * N
    for n in range(N - 1):
        out[n + 1] = a[n] / (n + 1)
    return out


def ps_J2(a):
    return ps_J(ps_J(a))


def ps_Mx(a):
    return [Fraction(0)] + a[:-1]


def ps_H(a):
    if a[0] != 0:
        raise ValueError("H requires f(0) == 0")
    return [Fraction(0)] + [a[n] / n for n in range(1, len(a))]


def ps_Sa(a, s: Fraction):
    out = []
    p = Fraction(1)
    for c in a:
        out.append(c * p)
        p *= s
    return out


def ps_Dq(a, q: Fraction):
    """Jackson q-derivative: (f(x) - f(qx)) / ((1-q)x) = sum [n+1]_q a_{n+1} x^n."""
    N = len(a)
    out = [Fraction(0)] * (N - 1)
    qpow = q  # q^{n+1}
    omq = Fraction(1) - q
    for n in range(N - 1):
        qn = (Fraction(1) - qpow) / omq
        out[n] = a[n + 1] * qn
        qpow *= q
    return out


def ps_Jq(a, q: Fraction):
    """Jackson q-integral: x^n -> (1-q)/(1-q^{n+1}) x^{n+1}."""
    N = len(a)
    out = [Fraction(0)] * N
    qpow = q
    omq = Fraction(1) - q
    for n in range(N - 1):
        if a[n] != 0:
            out[n + 1] = a[n] * omq / (Fraction(1) - qpow)
        qpow *= q
    return out


def ps_sigma_k(a, k: int):
    """Mahler substitution f(x) -> f(x^k)."""
    N = len(a)
    out = [Fraction(0)] * N
    for n, c in enumerate(a):
        idx = n * k
        if idx >= N:
            break
        out[idx] = c
    return out


def ps_fix(f, op_fn):
    """g = f + op_fn(g) = sum_{m>=0} op_fn^m(f) when op_fn strictly raises valuation."""
    N = len(f)
    acc = list(f)
    cur = list(f)
    def val(s):
        for i, v in enumerate(s):
            if v != 0:
                return i
        return len(s)
    prev = val(cur)
    for _ in range(N):
        nxt = op_fn(cur)
        nv = val(nxt)
        if nv >= N:
            break
        if nv <= prev:
            raise ValueError("Fix operator did not strictly raise valuation")
        for i in range(nv, N):
            acc[i] += nxt[i]
        cur = nxt
        prev = nv
    return acc


def apply_word_dilation(f, word):
    """Apply list of op strings to exact Fraction list f."""
    cur = list(f)
    for op in word:
        if op == "D":
            cur = ps_D(cur)
        elif op == "J":
            cur = ps_J(cur)
        elif op == "J2":
            cur = ps_J2(cur)
        elif op == "Mx":
            cur = ps_Mx(cur)
        elif op == "H":
            cur = ps_H(cur)
        elif op.startswith("S_"):
            cur = ps_Sa(cur, oe2._parse_frac(op[2:]))
        elif op.startswith("Dq_"):
            cur = ps_Dq(cur, oe2._parse_frac(op[3:]))
        elif op.startswith("Jq_"):
            cur = ps_Jq(cur, oe2._parse_frac(op[3:]))
        elif op.startswith("Fix:"):
            A = op[4:]
            N = len(cur)
            g = [Fraction(0)] * N
            if A == "Mx":
                g[0] = cur[0]
                for n in range(1, N):
                    g[n] = cur[n] + g[n - 1]
            elif A == "J":
                g[0] = cur[0]
                for n in range(1, N):
                    g[n] = cur[n] + g[n - 1] / n
            elif A == "J2":
                g[0] = cur[0]
                if N > 1:
                    g[1] = cur[1]
                for n in range(2, N):
                    g[n] = cur[n] + g[n - 2] / (n * (n - 1))
            elif A.startswith("Jq_"):
                q = oe2._parse_frac(A[3:])
                omq = Fraction(1) - q
                qpow = q
                g[0] = cur[0]
                for n in range(1, N):
                    g[n] = cur[n] + g[n - 1] * omq / (Fraction(1) - qpow)
                    qpow *= q
            elif A.startswith("Mx∘S_"):
                a = oe2._parse_frac(A.split("_", 1)[1])
                apow = Fraction(1)
                g[0] = cur[0]
                for n in range(1, N):
                    g[n] = cur[n] + g[n - 1] * apow
                    apow *= a
            elif A.startswith("J∘S_"):
                a = oe2._parse_frac(A.split("_", 1)[1])
                apow = Fraction(1)
                g[0] = cur[0]
                for n in range(1, N):
                    g[n] = cur[n] + g[n - 1] * apow / n
                    apow *= a
            else:
                raise NotImplementedError(f"Fix body {A}")
            cur = g
        else:
            raise NotImplementedError(f"Op {op}")
    return cur


# ============================================================================
# Part 2: Pushforward in Q(x)[e^{rho x}]<D, S_a> (with D_q added)
# ============================================================================

def step_dilation_general(L: OreOp, R: ExpRat, op: str):
    """Pushforward (L, R) under op in EGF space (beta = 0)."""
    if op.startswith("Dq_"):
        # g = D_q(f) = (I - S_q) f / ((1-q) x), so ((1-q) x) g = (I - S_q) f.
        # Eliminate (I - S_q) on the right of L: Q L = L_tilde (I - S_q),
        # then L_tilde * ((1-q) x) * g = Q(R).
        q = oe2._parse_frac(op[3:])
        L1, R1 = oe2.elim_right_one_minus_Sq(L, R, q, weight_q_pow=0)
        omq = frac_to_sp(Fraction(1) - q)
        L2 = L1.right_mul_expr(ExpRat.const(omq * x))
        return L2, R1
    # Delegate all other ops to ore_engine_v2.step_operator (is_ogf=False, beta=0)
    L2, R2, _, _ = oe2.apply_step(L, R, False, Fraction(0), op)
    return L2, R2


def pushforward_dilation(L0: OreOp, R0: ExpRat, word):
    L, R = L0, R0
    for op in word:
        L, R = step_dilation_general(L, R, op)
    return L, R


def _poly_to_frac_list(poly_expr, N):
    """Convert a polynomial in x over Q to exact Fraction list of length N."""
    p = sp.Poly(sp.expand(poly_expr), x, domain="QQ")
    out = [Fraction(0)] * N
    for (deg,), coeff in p.terms():
        if 0 <= deg < N:
            out[deg] = Fraction(int(coeff.p), int(coeff.q))
    return out


def _exp_series(rate: Fraction, N: int):
    """Exact coefficients of exp(rate * x) up to x^{N-1}."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * rate / n
    return out


def _exprat_clear_den(er_list):
    """Find common polynomial denominator D(x) in Q[x] for a list of ExpRat."""
    den = sp.Integer(1)
    for er in er_list:
        for expr in er.terms.values():
            _, d = sp.fraction(sp.together(expr))
            den = sp.lcm(den, d)
    return sp.expand(den)


def _exprat_to_series(er: ExpRat, common_den, N: int):
    """Expand common_den * er(x) as exact Fraction power series of length N."""
    out = [Fraction(0)] * N
    for rt, expr in er.terms.items():
        poly = sp.expand(sp.cancel(expr * common_den))
        p_ser = _poly_to_frac_list(poly, N)
        if rt == 0:
            for i in range(N):
                out[i] += p_ser[i]
        else:
            e_ser = _exp_series(rt, N)
            prod = ps_mul(p_ser, e_ser, N)
            for i in range(N):
                out[i] += prod[i]
    return out


def verify_dilation_eq(L: OreOp, R: ExpRat, f_coeffs, N_check: int):
    """Independent exact verification of common_den * (L(f) - R) == 0 on first N_check terms."""
    max_order = max((i for (i, _) in L.terms), default=0)
    assert len(f_coeffs) >= N_check + max_order, (len(f_coeffs), N_check, max_order)
    common_den = _exprat_clear_den(list(L.terms.values()) + [R])
    # Precompute derivatives D^i f
    derivs = [list(f_coeffs[:N_check + max_order])]
    for _ in range(max_order):
        derivs.append(ps_D(derivs[-1]))
    res = [Fraction(0)] * N_check
    for (i, a), er in L.terms.items():
        c_ser = _exprat_to_series(er, common_den, N_check)
        sf = ps_Sa(derivs[i][:N_check], a)
        term = ps_mul(c_ser, sf, N_check)
        for k in range(N_check):
            res[k] += term[k]
    r_ser = _exprat_to_series(R, common_den, N_check)
    for k in range(N_check):
        res[k] -= r_ser[k]
    nonzero = [(k, res[k]) for k in range(N_check) if res[k] != 0]
    return len(nonzero) == 0, nonzero[:5], max_order


# ============================================================================
# Part 3: Mahler Ore Algebra Q(x)<D, sigma_k> (NON-CONSTANT TWIST!)
#   D * sigma_k = k * x^{k-1} * sigma_k * D
# ============================================================================

class MahlerOreOp:
    """Element of Q(x)<D, sigma_k> in normal form:
       sum_{(i, m)} c_{i,m}(x) * sigma_k^m * D^i,  c_{i,m} in Q(x).
    """
    def __init__(self, k: int, terms=None):
        self.k = k
        self.terms = {}
        if terms:
            for key, expr in terms.items():
                e = sp.cancel(expr)
                if e != 0:
                    self.terms[key] = e

    def is_zero(self):
        return len(self.terms) == 0

    def __add__(self, other):
        assert self.k == other.k
        out = dict(self.terms)
        for key, e in other.terms.items():
            v = sp.cancel(out.get(key, sp.Integer(0)) + e)
            if v == 0:
                out.pop(key, None)
            else:
                out[key] = v
        return MahlerOreOp(self.k, out)

    def __sub__(self, other):
        assert self.k == other.k
        out = dict(self.terms)
        for key, e in other.terms.items():
            v = sp.cancel(out.get(key, sp.Integer(0)) - e)
            if v == 0:
                out.pop(key, None)
            else:
                out[key] = v
        return MahlerOreOp(self.k, out)

    def left_mul_expr(self, expr):
        if expr == 0:
            return MahlerOreOp(self.k)
        return MahlerOreOp(self.k, {key: sp.cancel(expr * e) for key, e in self.terms.items()})

    def left_mul_D(self):
        """D * (c(x) sigma^m D^i) = c'(x) sigma^m D^i + c(x) * k^m * x^{k^m - 1} * sigma^m D^{i+1}."""
        out = defaultdict(lambda: sp.Integer(0))
        for (i, m), c in self.terms.items():
            dc = sp.diff(c, x)
            if dc != 0:
                out[(i, m)] += dc
            km = self.k ** m
            twist = sp.Integer(km) * (x ** (km - 1))
            out[(i + 1, m)] += c * twist
        return MahlerOreOp(self.k, out)

    def left_mul_sigma(self, r: int = 1):
        """sigma^r * (c(x) sigma^m D^i) = c(x^{k^r}) sigma^{m+r} D^i."""
        kr = self.k ** r
        out = {}
        for (i, m), c in self.terms.items():
            out[(i, m + r)] = sp.cancel(c.subs(x, x ** kr))
        return MahlerOreOp(self.k, out)

    def right_mul_D(self):
        return MahlerOreOp(self.k, {(i + 1, m): c for (i, m), c in self.terms.items()})

    def right_mul_expr(self, expr):
        """(c(x) sigma^m D^i) * expr(x) = sum_{j=0}^i C(i,j) c(x) expr^{(i-j)}(x^{k^m}) sigma^m D^j."""
        out = defaultdict(lambda: sp.Integer(0))
        max_i = max((i for (i, _) in self.terms), default=0)
        d_exprs = [expr]
        for _ in range(max_i):
            d_exprs.append(sp.cancel(sp.diff(d_exprs[-1], x)))
        for (i, m), c in self.terms.items():
            km = self.k ** m
            for j in range(i + 1):
                de = d_exprs[i - j].subs(x, x ** km)
                out[(j, m)] += c * comb(i, j) * de
        return MahlerOreOp(self.k, out)

    def _Di_sigma_r(self, i: int, r: int):
        """Return MahlerOreOp representing D^i * sigma^r in normal form."""
        op = MahlerOreOp(self.k, {(0, r): sp.Integer(1)})
        for _ in range(i):
            op = op.left_mul_D()
        return op

    def right_mul_sigma(self, r: int = 1):
        """(c(x) sigma^m D^i) * sigma^r = c(x) sigma^m * (D^i sigma^r)."""
        res = MahlerOreOp(self.k)
        for (i, m), c in self.terms.items():
            part = self._Di_sigma_r(i, r).left_mul_sigma(m).left_mul_expr(c)
            res = res + part
        return res

    def compose(self, other):
        """self * other in Q(x)<D, sigma_k>."""
        assert self.k == other.k
        res = MahlerOreOp(self.k)
        for (j, r), b in other.terms.items():
            # self * b(x) * sigma^r * D^j
            part = self.right_mul_expr(b)
            if r > 0:
                part = part.right_mul_sigma(r)
            for _ in range(j):
                part = part.right_mul_D()
            res = res + part
        return res

    def sigma_on_left_commute_right(self):
        """Rewrite sigma * L as L_tilde * sigma using sigma * D = (1/(k x^{k-1})) * D * sigma!
        Returns L_tilde such that sigma * L = L_tilde * sigma."""
        # For each term c(x) sigma^m D^i:
        # sigma * c(x) sigma^m D^i = c(x^k) sigma^m (sigma D^i)
        # And sigma D^i = ((1/(k x^{k-1})) D)^i * sigma.
        # Compute op_Dinv = (1/(k x^{k-1})) * D as MahlerOreOp.
        inv_twist = sp.Rational(1, self.k) / (x ** (self.k - 1))
        res = MahlerOreOp(self.k)
        max_i = max((i for (i, _) in self.terms), default=0)
        # Precompute P_i such that sigma * D^i = P_i * sigma
        P = [MahlerOreOp(self.k, {(0, 0): sp.Integer(1)})]
        for _ in range(max_i):
            # P_{i+1} = P_i * (inv_twist * D) = (P_i.right_mul_expr(inv_twist)).right_mul_D()
            # Wait: sigma * D^{i+1} = (sigma * D^i) * D = P_i * sigma * D = P_i * (inv_twist * D) * sigma!
            P.append(P[-1].right_mul_expr(inv_twist).right_mul_D())
        for (i, m), c in self.terms.items():
            # c(x^k) * sigma^m * P_i
            part = P[i].left_mul_sigma(m).left_mul_expr(sp.cancel(c.subs(x, x ** self.k)))
            res = res + part
        return res


def mahler_left_nullvector(rows):
    M = sp.Matrix(rows)
    ns = M.T.nullspace()
    if not ns:
        return None
    vec = ns[0]
    dens = [sp.fraction(sp.together(v))[1] for v in vec]
    cd = sp.Integer(1)
    for d in dens:
        cd = sp.lcm(cd, d)
    vec = [sp.cancel(v * cd) for v in vec]
    cg = sp.Integer(0)
    for v in vec:
        if v != 0:
            cg = v if cg == 0 else sp.gcd(cg, v)
    if cg != 0:
        vec = [sp.cancel(v / cg) for v in vec]
    return vec


def mahler_elim_right_D(L: MahlerOreOp, R):
    """Find minimal Q = sum_{j=0}^M q_j(x) D^j such that Q * L = L_tilde * D."""
    ms = sorted({m for (_, m) in L.terms})
    def rem_vec(Op: MahlerOreOp):
        return [sp.cancel(Op.terms.get((0, m), sp.Integer(0))) for m in ms]
    L_list = [L]
    R_list = [sp.cancel(R)]
    rows = [rem_vec(L)]
    if all(v == 0 for v in rows[0]):
        QL, QR = L, sp.cancel(R)
    else:
        QL = None
        for _ in range(len(ms) + 2):
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(sp.cancel(sp.diff(R_list[-1], x)))
            rows.append(rem_vec(L_list[-1]))
            nv = mahler_left_nullvector(rows)
            if nv is not None:
                QL = MahlerOreOp(L.k)
                QR = sp.Integer(0)
                for qj, Lj, Rj in zip(nv, L_list, R_list):
                    if qj != 0:
                        QL = QL + Lj.left_mul_expr(qj)
                        QR = sp.cancel(QR + qj * Rj)
                break
        if QL is None:
            raise RuntimeError("mahler_elim_right_D failed")
    # Divide on right by D: shift (i, m) -> (i-1, m)
    L_tilde = MahlerOreOp(L.k, {(i - 1, m): c for (i, m), c in QL.terms.items() if i > 0})
    return L_tilde, QR


def step_mahler(L: MahlerOreOp, R, op: str):
    """Pushforward (L, R) in Q(x)<D, sigma_k>."""
    k = L.k
    ID = MahlerOreOp(k, {(0, 0): sp.Integer(1)})
    D_op = MahlerOreOp(k, {(1, 0): sp.Integer(1)})
    SIG = MahlerOreOp(k, {(0, 1): sp.Integer(1)})
    if op == "J":
        return L.right_mul_D(), R
    if op == "J2":
        return L.right_mul_D().right_mul_D(), R
    if op == "Mx":
        return L.right_mul_expr(1 / x), R
    if op == "H":
        return L.right_mul_expr(x).right_mul_D(), R
    if op == "D":
        return mahler_elim_right_D(L, R)
    if op == "sigma":
        # g = sigma(f) => sigma(L(f)) = L_tilde(sigma(f)) = sigma(R)
        L_tilde = L.sigma_on_left_commute_right()
        R_tilde = sp.cancel(R.subs(x, x ** k))
        return L_tilde, R_tilde
    if op.startswith("Fix:"):
        A = op[4:]
        if A == "Mx":
            return L.right_mul_expr(1 - x), R
        if A == "J":
            L1, R1 = mahler_elim_right_D(L, R)
            return L1.compose(D_op - ID), R1
        if A == "J2":
            L1, R1 = mahler_elim_right_D(L, R)
            L2, R2 = mahler_elim_right_D(L1, R1)
            return L2.compose(D_op.compose(D_op) - ID), R2
        if A == "Mx∘sigma":
            # g = f + x sigma(g) => (1 - x sigma) g = f
            M = ID - SIG.left_mul_expr(x)
            return L.compose(M), R
        if A == "J∘sigma":
            # g = f + J(sigma g) => (D - sigma) g = D f
            L1, R1 = mahler_elim_right_D(L, R)
            return L1.compose(D_op - SIG), R1
        raise NotImplementedError(f"Mahler Fix body {A}")
    raise NotImplementedError(f"Mahler op {op}")


def apply_word_mahler(f, word, k: int = 2):
    cur = list(f)
    for op in word:
        if op == "D":
            cur = ps_D(cur)
        elif op == "J":
            cur = ps_J(cur)
        elif op == "J2":
            cur = ps_J2(cur)
        elif op == "Mx":
            cur = ps_Mx(cur)
        elif op == "H":
            cur = ps_H(cur)
        elif op == "sigma":
            cur = ps_sigma_k(cur, k)
        elif op.startswith("Fix:"):
            A = op[4:]
            if A == "Mx":
                cur = ps_fix(cur, ps_Mx)
            elif A == "J":
                cur = ps_fix(cur, ps_J)
            elif A == "J2":
                cur = ps_fix(cur, ps_J2)
            elif A == "Mx∘sigma":
                cur = ps_fix(cur, lambda s: ps_Mx(ps_sigma_k(s, k)))
            elif A == "J∘sigma":
                cur = ps_fix(cur, lambda s: ps_J(ps_sigma_k(s, k)))
            else:
                raise NotImplementedError(A)
        else:
            raise NotImplementedError(op)
    return cur


def verify_mahler_eq(L: MahlerOreOp, R, f_coeffs, N_check: int):
    """Independent exact verification of common_den * (L(f) - R) == 0 on first N_check terms."""
    max_order = max((i for (i, _) in L.terms), default=0)
    assert len(f_coeffs) >= N_check + max_order
    # Clear denominators across all rational coeffs and R
    cd = sp.Integer(1)
    for expr in list(L.terms.values()) + [R]:
        _, d = sp.fraction(sp.together(expr))
        cd = sp.lcm(cd, d)
    cd = sp.expand(cd)
    derivs = [list(f_coeffs[:N_check + max_order])]
    for _ in range(max_order):
        derivs.append(ps_D(derivs[-1]))
    res = [Fraction(0)] * N_check
    for (i, m), expr in L.terms.items():
        poly = sp.expand(sp.cancel(expr * cd))
        c_ser = _poly_to_frac_list(poly, N_check)
        sf = ps_sigma_k(derivs[i][:N_check], L.k ** m)
        term = ps_mul(c_ser, sf, N_check)
        for idx in range(N_check):
            res[idx] += term[idx]
    r_poly = sp.expand(sp.cancel(R * cd))
    r_ser = _poly_to_frac_list(r_poly, N_check)
    for idx in range(N_check):
        res[idx] -= r_ser[idx]
    nonzero = [(idx, res[idx]) for idx in range(N_check) if res[idx] != 0]
    return len(nonzero) == 0, nonzero[:5], max_order


if __name__ == "__main__":
    # Quick self-test: Thue-Morse (1 - (1-x) sigma_2) f = 0 under D, J, Fix:J, sigma
    N = 120
    tm = [Fraction(0)] * N
    tm[0] = Fraction(1)
    for n in range(1, N):
        # prod_{j>=0} (1 - x^{2^j}): coeff is (-1)^{popcount(n)}
        tm[n] = Fraction(-1 if bin(n).count("1") % 2 == 1 else 1)
    L0 = MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 - x)})
    ok0, nz0, _ = verify_mahler_eq(L0, sp.Integer(0), tm, 100)
    print("Thue-Morse seed ok:", ok0, nz0)
    for w in [["D"], ["J", "D"], ["Fix:J"], ["sigma"], ["Fix:Mx∘sigma"], ["D", "Fix:J"]]:
        L, R = L0, sp.Integer(0)
        for op in w:
            L, R = step_mahler(L, R, op)
        fw = apply_word_mahler(tm, w, 2)
        ok, nz, mo = verify_mahler_eq(L, R, fw, 80)
        print("  word", w, "ok:", ok, "terms:", len(L.terms), "order:", mo, nz)
