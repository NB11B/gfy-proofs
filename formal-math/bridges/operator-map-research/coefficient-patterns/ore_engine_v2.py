#!/usr/bin/env python3
"""Universal exact Ore-algebra pushforward engine for the 943 fractal-series words.

Represents an equation in EGF space (after Gamma-unweighting and Borel transform for OGF seeds):
    L(f) = R,
where:
    L = sum_{(i, a)} C_{i,a}(x, E) * S_a * D^i,   C_{i,a} in Q(x)[E],
    R in Q(x)[E],
with E = exp(base_rate * x), represented as dicts mapping exp_rate (Fraction) -> sympy Expr in x
(rational function of x over Q).

No decimals anywhere; all arithmetic is exact over Q.

v2 (audit fixes; ore_engine.py itself is unchanged):
  1. H at beta = 0 on a series with f(0) != 0 is undefined (series_ops.op_H returns None):
     predict_equation raises UndefinedSeriesError instead of emitting an equation.
  2. _q_orbit_key works for every rational q > 0, q != 1 (e.g. 2/3), and gives consistent
     orbit keys when q = 1/p with p composite (e.g. q = 1/4).
  3. ExpRat.to_sympy / from_sympy round-trip negative exponential rates (powers E^-k).
  4. Precondition checks: Fix requires beta = 0 and an operator A that strictly raises
     valuation; every right-multiplication by x^-1 requires its operand to have valuation >= 1.
  5. Output carries "homogenization_warning" (True when a left multiplier Q annihilated a
     nonzero R, i.e. Q(R) == 0 with R != 0) and "homogenization_events". Not an error.
"""
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from math import factorial, gcd, lcm
import sympy as sp

x = sp.Symbol("x")


def frac_to_sp(f: Fraction):
    return sp.Rational(f.numerator, f.denominator)


class ExpRat:
    """Element of Q(x)[e^{rho * x}]: dict {rate (Fraction): sympy rational expr in x}."""
    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for rt, expr in terms.items():
                e = sp.cancel(expr)
                if e != 0:
                    self.terms[Fraction(rt)] = e

    @staticmethod
    def zero():
        return ExpRat()

    @staticmethod
    def const(val):
        if val == 0:
            return ExpRat()
        return ExpRat({Fraction(0): sp.sympify(val)})

    def is_zero(self):
        return len(self.terms) == 0

    def rates(self):
        return set(self.terms.keys())


    def __add__(self, other):
        out = dict(self.terms)
        for rt, expr in other.terms.items():
            if rt in out:
                v = sp.cancel(out[rt] + expr)
                if v == 0:
                    del out[rt]
                else:
                    out[rt] = v
            else:
                out[rt] = expr
        return ExpRat(out)

    def __sub__(self, other):
        out = dict(self.terms)
        for rt, expr in other.terms.items():
            if rt in out:
                v = sp.cancel(out[rt] - expr)
                if v == 0:
                    del out[rt]
                else:
                    out[rt] = v
            else:
                out[rt] = sp.cancel(-expr)
        return ExpRat(out)

    def __neg__(self):
        return ExpRat({rt: sp.cancel(-e) for rt, e in self.terms.items()})

    def __mul__(self, other):
        if not isinstance(other, ExpRat):
            other = ExpRat.const(other)
        out = defaultdict(lambda: sp.Integer(0))
        for rt1, e1 in self.terms.items():
            for rt2, e2 in other.terms.items():
                out[rt1 + rt2] += e1 * e2
        return ExpRat(out)

    def deriv(self):
        """d/dx of sum c_r(x) e^{r x} = sum (c_r'(x) + r c_r(x)) e^{r x}."""
        out = {}
        for rt, e in self.terms.items():
            de = sp.cancel(sp.diff(e, x) + frac_to_sp(rt) * e)
            if de != 0:
                out[rt] = de
        return ExpRat(out)

    def dilate(self, a: Fraction):
        """S_a(sum c_r(x) e^{r x}) = sum c_r(a x) e^{(a r) x}."""
        sa = frac_to_sp(a)
        out = {}
        for rt, e in self.terms.items():
            ne = sp.cancel(e.subs(x, sa * x))
            if ne != 0:
                out[rt * a] = ne
        return ExpRat(out)

    def to_sympy(self, E_sym, base_rate: Fraction):
        """sum_r c_r(x) e^{r x} -> sum_k c_k(x) E^k with E = e^{base_rate x}, k = r / base_rate in Z.
        Negative rates give negative powers E^-k (Laurent terms); cancel() writes them as 1/E^k."""
        res = sp.Integer(0)
        for rt, e in self.terms.items():
            p = rt / base_rate
            assert p.denominator == 1, (rt, base_rate)
            res += e * (E_sym ** p.numerator)
        return sp.cancel(res)

    @staticmethod
    def from_sympy(expr, E_sym, base_rate: Fraction):
        """Inverse of to_sympy on Laurent polynomials sum_k c_k(x) E^k, k in Z.

        v1 assumed the denominator is free of E, so a negative power such as 1/E came back as
        {0: 1/E}, silently corrupting the representation. Here any power of E in the
        denominator is moved to the numerator by shifting exponents: if den = d(x) * E^s and
        num = sum_k n_k E^k, then expr = sum_k (n_k / d(x)) E^{k-s}, i.e. rate base_rate*(k-s).
        If the denominator contains E in any other way, expr is not a Laurent polynomial in E
        and a ValueError is raised instead of returning a corrupted element."""
        expr = sp.cancel(sp.together(expr))
        num, den = sp.fraction(expr)
        den_poly = sp.Poly(sp.expand(den), E_sym)
        den_terms = den_poly.terms()
        if len(den_terms) != 1:
            raise ValueError(f"from_sympy: denominator is not a monomial in {E_sym}: {den}")
        (s,), den_coeff = den_terms[0]
        num_poly = sp.Poly(sp.expand(num), E_sym)
        out = {}
        for (deg,), coeff in num_poly.terms():
            if coeff == 0:
                continue
            out[base_rate * (deg - s)] = sp.cancel(coeff / den_coeff)
        return ExpRat(out)


class OreOp:
    """Operator L = sum_{(i, a)} C_{i,a} * S_a * D^i, where C_{i,a} is ExpRat."""
    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for (i, a), er in terms.items():
                if not er.is_zero():
                    self.terms[(int(i), Fraction(a))] = er

    def is_zero(self):
        return len(self.terms) == 0

    def __add__(self, other):
        out = dict(self.terms)
        for k, er in other.terms.items():
            if k in out:
                s = out[k] + er
                if s.is_zero():
                    del out[k]
                else:
                    out[k] = s
            else:
                out[k] = er
        return OreOp(out)

    def __sub__(self, other):
        return self + (-other)

    def __neg__(self):
        return OreOp({k: -er for k, er in self.terms.items()})

    def left_mul_expr(self, er: ExpRat):
        if er.is_zero():
            return OreOp()
        return OreOp({k: er * c for k, c in self.terms.items()})

    def left_mul_D(self):
        """D * (C S_a D^i) = C' S_a D^i + a C S_a D^{i+1}."""
        out = defaultdict(ExpRat.zero)
        for (i, a), c in self.terms.items():
            out[(i, a)] = out[(i, a)] + c.deriv()
            out[(i + 1, a)] = out[(i + 1, a)] + (c * frac_to_sp(a))
        return OreOp(out)

    def left_mul_S(self, b: Fraction):
        """S_b * (C S_a D^i) = S_b(C) S_{b*a} D^i."""
        out = defaultdict(ExpRat.zero)
        for (i, a), c in self.terms.items():
            out[(i, b * a)] = out[(i, b * a)] + c.dilate(b)
        return OreOp(out)

    def right_mul_D(self):
        """(C S_a D^i) * D = C S_a D^{i+1}."""
        return OreOp({(i + 1, a): c for (i, a), c in self.terms.items()})

    def right_mul_S(self, b: Fraction):
        """(C S_a D^i) * S_b = b^i C S_{a*b} D^i."""
        out = defaultdict(ExpRat.zero)
        for (i, a), c in self.terms.items():
            out[(i, a * b)] = out[(i, a * b)] + (c * frac_to_sp(b ** i))
        return OreOp(out)

    def right_mul_expr(self, h: ExpRat):
        """(C S_a D^i) * h = sum_{m=0}^i binom(i,m) C * S_a(h^{(m)}) * S_a D^{i-m}."""
        # Precompute derivatives of h up to max_i
        if not self.terms:
            return OreOp()
        max_i = max(i for i, _ in self.terms)
        h_derivs = [h]
        for _ in range(max_i):
            h_derivs.append(h_derivs[-1].deriv())
        out = defaultdict(ExpRat.zero)
        for (i, a), c in self.terms.items():
            for m in range(i + 1):
                bc = sp.binomial(i, m)
                hm_a = h_derivs[m].dilate(a)
                out[(i - m, a)] = out[(i - m, a)] + (c * hm_a * bc)
        return OreOp(out)

    def compose(self, other: "OreOp") -> "OreOp":
        """Compute self * other."""
        res = OreOp()
        for (j, b), d in other.terms.items():
            # self * (d * S_b * D^j) = ((self * d) * S_b) * D^j
            part = self.right_mul_expr(d).right_mul_S(b)
            for _ in range(j):
                part = part.right_mul_D()
            res = res + part
        return res

    def rates(self):
        rts = set()
        for c in self.terms.values():
            rts.update(c.terms.keys())
        return rts


def base_exp_rate(rates):
    nz = [r for r in rates if r != 0]
    if not nz:
        return Fraction(1, 1)
    d_lcm = 1
    for r in nz:
        d_lcm = lcm(d_lcm, r.denominator)
    g_num = 0
    for r in nz:
        g_num = gcd(g_num, int(r * d_lcm))
    return Fraction(g_num, d_lcm)


def left_nullvector_sympy(rows, E_sym):
    """Find a nonzero left nullvector of a list of row-vectors over Q(x, E_sym),
    clearing denominators so entries are polynomials in Q[x, E_sym]."""
    M = sp.Matrix(rows)
    ns = M.T.nullspace()
    if not ns:
        return None
    vec = ns[0]
    # Clear common denominator
    dens = [sp.fraction(sp.together(v))[1] for v in vec]
    common_den = sp.Integer(1)
    for d in dens:
        common_den = sp.lcm(common_den, d)
    vec = [sp.cancel(v * common_den) for v in vec]
    # Divide by common polynomial gcd
    common_g = sp.Integer(0)
    for v in vec:
        if v != 0:
            common_g = v if common_g == 0 else sp.gcd(common_g, v)
    if common_g != 0:
        vec = [sp.cancel(v / common_g) for v in vec]
    return vec



class UndefinedSeriesError(ValueError):
    """The word denotes a series that series_ops leaves undefined (returns None)."""


class PreconditionError(ValueError):
    """A valuation precondition of a pushforward step is violated."""


# Records of elimination steps in which a nonzero R was mapped to Q(R) = 0.
_HOMOG_EVENTS = []


def _note_elimination(step: str, R_before: ExpRat, R_after: ExpRat, eliminated: bool):
    """Flag Q(R) == 0 with R != 0. Only meaningful when a left multiplier Q was applied
    (eliminated=True); if the operator was already right-divisible, Q = 1 and R is unchanged."""
    if eliminated and not R_before.is_zero() and R_after.is_zero():
        _HOMOG_EVENTS.append(step)


def elim_right_xD_plus_beta(L: OreOp, R: ExpRat, beta: Fraction):
    """Find minimal Q = sum_{m=0}^M q_m(x,E) D^m such that Q * L = L_tilde * (x D + beta).
    Uses exact right-remainder: D^i = Q_i*(x D + beta) + (-1)^i (beta)_i / x^i."""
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
                # (-1)^i * (beta)_i / (a*x)^i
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
    # Check if already divisible
    if all(v == 0 for v in rows[0]):
        QL, QR = L, R
        _note_elimination("elim_right_xD_plus_beta", R, QR, False)
    else:
        QL = None
        for m in range(1, len(scales) + 2):
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(R_list[-1].deriv())
            rows.append(rem_vec(L_list[-1]))
            nv = left_nullvector_sympy(rows, E_sym)
            if nv is not None:
                QL = OreOp()
                QR = ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = ExpRat.from_sympy(qk, E_sym, br)
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                break
        if QL is None:
            raise RuntimeError("elim_right_xD_plus_beta did not find nullvector")
        _note_elimination("elim_right_xD_plus_beta", R, QR, True)

    # Right-divide QL by (x D + beta) term-by-term for each scale a:
    # Since (S_a D^k) * (x D + beta) = (a x) S_a D^{k+1} + (k + beta) S_a D^k,
    # match from highest deriv down to 0!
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
                # B_k = top / (a x)
                Bk = top * ExpRat.const(1 / (sa * x))
                out_terms[(k, a)] = Bk
                # Subtract Bk * (k + beta) from cur[k]
                cur[k] = cur.get(k, ExpRat.zero()) - (Bk * (sp.Integer(k) + sb))
        rem0 = cur.get(0, ExpRat.zero())
        assert rem0.is_zero(), f"elim_right_xD_plus_beta nonzero rem for scale {a}"
    return OreOp(out_terms), QR

def elim_right_D(L: OreOp, R: ExpRat):
    """Find minimal Q = sum_{m=0}^M q_m(x,E) D^m such that Q * L = L_tilde * D.
    Returns (L_tilde, Q(R))."""
    scales0 = sorted({a for (i, a) in L.terms if i == 0})
    if not scales0:
        # Already right-divisible by D!
        L_tilde = OreOp({(i - 1, a): c for (i, a), c in L.terms.items()})
        _note_elimination("elim_right_D", R, R, False)
        return L_tilde, R

    # Collect derivatives L_m = D^m * L, R_m = D^m(R)
    L_list = [L]
    R_list = [R]
    # Find base rate across L
    E_sym = sp.Symbol("E")
    br = base_exp_rate(L.rates() | R.rates())

    rows = []
    for m in range(len(scales0) + 2):
        if m > 0:
            L_list.append(L_list[-1].left_mul_D())
            R_list.append(R_list[-1].deriv())
        row = []
        for a in scales0:
            er = L_list[m].terms.get((0, a), ExpRat.zero())
            row.append(er.to_sympy(E_sym, br))
        rows.append(row)
        # Check for nullvector starting at m >= 1
        if m >= 1:
            nv = left_nullvector_sympy(rows, E_sym)
            if nv is not None:
                # Build Q*L and Q(R)
                QL = OreOp()
                QR = ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = ExpRat.from_sympy(qk, E_sym, br)
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                # Verify i=0 terms vanished
                assert all(i >= 1 for (i, _) in QL.terms), f"elim_right_D failed: {list(QL.terms.keys())}"
                L_tilde = OreOp({(i - 1, a): c for (i, a), c in QL.terms.items()})
                _note_elimination("elim_right_D", R, QR, True)
                return L_tilde, QR
    raise RuntimeError("elim_right_D did not find nullvector")


def _prime_exponents(n: int):
    """Prime factorization of a positive integer as {prime: exponent}."""
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def _valuation_vector(a: Fraction):
    """Exponent vector of a > 0 over the primes (numerator positive, denominator negative)."""
    v = _prime_exponents(a.numerator)
    for p, e in _prime_exponents(a.denominator).items():
        v[p] = v.get(p, 0) - e
    return v


def _q_orbit_key(a: Fraction, q: Fraction):
    """Canonical representative (base, k) of the q-orbit of a: a = base * q^k.

    Correctness for every rational q > 0, q != 1, and every rational a > 0.
    Write v(r) for the exponent vector of r in the free abelian group Z^(primes), so
    v(r*s) = v(r) + v(s). Let v(q) = m * w where m = gcd of the entries of v(q) (m >= 1)
    and w is primitive (gcd of its entries is 1). Then q = rho^m with rho = q^(1/m) rational,
    and a' / a is a power of q iff v(a') - v(a) is an integer multiple of m*w.
    Because w is primitive, there is a Z-linear functional phi on Z^(primes) with phi(w) = 1
    (Bezout coefficients of the entries of w, found by the extended Euclidean algorithm).
    Define lam(r) = phi(v(r)); then lam(r * q^j) = lam(r) + m*j.
    Let t = lam(a) mod m, with 0 <= t < m, and k = (lam(a) - t) / m, and base = a * q^(-k).
    Then a = base * q^k and lam(base) = t.
    Invariance: if a' = a * q^j then lam(a') = lam(a) + m*j, so t' = t and
    k' = k + j, hence base' = a' * q^(-k') = a * q^j * q^(-k-j) = base.
    Separation: if base(a) = base(a') then a' / a = q^(k' - k), so a and a' share an orbit.
    Hence (i, base) labels the q-orbit of the scale a exactly, which is what the
    telescoping criterion in elim_right_one_minus_Sq needs: it groups scales a = base * q^k
    by orbit and uses the position k inside the orbit.

    Agreement with v1: for q = 1/p with p prime, m = 1, lam(a) = -v_p(a), t = 0 and
    base is a with all factors p removed, exactly as v1 computed. v1 was wrong for
    q = 1/p with p composite: it only removed factors of p, so e.g. q = 1/4 gave
    key(6) = (6, 0) but key(3/2) = (3/2, 0) although 3/2 = 6 * (1/4), the same orbit.
    Here both give base 3/2. v1 asserted q = 1/p and crashed for q = 2/3.
    """
    a = Fraction(a)
    q = Fraction(q)
    if a <= 0:
        raise ValueError(f"_q_orbit_key: scale a must be positive, got {a}")
    if q <= 0 or q == 1:
        raise ValueError(f"_q_orbit_key: q must be a positive rational different from 1, got {q}")
    vq = _valuation_vector(q)
    m = 0
    for e in vq.values():
        m = gcd(m, abs(e))
    # primitive vector w = v(q)/m and Bezout coefficients with sum c_p * w_p = 1
    w = {p: e // m for p, e in vq.items()}
    coef = {}
    g = 0
    for p in sorted(w):
        wp = w[p]
        if wp == 0:
            continue
        if g == 0:
            g = abs(wp)
            coef[p] = 1 if wp > 0 else -1
            continue
        g2, x, y = _ext_gcd(g, wp)
        # g*x + wp*y = g2
        for pp in coef:
            coef[pp] *= x
        coef[p] = y
        g = g2
    assert g == 1, (q, w)

    def lam(r):
        v = _valuation_vector(r)
        return sum(c * v.get(p, 0) for p, c in coef.items())

    la = lam(a)
    t = la % m
    k = (la - t) // m
    base = a / (q ** k)
    return base, k


def _ext_gcd(a: int, b: int):
    """Return (g, x, y) with g = gcd(a, b) >= 0 and a*x + b*y = g."""
    old_r, r = a, b
    old_s, s_ = 1, 0
    old_t, t_ = 0, 1
    while r != 0:
        qt = old_r // r
        old_r, r = r, old_r - qt * r
        old_s, s_ = s_, old_s - qt * s_
        old_t, t_ = t_, old_t - qt * t_
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def elim_right_one_minus_Sq(L: OreOp, R: ExpRat, q: Fraction, weight_q_pow: int = 0):
    """Find minimal Q = sum_{n=0}^M q_n(x, E) S_q^n such that
       Q * L = L_tilde * (I - q^{weight_q_pow} * S_q).
    Note: (I - S_q) has weight_q_pow=0; (I - q S_q) has weight_q_pow=1 (since D(I-S_q) = (I-q S_q) D).
    Returns (L_tilde, Q(R))."""
    # Condition for P = sum C_{i,a} S_a D^i to be right-divisible by (I - c S_q), where c = q^{weight_q_pow}:
    # Since (S_a D^i)(I - c S_q) = S_a D^i - c q^i S_{a q} D^i,
    # for every (i, orbit_base), sum_k (c q^i)^{-k} C_{i, base * q^k} = 0.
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
                        # factor (q^{i + weight_q_pow})^{-k}
                        fac = frac_to_sp(q ** (-(i + weight_q_pow) * k))
                        s += fac * er.to_sympy(E_sym, br)
                row.append(sp.cancel(s))
            rows.append(row)

        nv = left_nullvector_sympy(rows, E_sym)
        if nv is not None:
            QL = OreOp()
            QR = ExpRat.zero()
            for n, qn in enumerate(nv):
                if qn != 0:
                    q_er = ExpRat.from_sympy(qn, E_sym, br)
                    QL = QL + L_list[n].left_mul_expr(q_er)
                    QR = QR + (q_er * R_list[n])
            # Divide QL on the right by (I - q^{weight_q_pow} S_q)
            L_tilde_terms = {}
            by_orb = defaultdict(dict)
            for (i, a), er in QL.terms.items():
                b, k = _q_orbit_key(a, q)
                by_orb[(i, b)][k] = er
            for (i, b), kmap in by_orb.items():
                kmin, kmax = min(kmap), max(kmap)
                # B_k - c*q^i * B_{k-1} = C_k, with B_{kmin-1} = 0 and B_{kmax} = 0
                cq = frac_to_sp(q ** (i + weight_q_pow))
                B_prev = ExpRat.zero()
                for k in range(kmin, kmax + 1):
                    Ck = kmap.get(k, ExpRat.zero())
                    Bk = Ck + (B_prev * cq)
                    if k < kmax:
                        if not Bk.is_zero():
                            L_tilde_terms[(i, b * (q ** k))] = Bk
                    else:
                        assert Bk.is_zero(), f"Right division remainder nonzero at k={k}!"
                    B_prev = Bk
            _note_elimination("elim_right_one_minus_Sq", R, QR, True)
            return OreOp(L_tilde_terms), QR
    raise RuntimeError("elim_right_one_minus_Sq did not find nullvector")


def seed_eq(seed: str):
    """Return (L, R, is_ogf, beta) for the four fractal seeds."""
    if seed in ("cantor_egf", "cantor_ogf"):
        # (1 - (1 + e^{2x/3})/2 * S_{1/3}) C = 0
        c1 = ExpRat.const(1)
        c2 = ExpRat({Fraction(0): sp.Rational(-1, 2), Fraction(2, 3): sp.Rational(-1, 2)})
        L = OreOp({(0, Fraction(1)): c1, (0, Fraction(1, 3)): c2})
        return L, ExpRat.zero(), ("ogf" in seed), Fraction(0)
    if seed in ("takagi_egf", "takagi_ogf"):
        # (1 - (1 + e^{x/2})/4 * S_{1/2}) T = (1 - e^{x/2})^2 / x^2
        c1 = ExpRat.const(1)
        c2 = ExpRat({Fraction(0): sp.Rational(-1, 4), Fraction(1, 2): sp.Rational(-1, 4)})
        L = OreOp({(0, Fraction(1)): c1, (0, Fraction(1, 2)): c2})
        R = ExpRat({
            Fraction(0): sp.Integer(1) / (x ** 2),
            Fraction(1, 2): sp.Integer(-2) / (x ** 2),
            Fraction(1): sp.Integer(1) / (x ** 2),
        })
        return L, R, ("ogf" in seed), Fraction(0)
    raise ValueError(seed)


def _parse_frac(s: str) -> Fraction:
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)




# ---------------------------------------------------------------------------
# v2 precondition tracking: exact series states (valuation and f(0)), mirroring
# series_ops.py preconditions. Coefficients are exact Fractions; no decimals.
# ---------------------------------------------------------------------------

class _St:
    """Truncated series (x^beta / Gamma(beta+1)) * sum coeffs[n] x^n, beta in [0, 1)."""
    __slots__ = ("c", "beta")

    def __init__(self, c, beta=Fraction(0)):
        self.c = list(c)
        self.beta = Fraction(beta)

    def val(self):
        for i, v in enumerate(self.c):
            if v != 0:
                return i
        return len(self.c)

    def is_zero(self):
        return all(v == 0 for v in self.c)


def _rising(start, k):
    res = Fraction(1)
    for j in range(k):
        res *= (start + j)
    return res


def _st_J_alpha(f, alpha):
    N = len(f.c)
    new_b = f.beta + alpha
    m = int(new_b)
    r = new_b - m
    out = [Fraction(0)] * N
    ratio = Fraction(1) / _rising(r + 1, m)
    for n in range(N - m):
        if n > 0:
            ratio = ratio * (f.beta + n) / (r + n + m)
        out[n + m] = f.c[n] * ratio
    return _St(out, r)


def _st_D(f):
    if f.beta != 0:
        return None
    N = len(f.c)
    return _St([f.c[n + 1] * (n + 1) for n in range(N - 1)] + [Fraction(0)])


def _st_Mx(f):
    return _St([Fraction(0)] + f.c[:-1], f.beta)


def _st_S(f, a):
    if f.beta != 0:
        return None
    out = []
    pw = Fraction(1)
    for v in f.c:
        out.append(v * pw)
        pw *= a
    return _St(out)


def _st_H(f):
    # series_ops.op_H: defined iff beta > 0 or (beta == 0 and c_0 == 0)
    if f.beta == 0 and f.c[0] != 0:
        return None
    out = []
    for n, v in enumerate(f.c):
        if n == 0 and f.beta == 0:
            out.append(Fraction(0))
        else:
            out.append(v / (n + f.beta))
    return _St(out, f.beta)


def _st_Jq(f, q):
    if f.beta != 0:
        return None
    N = len(f.c)
    out = [Fraction(0)] * N
    omq = Fraction(1) - q
    qp = q
    for n in range(N - 1):
        if f.c[n] != 0:
            out[n + 1] = f.c[n] * omq / (Fraction(1) - qp)
        qp *= q
    return _St(out)


def _st_add(a, b):
    if a is None or b is None or a.beta != b.beta:
        return None
    return _St([u + v for u, v in zip(a.c, b.c)], a.beta)


def _fix_body_fn(A):
    """Operator A inside Fix(g; A), as a function on _St (None if undefined)."""
    def jq(q):
        return lambda g: _st_Jq(g, q)
    if A == "Mx":
        return _st_Mx
    if A == "J":
        return lambda g: _st_J_alpha(g, Fraction(1))
    if A == "J2":
        return lambda g: _st_J_alpha(g, Fraction(2))
    if A == "H∘J":
        return lambda g: _st_H(_st_J_alpha(g, Fraction(1)))
    if A.startswith("S_") and "∘" not in A:
        # not an engine step; only used so the valuation precondition can be evaluated
        a = _parse_frac(A[2:])
        return lambda g: _st_S(g, a)
    if A.startswith("Mx∘S_"):
        a = _parse_frac(A.split("_", 1)[1])
        return lambda g: _st_Mx(_st_S(g, a)) if g.beta == 0 else None
    if A.startswith("J∘S_"):
        a = _parse_frac(A.split("_", 1)[1])
        return lambda g: _st_J_alpha(_st_S(g, a), Fraction(1)) if g.beta == 0 else None
    if A.startswith("J2∘S_"):
        a = _parse_frac(A.split("_", 1)[1])
        return lambda g: _st_J_alpha(_st_S(g, a), Fraction(2)) if g.beta == 0 else None
    if A.startswith("Jq_") and "∘" not in A:
        q = _parse_frac(A[3:])
        return jq(q)
    if A.startswith("Jq_") and "∘S_" in A:
        left, right = A.split("∘S_", 1)
        q = _parse_frac(left[3:])
        pw = 1
        if "^" in right:
            right, e = right.split("^", 1)
            pw = int(e)
        a = _parse_frac(right) ** pw
        return lambda g: _st_Jq(_st_S(g, a), q) if g.beta == 0 else None
    if A.startswith("J+J∘S_"):
        a = _parse_frac(A.split("_", 1)[1])
        return lambda g: _st_add(_st_J_alpha(g, Fraction(1)), _st_J_alpha(_st_S(g, a), Fraction(1))) if g.beta == 0 else None
    if A.startswith("J+Jq_"):
        q = _parse_frac(A[5:])
        return lambda g: _st_add(_st_J_alpha(g, Fraction(1)), _st_Jq(g, q)) if g.beta == 0 else None
    return None


def _st_Fix(g, A):
    """series_ops.op_Fix semantics: None if beta != 0 or A does not strictly raise valuation."""
    if g.beta != 0:
        return None
    fn = _fix_body_fn(A)
    if fn is None:
        raise NotImplementedError(f"Unsupported Fix body {A}")
    N = len(g.c)
    acc = list(g.c)
    cur = g
    prev = cur.val()
    for _ in range(N):
        nxt = fn(cur)
        if nxt is None or nxt.beta != 0:
            return None
        if nxt.is_zero():
            break
        nv = nxt.val()
        if nv <= prev:
            return None
        for i in range(nv, N):
            acc[i] += nxt.c[i]
        cur = nxt
        prev = nv
        if prev >= N:
            break
    return _St(acc)


def _seed_state(seed, N):
    import os
    import sys as _sys
    _sys.path.insert(0, "/workspace/research/emergence-engine")
    from series_ops import make_seeds
    sd = make_seeds(N)[seed]
    return _St(sd.coeffs, sd.beta)


def _apply_state(f, op):
    """Apply one operator to the series state; None means undefined (as in series_ops)."""
    if op in ("J", "J2", "J12", "J13"):
        alpha = {"J": Fraction(1), "J2": Fraction(2), "J12": Fraction(1, 2), "J13": Fraction(1, 3)}[op]
        return _st_J_alpha(f, alpha)
    if op == "H":
        return _st_H(f)
    if op == "Mx":
        return _st_Mx(f)
    if op == "D":
        return _st_D(f)
    if op.startswith("S_"):
        return _st_S(f, _parse_frac(op[2:]))
    if op.startswith("Jq_"):
        return _st_Jq(f, _parse_frac(op[3:]))
    if op.startswith("Fix:"):
        return _st_Fix(f, op[4:])
    raise NotImplementedError(f"Unsupported op {op}")


def _require_val_ge_1(g, what):
    if g is None:
        return
    if g.beta != 0 or g.val() < 1:
        raise PreconditionError(
            f"undefined: {what} multiplies by x^-1, which needs an operand of valuation >= 1 "
            f"(beta={g.beta}, valuation={g.val()})"
        )


def _check_step_preconditions(f, g, op, is_ogf, beta):
    """Check the preconditions of applying op to the series f (result g)."""
    if f is None:
        raise UndefinedSeriesError(f"undefined: input series of {op} is undefined")
    if op == "H" and f.beta == 0 and f.c[0] != 0:
        raise UndefinedSeriesError(
            "undefined: H at beta=0 requires f(0) = 0 (series_ops.op_H returns None)"
        )
    if op.startswith("Fix:"):
        if f.beta != 0:
            raise PreconditionError(f"undefined: Fix requires beta = 0, got beta={f.beta}")
        if g is None:
            raise PreconditionError(
                f"undefined: Fix(.; {op[4:]}) requires an operator that strictly raises valuation"
            )
    if g is None:
        raise UndefinedSeriesError(f"undefined: {op} is not defined on this series (beta={f.beta})")

    # Right multiplication by x^-1: the operand must have valuation >= 1.
    if op == "Mx" and beta == 0 and not is_ogf:
        # g = x f, operand of x^-1 is g
        _require_val_ge_1(g, "Mx (EGF, beta=0)")
    if op.startswith("Jq_") and not is_ogf:
        # f = ((I - S_q) g) / ((1-q) x); (I - S_q) g always has zero constant term,
        # and g = Jq f itself has valuation >= 1.
        q = _parse_frac(op[3:])
        sg = _st_S(g, q)
        _require_val_ge_1(_St([u - v for u, v in zip(g.c, sg.c)]), f"Jq_{q} (EGF)")
    if op == "D" and is_ogf:
        # B D B^-1 = D x D, and D x D = D (x D): the operand of x^-1 is (x D) g,
        # which has zero constant term.
        pass


def apply_step(L: OreOp, R: ExpRat, is_ogf: bool, beta: Fraction, op: str):
    """Pushforward (L, R, is_ogf, beta) under one operator step."""
    ID = OreOp({(0, Fraction(1)): ExpRat.const(1)})
    D_op = OreOp({(1, Fraction(1)): ExpRat.const(1)})
    X_op = OreOp({(0, Fraction(1)): ExpRat.const(x)})
    DXD = OreOp({(2, Fraction(1)): ExpRat.const(x), (1, Fraction(1)): ExpRat.const(1)})  # x D^2 + D

    # Fractional integrals J12, J13 (and J, J2 when beta > 0)
    if op in ("J12", "J13") or (beta != 0 and op in ("J", "J2")):
        alpha = {"J12": Fraction(1, 2), "J13": Fraction(1, 3), "J": Fraction(1), "J2": Fraction(2)}[op]
        nb = beta + alpha
        m = int(nb)
        r = nb - m
        for _ in range(m):
            L = L.compose(DXD) if is_ogf else L.right_mul_D()
        return L, R, is_ogf, r

    if op == "H":
        # Works identically for OGF/EGF and any beta: f = (x D + beta) g
        M = OreOp({(1, Fraction(1)): ExpRat.const(x), (0, Fraction(1)): ExpRat.const(frac_to_sp(beta))})
        return L.compose(M), R, is_ogf, beta

    if op == "Mx":
        if beta == 0:
            if is_ogf:
                return L.right_mul_D(), R, is_ogf, beta
            else:
                return L.right_mul_expr(ExpRat.const(1 / x)), R, is_ogf, beta
        else:
            # beta > 0: tilde{Mx f}_n = (beta+n)/n * tilde{f}_{n-1}
            # In OGF (after Borel): D x D g = (x D + beta + 1) x f? Wait:
            # [x^n] D x D g = n^2 g_n = n (beta+n) f_{n-1}/n! = (beta+n) f_{n-1}/(n-1)! = [x^n] (x D + beta) (x f)...
            # Wait: [x^n] (x D + beta)(x f) = (n + beta) [x^{n-1}] f.
            # And [x^n] (D x D) g = n^2 [x^n] g = n^2 * ((beta+n)/n) * ([x^{n-1}] f / n) = (beta+n) [x^{n-1}] f!
            # So (x D + beta) (x f) = (D x D) g (for OGF) or (x D) g (for EGF)!
            # We need left-elimination of (x D + beta) on L * x^{-1}!
            # Wait: (x D + beta) = x^{1-beta} D x^beta, or directly: for L1 = L * x^{-1},
            # let's check if needed for any open word (only 1 open word has Mx, and it has beta=0).
            # (x D + beta + 1) f = (D x D) g [OGF] or D g [EGF]
            L2, R2 = elim_right_xD_plus_beta(L, R, beta + Fraction(1))
            M = DXD if is_ogf else D_op
            return L2.compose(M), R2, is_ogf, beta

    assert beta == 0, f"Unexpected op {op} with beta={beta}"

    if op == "J":
        return (L.compose(DXD) if is_ogf else L.right_mul_D()), R, is_ogf, beta
    if op == "J2":
        if is_ogf:
            return L.compose(DXD).compose(DXD), R, is_ogf, beta
        return L.right_mul_D().right_mul_D(), R, is_ogf, beta
    if op.startswith("S_"):
        a = _parse_frac(op[2:])
        return L.left_mul_S(a).right_mul_S(Fraction(1) / a), R.dilate(a), is_ogf, beta
    if op.startswith("Jq_"):
        q = _parse_frac(op[3:])
        omq = frac_to_sp(Fraction(1) - q)
        if is_ogf:
            # f = 1/(1-q) * D (I - S_q) g = 1/(1-q) (D - q S_q D) g
            M = OreOp({(1, Fraction(1)): ExpRat.const(1 / omq), (1, q): ExpRat.const(-frac_to_sp(q) / omq)})
            return L.compose(M), R, is_ogf, beta
        else:
            # f = 1/((1-q) x) * (I - S_q) g
            M = OreOp({(0, Fraction(1)): ExpRat.const(1 / (omq * x)), (0, q): ExpRat.const(-1 / (omq * x))})
            return L.compose(M), R, is_ogf, beta
    if op == "D":
        if not is_ogf:
            L1, R1 = elim_right_D(L, R)
            return L1, R1, is_ogf, beta
        else:
            # B D B^{-1} = D x D, so f = (D x D)^{-1} g -> eliminate D x D on right
            L1, R1 = elim_right_D(L, R)
            L1 = L1.right_mul_expr(ExpRat.const(1 / x))
            L2, R2 = elim_right_D(L1, R1)
            return L2, R2, is_ogf, beta

    # Fix(f; A) -> (I - A) g = f
    if op.startswith("Fix:"):
        A = op[4:]
        if not is_ogf:
            if A == "Mx":
                M = OreOp({(0, Fraction(1)): ExpRat.const(1 - x)})
                return L.compose(M), R, is_ogf, beta
            if A.startswith("Mx∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                M = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-x)})
                return L.compose(M), R, is_ogf, beta
            if A == "J":
                L1, R1 = elim_right_D(L, R)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)})
                return L1.compose(M), R1, is_ogf, beta
            if A.startswith("J∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                L1, R1 = elim_right_D(L, R)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)})
                return L1.compose(M), R1, is_ogf, beta
            if A in ("J+J∘S_1/2", "J+J∘S_1/3"):
                a = Fraction(1, 2) if "1/2" in A else Fraction(1, 3)
                L1, R1 = elim_right_D(L, R)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1), (0, a): ExpRat.const(-1)})
                return L1.compose(M), R1, is_ogf, beta
            if A == "J2":
                L1, R1 = elim_right_D(L, R)
                L2, R2 = elim_right_D(L1, R1)
                M = OreOp({(2, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)})
                return L2.compose(M), R2, is_ogf, beta
            if A.startswith("J2∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                L1, R1 = elim_right_D(L, R)
                L2, R2 = elim_right_D(L1, R1)
                M = OreOp({(2, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)})
                return L2.compose(M), R2, is_ogf, beta
            if A == "H∘J":
                # D x D f = (D x D - I) g
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                M = DXD - ID
                return L2.compose(M), R2, is_ogf, beta
            if A.startswith("Jq_") and "∘" not in A:
                q = _parse_frac(A[3:])
                L1, R1 = elim_right_one_minus_Sq(L, R, q, 0)
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(0, Fraction(1)): ExpRat.const(1 - omq * x), (0, q): ExpRat.const(-1)})
                return L1.compose(M), R1, is_ogf, beta
            if A.startswith("Jq_") and "∘S_" in A:
                left, right = A.split("∘S_", 1)
                q = _parse_frac(left[3:])
                pw = 1
                if "^" in right:
                    right, e = right.split("^", 1)
                    pw = int(e)
                a = _parse_frac(right) ** pw
                L1, R1 = elim_right_one_minus_Sq(L, R, q, 0)
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1)})
                M = M - OreOp({(0, a): ExpRat.const(omq * x)})
                return L1.compose(M), R1, is_ogf, beta
            if A == "J+Jq_1/2":
                # (I - 1/2 S_{1/2}) D f = ((I - 1/2 S_{1/2})(D - I) - 1/2(I + x D)) g
                q = Fraction(1, 2)
                L1, R1 = elim_right_D(L, R)
                L2, R2 = elim_right_one_minus_Sq(L1, R1, q, 1)
                M1 = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(sp.Rational(-1, 2))})
                M = M1.compose(D_op - ID) - OreOp({(0, Fraction(1)): ExpRat.const(sp.Rational(1, 2)), (1, Fraction(1)): ExpRat.const(x / 2)})
                return L2.compose(M), R2, is_ogf, beta
        else:
            # OGF Fix(f; A) — conjugate A by Borel!
            if A == "Mx":
                # B Mx B^{-1} = J
                L1, R1 = elim_right_D(L, R)
                M = D_op - ID
                return L1.compose(M), R1, is_ogf, beta
            if A.startswith("Mx∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                L1, R1 = elim_right_D(L, R)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, a): ExpRat.const(-1)})
                return L1.compose(M), R1, is_ogf, beta
            if A == "J":
                # B J B^{-1} = H J -> D x D f = (D x D - I) g
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                return L2.compose(DXD - ID), R2, is_ogf, beta
            if A.startswith("J∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                M = DXD - OreOp({(0, a): ExpRat.const(1)})
                return L2.compose(M), R2, is_ogf, beta
            if A in ("J+J∘S_1/2", "J+J∘S_1/3"):
                a = Fraction(1, 2) if "1/2" in A else Fraction(1, 3)
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                M = DXD - ID - OreOp({(0, a): ExpRat.const(1)})
                return L2.compose(M), R2, is_ogf, beta
            if A == "J2":
                # (D x D)^2 f = ((D x D)^2 - I) g
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                L3, R3 = elim_right_D(L2, R2)
                L3 = L3.right_mul_expr(ExpRat.const(1 / x))
                L4, R4 = elim_right_D(L3, R3)
                M = DXD.compose(DXD) - ID
                return L4.compose(M), R4, is_ogf, beta
            if A.startswith("J2∘S_"):
                a = _parse_frac(A.split("_", 1)[1])
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                L3, R3 = elim_right_D(L2, R2)
                L3 = L3.right_mul_expr(ExpRat.const(1 / x))
                L4, R4 = elim_right_D(L3, R3)
                M = DXD.compose(DXD) - OreOp({(0, a): ExpRat.const(1)})
                return L4.compose(M), R4, is_ogf, beta
            if A == "H∘J":
                # B(H J)B^{-1} = H^2 J -> (x D) D x D f = (x D^2 x D - I) g = (D (x D)^2 - I)?
                # Wait: H(J(f)) in OGF: J -> H J, H -> H, so B(H J)B^{-1} = H (H J) -> inverse is D (x D)^2!
                # Check on x^n/n!: H(J(x^n)) = x^{n+1}/(n+1)^2. In EGF: x^{n+1}/((n+1)! (n+1)^2).
                # Apply x D: (n+1) x^{n+1}/((n+1)! (n+1)^2) = x^{n+1}/((n+1)! (n+1)).
                # Apply x D again: x^{n+1}/(n+1)!. Apply D: x^n/n!. YES! Inverse is D (x D)^2!
                # Wait: D (x D) (x D): eliminate D, then * x^{-1}, eliminate D, then * x^{-1}, eliminate D!
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                L2 = L2.right_mul_expr(ExpRat.const(1 / x))
                L3, R3 = elim_right_D(L2, R2)
                XD = OreOp({(1, Fraction(1)): ExpRat.const(x)})
                N_op = D_op.compose(XD).compose(XD)
                return L3.compose(N_op - ID), R3, is_ogf, beta
            if A.startswith("Jq_") and "∘" not in A:
                q = _parse_frac(A[3:])
                # D (I - S_q) f = (D (I - S_q) - (1 - q)) g = (I - q S_q) D f
                L1, R1 = elim_right_D(L, R)
                L2, R2 = elim_right_one_minus_Sq(L1, R1, q, 1)
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (1, q): ExpRat.const(-frac_to_sp(q)), (0, Fraction(1)): ExpRat.const(-omq)})
                return L2.compose(M), R2, is_ogf, beta
            if A.startswith("Jq_") and "∘S_" in A:
                left, right = A.split("∘S_", 1)
                q = _parse_frac(left[3:])
                pw = 1
                if "^" in right:
                    right, e = right.split("^", 1)
                    pw = int(e)
                a = _parse_frac(right) ** pw
                L1, R1 = elim_right_D(L, R)
                L2, R2 = elim_right_one_minus_Sq(L1, R1, q, 1)
                omq = frac_to_sp(Fraction(1) - q)
                M = OreOp({(1, Fraction(1)): ExpRat.const(1), (1, q): ExpRat.const(-frac_to_sp(q)), (0, a): ExpRat.const(-omq)})
                return L2.compose(M), R2, is_ogf, beta
            if A == "J+Jq_1/2":
                # (I - 1/2 S_{1/2}) D x D f = ((I - 1/2 S_{1/2})(D x D - I) - 1/2(I + x D)) g
                q = Fraction(1, 2)
                L1, R1 = elim_right_D(L, R)
                L1 = L1.right_mul_expr(ExpRat.const(1 / x))
                L2, R2 = elim_right_D(L1, R1)
                L3, R3 = elim_right_one_minus_Sq(L2, R2, q, 1)
                M1 = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(sp.Rational(-1, 2))})
                M = M1.compose(DXD - ID) - OreOp({(0, Fraction(1)): ExpRat.const(sp.Rational(1, 2)), (1, Fraction(1)): ExpRat.const(x / 2)})
                return L3.compose(M), R3, is_ogf, beta

    raise NotImplementedError(f"Unsupported op {op} (is_ogf={is_ogf}, beta={beta})")


def parse_word(w: str):
    ops = []
    cur = w
    while True:
        if cur in ("cantor_egf", "cantor_ogf", "takagi_egf", "takagi_ogf"):
            return cur, list(reversed(ops))
        if cur.startswith("Fix(") and cur.endswith(")"):
            inner = cur[4:-1]
            d, idx = 0, -1
            for i, ch in enumerate(inner):
                if ch == "(": d += 1
                elif ch == ")": d -= 1
                elif ch == ";" and d == 0: idx = i; break
            ops.append("Fix:" + inner[idx + 1:].strip())
            cur = inner[:idx].strip()
        else:
            lp = cur.index("(")
            ops.append(cur[:lp])
            cur = cur[lp + 1:-1]


_STATE_N = 48


def predict_equation(word: str):
    """Symbolically derive the exact equation L(g) - R = 0 for word."""
    seed, ops = parse_word(word)
    L, R, is_ogf, beta = seed_eq(seed)
    _HOMOG_EVENTS.clear()
    state = _seed_state(seed, _STATE_N)
    for op in ops:
        step_is_ogf, step_beta = is_ogf, beta
        nxt = _apply_state(state, op) if state is not None else None
        _check_step_preconditions(state, nxt, op, step_is_ogf, step_beta)
        state = nxt
        L, R, is_ogf, beta = apply_step(L, R, is_ogf, beta, op)

    # Clear common x-denominator across L and R, and convert to terms list (L g - R = 0)
    all_exprs = []
    for er in L.terms.values():
        all_exprs.extend(er.terms.values())
    all_exprs.extend(R.terms.values())

    common_den = sp.Integer(1)
    for e in all_exprs:
        _, d = sp.fraction(sp.together(e))
        common_den = sp.lcm(common_den, d)

    # Collect polynomial terms (side, deriv, scale, exp_rate, x_power, coeff)
    raw_terms = []
    for (i, a), er in L.terms.items():
        for rt, e in er.terms.items():
            poly = sp.Poly(sp.expand(sp.cancel(e * common_den)), x)
            for (k,), coeff in poly.terms():
                c = Fraction(int(coeff.p), int(coeff.q))
                if c != 0:
                    raw_terms.append(dict(side="lhs", deriv=i, scale=str(a), exp_rate=str(rt), x_power=k, coeff=c))
    for rt, e in R.terms.items():
        poly = sp.Poly(sp.expand(sp.cancel(-e * common_den)), x)  # L g - R = 0
        for (k,), coeff in poly.terms():
            c = Fraction(int(coeff.p), int(coeff.q))
            if c != 0:
                raw_terms.append(dict(side="rhs", exp_rate=str(rt), x_power=k, coeff=c))

    # Normalize to primitive integer vector with positive leading LHS term
    den = 1
    for t in raw_terms:
        den = lcm(den, t["coeff"].denominator)
    ints = [int(t["coeff"] * den) for t in raw_terms]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    lhs_terms = [t for t in raw_terms if t["side"] == "lhs"]
    lead = max(lhs_terms, key=lambda t: (t["deriv"], Fraction(t["scale"]), Fraction(t["exp_rate"]), t["x_power"]))
    sign = -1 if lead["coeff"] < 0 else 1
    sc_fac = Fraction(den * sign, g)

    final_terms = []
    for t in raw_terms:
        nt = dict(t)
        c = t["coeff"] * sc_fac
        assert c.denominator == 1
        nt["coeff"] = str(c.numerator)
        final_terms.append(nt)

    prep = []
    if beta != 0:
        prep.append(f"Gamma_unweight({beta})")
    if is_ogf:
        prep.append("Borel")

    r = max(t["deriv"] for t in final_terms if t["side"] == "lhs")
    scales = sorted({Fraction(t["scale"]) for t in final_terms if t["side"] == "lhs"}, reverse=True)
    return dict(
        word=word,
        seed=seed,
        prep=prep,
        r=r,
        scales=[str(s) for s in scales],
        cols=len(final_terms),
        terms=final_terms,
        homogenization_warning=bool(_HOMOG_EVENTS),
        homogenization_events=list(_HOMOG_EVENTS),
    )


if __name__ == "__main__":
    # Quick self-test on the 78-equation corpus!
    sys.path.insert(0, "/workspace/research/emergence-engine")
    sys.path.insert(0, "/workspace/research/close-verification-remaining")
    import dd_close as d
    from series_ops import make_seeds

    N_TEST = 60
    seeds = make_seeds(N_TEST + 16)
    d._init_worker(N_TEST + 16, N_TEST, seeds)

    corpus = [json.loads(l) for l in open("/workspace/research/coefficient-patterns/corpus.jsonl") if l.strip()]
    ok_exact = 0
    ok_match = 0
    errs = []
    t0 = time.monotonic()
    for idx, ce in enumerate(corpus, 1):
        w = ce["word"]
        try:
            pe = predict_equation(w)
            # Check exact residual on N_TEST terms
            fps = d.eval_word(w)
            c = list(fps.coeffs)
            if fps.beta:
                ratio = Fraction(1)
                cc = []
                for n, val in enumerate(c):
                    if n: ratio *= (fps.beta + n) / n
                    cc.append(val * ratio)
                c = cc
            if "ogf" in ce["seed"]:
                c = [c[n] / factorial(n) for n in range(len(c))]
            ds = [c[:N_TEST]]
            cur = list(c)
            for _ in range(pe["r"]):
                cur = [cur[n + 1] * (n + 1) for n in range(len(cur) - 1)]
                ds.append(cur[:N_TEST])
            # Evaluate sum of terms on first N_TEST coefficients
            res = [Fraction(0)] * N_TEST
            exp_cache = {}
            for t in pe["terms"]:
                rt = Fraction(t["exp_rate"])
                if rt not in exp_cache:
                    ec = [Fraction(1)] + [Fraction(0)] * (N_TEST - 1)
                    if rt != 0:
                        pw = Fraction(1)
                        fn = 1
                        for n in range(1, N_TEST):
                            pw *= rt
                            fn *= n
                            ec[n] = pw / fn
                    exp_cache[rt] = ec
                ec = exp_cache[rt]
                co = Fraction(int(t["coeff"]))
                k = t["x_power"]
                if t["side"] == "rhs":
                    for n in range(k, N_TEST):
                        res[n] += co * ec[n - k]
                else:
                    sc = Fraction(t["scale"])
                    di = ds[t["deriv"]]
                    # dilate di by sc
                    # sum_{m=0}^{n-k} di[m]*sc^m * ec[n-k-m]
                    dil = [di[m] * (sc ** m) for m in range(N_TEST - k)]
                    for n in range(k, N_TEST):
                        s = Fraction(0)
                        for m in range(n - k + 1):
                            if dil[m] and ec[n - k - m]:
                                s += dil[m] * ec[n - k - m]
                        res[n] += co * s
            first_bad = next((n for n, v in enumerate(res) if v != 0), None)
            if first_bad is None:
                ok_exact += 1
                # Compare with corpus equation
                c_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in ce["nonzero_terms"]}
                p_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in pe["terms"]}
                if c_map == p_map:
                    ok_match += 1
            else:
                errs.append((w, f"residual_nonzero_at_{first_bad}"))
        except Exception as ex:
            errs.append((w, f"exc:{ex}"))
    print(f"Tested {len(corpus)} corpus words in {time.monotonic()-t0:.1f}s:")
    print(f"  Exact residual=0 on N={N_TEST}: {ok_exact}/{len(corpus)}")
    print(f"  Identical term-for-term to corpus.jsonl: {ok_match}/{len(corpus)}")
    if errs:
        print(f"  Errors ({len(errs)}):")
        for w, msg in errs[:20]:
            print(f"    {w}: {msg}")
