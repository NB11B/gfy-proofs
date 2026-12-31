#!/usr/bin/env python3
"""Exact formal power series (with optional rational offset beta in [0,1)) and operators."""
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial

N_DEFAULT = 32

@dataclass(frozen=True)
class FPS:
    """Represents (x^beta / Gamma(beta + 1)) * sum_{n=0}^{N-1} coeffs[n] * x^n, with beta in [0, 1)."""
    coeffs: tuple  # tuple of Fraction of length N
    beta: Fraction = Fraction(0, 1)

    def key(self):
        return (self.beta, self.coeffs)

    def is_zero(self):
        return all(c == 0 for c in self.coeffs)

    def valuation(self):
        for i, c in enumerate(self.coeffs):
            if c != 0:
                return i
        return len(self.coeffs)

def fps_add(a: FPS, b: FPS) -> FPS:
    if a.beta != b.beta:
        return None
    return FPS(tuple(x + y for x, y in zip(a.coeffs, b.coeffs)), a.beta)

def fps_sub(a: FPS, b: FPS) -> FPS:
    if a.beta != b.beta:
        return None
    return FPS(tuple(x - y for x, y in zip(a.coeffs, b.coeffs)), a.beta)

def fps_scale(a: FPS, s: Fraction) -> FPS:
    return FPS(tuple(c * s for c in a.coeffs), a.beta)

def _rising(start: Fraction, k: int) -> Fraction:
    res = Fraction(1, 1)
    for j in range(k):
        res *= (start + j)
    return res

# --- Atomic Operators ---

def op_J_alpha(f: FPS, alpha: Fraction) -> FPS:
    """Riemann-Liouville fractional integral J^alpha for rational alpha > 0."""
    N = len(f.coeffs)
    new_b = f.beta + alpha
    m = int(new_b)  # floor since new_b >= 0
    r = new_b - m   # in [0, 1)
    out = [Fraction(0, 1)] * N
    # J^alpha [x^beta/Gamma(beta+1) * c_n x^n] = x^r/Gamma(r+1) * c_n * (beta+1)_n / (r+1)_{n+m} * x^{n+m}
    # Compute ratio incrementally for speed!
    # ratio(0) = 1 / (r+1)_m
    ratio = Fraction(1, 1) / _rising(r + 1, m)
    for n in range(N - m):
        if n > 0:
            ratio = ratio * (f.beta + n) / (r + n + m)
        out[n + m] = f.coeffs[n] * ratio
    return FPS(tuple(out), r)

def op_J(f: FPS) -> FPS:
    return op_J_alpha(f, Fraction(1, 1))

def op_J2(f: FPS) -> FPS:
    return op_J_alpha(f, Fraction(2, 1))

def op_J12(f: FPS) -> FPS:
    return op_J_alpha(f, Fraction(1, 2))

def op_J13(f: FPS) -> FPS:
    return op_J_alpha(f, Fraction(1, 3))

def op_D(f: FPS) -> FPS:
    """Derivative D = d/dx. Defined on beta=0 (exact) or beta>0 when c_0=0 (stays in beta>=0)."""
    N = len(f.coeffs)
    if f.beta == 0:
        out = [f.coeffs[n + 1] * (n + 1) for n in range(N - 1)] + [Fraction(0, 1)]
        return FPS(tuple(out), Fraction(0, 1))
    else:
        # D(x^beta/Gamma(beta+1) * c_n x^n) = x^{beta-1}/Gamma(beta) * c_n * (beta+n)/beta ...
        # To keep beta in [0,1) without negative powers, require beta==0 for D in general.
        return None

def op_Mx(f: FPS) -> FPS:
    N = len(f.coeffs)
    return FPS((Fraction(0, 1),) + f.coeffs[:-1], f.beta)

def op_Sa(f: FPS, a: Fraction) -> FPS:
    """Dilation S_a: f(x) -> f(ax). Restricted to beta=0 so coefficients stay pure Fraction."""
    if f.beta != 0:
        return None
    out = []
    pow_a = Fraction(1, 1)
    for c in f.coeffs:
        out.append(c * pow_a)
        pow_a *= a
    return FPS(tuple(out), Fraction(0, 1))

def op_H(f: FPS) -> FPS:
    """Hadamard integral int_0^x f(t)/t dt. Defined if beta>0 or (beta==0 and c_0==0)."""
    if f.beta == 0 and f.coeffs[0] != 0:
        return None
    out = []
    for n, c in enumerate(f.coeffs):
        if n == 0 and f.beta == 0:
            out.append(Fraction(0, 1))
        else:
            out.append(c / (n + f.beta))
    return FPS(tuple(out), f.beta)

def op_Jq(f: FPS, q: Fraction) -> FPS:
    """Jackson q-integral J_q on beta=0: x^n -> (1-q)/(1-q^{n+1}) x^{n+1}."""
    if f.beta != 0:
        return None
    N = len(f.coeffs)
    out = [Fraction(0, 1)] * N
    one_m_q = Fraction(1, 1) - q
    q_pow = q  # q^{n+1}
    for n in range(N - 1):
        if f.coeffs[n] != 0:
            out[n + 1] = f.coeffs[n] * one_m_q / (Fraction(1, 1) - q_pow)
        q_pow *= q
    return FPS(tuple(out), Fraction(0, 1))

def op_Fix(g: FPS, A_fn) -> FPS:
    """Fix(g; A) = (I - A)^{-1} g = sum_{k>=0} A^k g, provided A strictly raises valuation on beta=0."""
    if g.beta != 0:
        return None
    N = len(g.coeffs)
    acc = list(g.coeffs)
    cur = g
    prev_val = cur.valuation()
    for _ in range(N):
        nxt = A_fn(cur)
        if nxt is None or nxt.beta != 0:
            return None
        if nxt.is_zero():
            break
        nxt_val = nxt.valuation()
        if nxt_val <= prev_val:
            return None  # does not strictly raise order -> no formal convergence
        for i in range(nxt_val, N):
            acc[i] += nxt.coeffs[i]
        cur = nxt
        prev_val = nxt_val
        if prev_val >= N:
            break
    return FPS(tuple(acc), Fraction(0, 1))

# --- Seeds ---

def cantor_moments(N: int):
    mu = [Fraction(1, 1)]
    for k in range(1, N):
        s_val = sum(Fraction(comb(k, j) * (2**(k - j)), 1) * mu[j] for j in range(k))
        mu.append(s_val / Fraction(2 * (3**k - 1), 1))
    return tuple(mu)

def takagi_moments(N: int):
    tau = []
    for k in range(N):
        I1 = Fraction(1, (k + 2) * (2**(k + 2)))
        I2 = (Fraction(1, k + 1) - Fraction(1, k + 2)) - (
            Fraction(1, (k + 1) * (2**(k + 1))) - Fraction(1, (k + 2) * (2**(k + 2)))
        )
        rec_sum = sum(Fraction(comb(k, j), 1) * tau[j] for j in range(k))
        tau_k = (I1 + I2 + Fraction(1, 2**(k + 2)) * rec_sum) / (Fraction(1, 1) - Fraction(1, 2**(k + 1)))
        tau.append(tau_k)
    return tuple(tau)

def make_seeds(N: int = N_DEFAULT) -> dict:
    mu = cantor_moments(N)
    tau = takagi_moments(N)
    return {
        "1": FPS(tuple(Fraction(1 if i == 0 else 0, 1) for i in range(N))),
        "x": FPS(tuple(Fraction(1 if i == 1 else 0, 1) for i in range(N))),
        "geom": FPS(tuple(Fraction(1, 1) for _ in range(N))),
        "log1p": FPS(tuple(Fraction(0, 1) if i == 0 else Fraction((-1)**(i - 1), i) for i in range(N))),
        "cantor_ogf": FPS(mu),
        "cantor_egf": FPS(tuple(mu[i] / Fraction(factorial(i), 1) for i in range(N))),
        "takagi_ogf": FPS(tau),
        "takagi_egf": FPS(tuple(tau[i] / Fraction(factorial(i), 1) for i in range(N))),
    }

def make_atomic_ops() -> dict:
    return {
        "J": op_J,
        "J2": op_J2,
        "J12": op_J12,
        "J13": op_J13,
        "D": op_D,
        "Mx": op_Mx,
        "H": op_H,
        "S_2": lambda f: op_Sa(f, Fraction(2, 1)),
        "S_3": lambda f: op_Sa(f, Fraction(3, 1)),
        "S_1/2": lambda f: op_Sa(f, Fraction(1, 2)),
        "S_1/3": lambda f: op_Sa(f, Fraction(1, 3)),
        "S_2/3": lambda f: op_Sa(f, Fraction(2, 3)),
        "Jq_1/2": lambda f: op_Jq(f, Fraction(1, 2)),
        "Jq_1/3": lambda f: op_Jq(f, Fraction(1, 3)),
    }
