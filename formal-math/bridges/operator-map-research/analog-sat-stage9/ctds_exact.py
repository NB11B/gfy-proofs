"""Exact-fraction integration of the ERT CTDS with fixed rational step h.
All state values are fractions.Fraction. Two step rules:
  euler: y <- y + h f(y)
  heun:  yp = y + h f(y);  y <- y + h/2 (f(y) + f(yp))
The exponential growth of a_m is thereby replaced by the rational factor (1 + h K_m)
(Euler) -- no transcendental function is evaluated.
Optional projection (--clip): s_i clamped to [-1,1] after each step, which keeps the
trajectory in the cube the continuous system is confined to.
Bit length of a Fraction = max(numerator bit length, denominator bit length).
"""
from fractions import Fraction

def build(n, clauses):
    var, c = [], []
    for cl in clauses:
        var.append([abs(l) - 1 for l in cl])
        c.append([1 if l > 0 else -1 for l in cl])
    return var, c

def deriv(n, var, c, s, a):
    m = len(var)
    ds = [Fraction(0)] * n
    da = [Fraction(0)] * m
    for j in range(m):
        v = var[j]; cc = c[j]
        f = [1 - cc[q] * s[v[q]] for q in range(3)]
        K = f[0] * f[1] * f[2] / 8
        if K == 0:
            continue
        for q in range(3):
            Kmi = f[(q + 1) % 3] * f[(q + 2) % 3] / 8
            ds[v[q]] += 2 * a[j] * cc[q] * Kmi * K
        da[j] = a[j] * K
    return ds, da

def unsat(n, var, c, s):
    u = 0
    for j in range(len(var)):
        if not any((s[var[j][q]] >= 0) == (c[j][q] > 0) for q in range(3)):
            u += 1
    return u

def bits(x):
    return max(x.numerator.bit_length(), x.denominator.bit_length())

def lcg_initial(n, seed):
    # deterministic rational initial s in (-1,1) with denominator 1000
    x = seed * 7919 + 12345
    s = []
    for i in range(n):
        x = (1103515245 * x + 12345) % (2 ** 31)
        s.append(Fraction((x % 1999) - 999, 1000))
    return s

def run_exact(n, clauses, seed, h=Fraction(1, 4), method="euler", clip=True,
              max_steps=400, bit_cap=20000, time_cap=120.0):
    import time
    t0 = time.time()
    var, c = build(n, clauses)
    m = len(var)
    s = lcg_initial(n, seed)
    a = [Fraction(1)] * m
    maxbits = 1
    max_a = Fraction(1)
    status = "running"
    steps = 0
    if unsat(n, var, c, s) == 0:
        status = "solved"
    while status == "running":
        ds, da = deriv(n, var, c, s, a)
        if method == "euler":
            s2 = [s[i] + h * ds[i] for i in range(n)]
            a2 = [a[j] + h * da[j] for j in range(m)]
        else:
            sp = [s[i] + h * ds[i] for i in range(n)]
            ap = [a[j] + h * da[j] for j in range(m)]
            if clip:
                sp = [max(Fraction(-1), min(Fraction(1), v)) for v in sp]
            dsp, dap = deriv(n, var, c, sp, ap)
            s2 = [s[i] + h * (ds[i] + dsp[i]) / 2 for i in range(n)]
            a2 = [a[j] + h * (da[j] + dap[j]) / 2 for j in range(m)]
        if clip:
            s2 = [max(Fraction(-1), min(Fraction(1), v)) for v in s2]
        s, a = s2, a2
        steps += 1
        b = max(max(bits(v) for v in s), max(bits(v) for v in a))
        maxbits = max(maxbits, b)
        ma = max(a)
        if ma > max_a:
            max_a = ma
        if unsat(n, var, c, s) == 0:
            status = "solved"
        elif steps >= max_steps:
            status = "max_steps"
        elif b > bit_cap:
            status = "bit_cap"
        elif time.time() - t0 > time_cap:
            status = "time_cap"
        elif any(abs(v) > 10 ** 6 for v in s) or any(v <= 0 for v in a):
            status = "diverged"
    return dict(status=status, steps=steps, t=h * steps, maxbits=maxbits,
                max_a=max_a, max_abs_s=max(abs(v) for v in s), wall=time.time() - t0)
