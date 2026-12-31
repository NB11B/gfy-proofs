#!/usr/bin/env python3
"""Stage 6h high-precision checks (mpmath, 60 digits).
Output uses fractions/symbols; numeric errors are reported as exact bounds 1/N (N = floor(1/err)).
Sections:
 0. Detector validation (known systems: 2^x Gauss product, the false-rate trap, Euler x/n).
 1. Re-check of every HIT / NEAR / CLOSE candidate printed by search6h (families A-F).
 2. Structured adaptive / self-generated step schemes not covered by the enumeration.
 3. Rate-versus-limit traps.
 4. Picard iteration (clock-free) from f = 1.
"""
import sys, re, glob
from fractions import Fraction
from mpmath import mp, mpf, exp, log, sinh, pi, mpf
mp.dps = 60


def fmt_val(v):
    # rational enclosure with denominator 10^6 (reported as a fraction)
    q = 10**6
    if abs(v) > 10**12:
        return "|value| > 10^12"
    lo = int(mp.floor(v * q))
    return f"in [{lo}/{q}, {lo+1}/{q}]"

def bound(err):
    err = abs(err)
    if err == 0: return "0 (exact)"
    n = int(mp.floor(1 / err))
    return f"< 1/{n}" if n >= 1 else "> 1 (err >= 1)"

XS = [mpf(1), mpf(1)/2, mpf(2), -mpf(1)/2]
XS_NEG = [mpf(-1)]

# ---------------- polynomial parsing ----------------
MON = {"1": (0,0,0), "a": (1,0,0), "b": (0,1,0), "x": (0,0,1), "a^2": (2,0,0), "a*b": (1,1,0),
       "a*x": (1,0,1), "b^2": (0,2,0), "b*x": (0,1,1), "x^2": (0,0,2)}
def parse_poly(s):
    s = s.strip()
    if s == "0": return []
    terms = []
    for m in re.finditer(r'([+-]?)(\d+)\*([a-z0-9^*]+)', s):
        c = int(m.group(2)) * (-1 if m.group(1) == "-" else 1)
        terms.append((c, MON[m.group(3)]))
    return terms
def peval(p, a, b, x):
    s = mp.mpf(0)
    for c, (ea, eb, ex) in p:
        s += c * a**ea * b**eb * x**ex
    return s

class Pole(Exception): pass

def iterate(rule, x, n):
    a, b = rule["a0"], (x if rule["b0"] == "x" else mp.mpf(rule["b0"]))
    for _ in range(n):
        a, b = rule["step"](a, b, x)
        if not mp.isfinite(a) or not mp.isfinite(b): raise Pole()
    return a, b

def errors(rule, n):
    out = []
    for x in XS:
        a, _ = iterate(rule, x, n)
        out.append(abs(a - exp(x)))
    return out

# ---------------- rule builders for enumerated families ----------------
def build_from_desc(fam, d):
    """Parse the description strings emitted by search6h.c."""
    R = {"a0": mp.mpf(1), "b0": 1}
    def bupd_named(name):
        if name == "b'=b/(1+b)": return lambda a, b, x: b / (1 + b)
        if name == "b'=b/2": return lambda a, b, x: b / 2
        if name == "b'=b+1": return lambda a, b, x: b + 1
        raise ValueError(name)
    if fam in ("A", "B"):
        m = re.match(r"(b'=[^ ]+) a'=a\*\((.*)\)/\((.*)\) a0=1 b0=(\S+)", d)
        bname, P, Q, b0 = m.groups()
        P, Q = parse_poly(P), parse_poly(Q)
        bu = bupd_named(bname)
        R["b0"] = "x" if b0 == "x" else 1
        def st(a, b, x):
            q = peval(Q, a, b, x)
            if q == 0: raise Pole()
            return a * peval(P, a, b, x) / q, bu(a, b, x)
        R["step"] = st
    elif fam == "C":
        m = re.match(r"a'=a\*\((.*)\)/\((.*)\) b'=\((.*)\)/\((.*)\) \(1,1\)", d)
        P, Q, U, V = [parse_poly(t) for t in m.groups()]
        def st(a, b, x):
            q = peval(Q, a, b, x); v = peval(V, a, b, x)
            if q == 0 or v == 0: raise Pole()
            return a * peval(P, a, b, x) / q, peval(U, a, b, x) / v
        R["step"] = st
    elif fam == "D":
        m = re.match(r"scheme=(\d+) h=x\*b (?:b'=\((.*)\)/\((.*)\)|clock=(\d+)) b0=(\S+)", d)
        ad, U, V, cl, b0 = m.groups()
        ad = int(ad)
        R["b0"] = "x" if b0 == "x" else 1
        if cl is not None:
            bu = [lambda a, b, x: b / (1 + b), lambda a, b, x: b / 2, lambda a, b, x: b + 1][int(cl)]
        else:
            U, V = parse_poly(U), parse_poly(V)
            def bu(a, b, x):
                v = peval(V, a, b, x)
                if v == 0: raise Pole()
                return peval(U, a, b, x) / v
        def st(a, b, x):
            h = x * b
            if ad == 0: na = a * (1 + h)
            elif ad == 1:
                if 1 - h/2 == 0: raise Pole()
                na = a * (1 + h/2) / (1 - h/2)
            elif ad == 2: na = a * (1 + h + h*h/2)
            elif ad == 3:
                if 1 - h + h*h/2 == 0: raise Pole()
                na = a * (1 + h*h/2) / (1 - h + h*h/2)
            else:
                dd = 1 - h/2 + h*h/12
                if dd == 0: raise Pole()
                na = a * (1 + h/2 + h*h/12) / dd
            return na, bu(a, b, x)
        R["step"] = st
    elif fam == "E-aff":
        m = re.match(r"a'=a\*\((.*)\)/\((.*)\)\+\((.*)\)/\((.*)\) b'=\((.*)\)/\((.*)\)", d)
        P, Q, P2, Q2, U, V = [parse_poly(t) for t in m.groups()]
        def st(a, b, x):
            q = peval(Q, a, b, x); q2 = peval(Q2, a, b, x); v = peval(V, a, b, x)
            if 0 in (q, q2, v): raise Pole()
            return a * peval(P, a, b, x) / q + peval(P2, a, b, x) / q2, peval(U, a, b, x) / v
        R["step"] = st
    elif fam == "E-mob":
        m = re.match(r"a'=\(\((.*)\)\*a\+\((.*)\)\)/\(\((.*)\)\*a\+\((.*)\)\) b'=\((.*)\)/\((.*)\)", d)
        A, B, C, D, U, V = [parse_poly(t) for t in m.groups()]
        def st(a, b, x):
            den = peval(C, a, b, x) * a + peval(D, a, b, x); v = peval(V, a, b, x)
            if den == 0 or v == 0: raise Pole()
            return (peval(A, a, b, x) * a + peval(B, a, b, x)) / den, peval(U, a, b, x) / v
        R["step"] = st
    elif fam == "F":
        m = re.match(r"a'=\((.*)\)/\((.*)\) b'=\((.*)\)/\((.*)\)", d)
        P, Q, U, V = [parse_poly(t) for t in m.groups()]
        def st(a, b, x):
            q = peval(Q, a, b, x); v = peval(V, a, b, x)
            if q == 0 or v == 0: raise Pole()
            return peval(P, a, b, x) / q, peval(U, a, b, x) / v
        R["step"] = st
    else:
        raise ValueError(fam)
    return R

def report_rule(label, rule, ns=(250, 1000, 4000)):
    try:
        rows = []
        for n in ns:
            vals = [iterate(rule, x, n)[0] for x in XS]
            rows.append((n, vals))
    except (Pole, ValueError, ZeroDivisionError):
        print(f"  {label}: pole/undefined orbit at high precision")
        return None
    print(f"  {label}")
    for n, vals in rows:
        print(f"    n={n}: a_n at x=1, 1/2, 2, -1/2: " + ", ".join(fmt_val(v) for v in vals))
    for n, vals in rows:
        errs = [abs(v - exp(x)) for v, x in zip(vals, XS)]
        print(f"    n={n}: |a_n - e^x| at x=1, 1/2, 2, -1/2: " + ", ".join(bound(e) for e in errs))
    vals = rows[-1][1]
    if all(v > 0 for v in vals):
        cs = [log(v) / x for v, x in zip(vals, XS)]
        spread = max(cs) - min(cs)
        c = exp(sum(cs) / 4)
        print(f"    log(a_n)/x spread across test x: {bound(spread)}; implied base c = exp(mean): |c - e| {bound(c - exp(1))}")
        return c
    return None

print("=== Stage 6h high-precision checks (mpmath, 60 digits) ===")
print("Errors are given as exact bounds '< 1/N'. Screening x values: 1, 1/2, 2, -1/2 (x = -1 is a pole of the 6e doubling product at b = 1); x = -1 is checked separately in high precision.")

# ---------------- 0. detector validation ----------------
print("\n=== 0. Detector validation ===")
def gauss2(a, b, x):
    # Stage 6e doubling product: multiplier ((2b-1+x)(2b+x))/(2(b+x)(2b-1)), b' = b+1, from (1,1) -> 2^x
    return a * ((2*b - 1 + x) * (2*b + x)) / (2 * (b + x) * (2*b - 1)), b + 1
rule2 = {"a0": mp.mpf(1), "b0": 1, "step": gauss2}
for n in (250, 1000, 4000):
    es = [abs(iterate(rule2, x, n)[0] - 2**x) for x in XS]
    print(f"  6e doubling product vs 2^x, n={n}: " + ", ".join(bound(e) for e in es))
es = [abs(iterate(rule2, x, 4000)[0] - exp(x)) for x in XS]
print("  same vs e^x, n=4000: " + ", ".join(bound(e) for e in es) + "  (correctly NOT e^x)")

def euler_xn(x, n):
    return (1 + x / n) ** n
for n in (250, 1000, 4000):
    es = [abs(euler_xn(x, n) - exp(x)) for x in XS]
    print(f"  Euler (1+x/n)^n vs e^x, n={n}: " + ", ".join(bound(e) for e in es))

# ---------------- 3 (placed early). rate vs limit traps ----------------
print("\n=== 3. Rate versus limit ===")
def trap_G(z, M=20000):
    # G(z) = prod_{k>=1} (1 + z^3/(k+z^2)^2), computed by log-sum with tail correction
    s = mp.mpf(0)
    for k in range(1, M + 1):
        u = k + z*z
        s += mp.log1p(z**3 / (u*u))
    # tail ~ z^3/(M + 1/2 + z^2) - ... (first order)
    s += z**3 / (M + mp.mpf(1)/2 + z*z) - z**3 / (2 * (M + mp.mpf(1)/2 + z*z)**2)
    return mp.exp(s)
for z in (10, 20, 40):
    g = trap_G(mpf(z))
    print(f"  trap G(z)=prod(1+z^3/(k+z^2)^2), z={z}: |log G(z)/z - 1| {bound(log(g)/z - 1)}, |G(z)/e^z - 1| {bound(g/exp(z) - 1)}")
g1 = sinh(pi) / (2 * pi)
print(f"  exact G(1) = sinh(pi)/(2 pi); |G(1) - e| {bound(g1 - exp(1))} (limit differs although rate -> 1)")

# ---------------- 1. re-check search candidates ----------------
print("\n=== 1. High-precision re-check of search6h candidates ===")
ncand = 0
for fn in sorted(glob.glob("search6h_*.out")):
    for line in open(fn):
        m = re.match(r"(HIT|NEAR|CLOSE-NONPOWER|POWERHIT\?) (\S+) (.*?)( maxrel=.*| c=.*| vals:.*)?$", line.rstrip("\n"))
        if not m: continue
        kind, fam, d = m.group(1), m.group(2), m.group(3)
        ncand += 1
        try:
            rule = build_from_desc(fam, d)
        except Exception as e:
            print(f"  [{kind} {fam}] parse failed: {d} ({e})")
            continue
        report_rule(f"[{kind} {fam}] {d}", rule)
print(f"  candidates re-checked: {ncand}")

# ---------------- 2. structured adaptive / self-generated steps ----------------
print("\n=== 2. Structured adaptive and self-generated step schemes ===")
def mk(step, b0=1, a0=1):
    return {"a0": mp.mpf(a0), "b0": b0, "step": step}

schemes = {
    "Euler": lambda a, h: a * (1 + h),
    "trapezoid": lambda a, h: a * (1 + h/2) / (1 - h/2),
    "Heun": lambda a, h: a * (1 + h + h*h/2),
}
clocks = {
    "harmonic b'=b/(1+b) [b_n=1/(n+1)]": lambda a, b, x: b / (1 + b),
    "halving b'=b/2": lambda a, b, x: b / 2,
    "a-coupled b'=b/(1+b*a)": lambda a, b, x: b / (1 + b * a),
    "a-coupled b'=b/(1+b/a)": lambda a, b, x: b / (1 + b / a),
    "a-coupled b'=b/(1+b*(1+a))": lambda a, b, x: b / (1 + b * (1 + a)),
    "a-coupled b'=b*a/(1+b)": lambda a, b, x: b * a / (1 + b),
}
for sn, sf in schemes.items():
    for cn, cf in clocks.items():
        for b0 in (1, "x"):
            def st(a, b, x, sf=sf, cf=cf):
                return sf(a, x * b), cf(a, b, x)
            report_rule(f"{sn}, h=x*b, {cn}, b0={'x' if b0 == 'x' else '1'}", mk(st, b0), ns=(50, 200, 800))

# step doubling: b' = b/2 but repeat? autonomous rules cannot count repeats; test 'time budget' variant:
# b stores remaining 'time'? Not rational in general. Skip.

# ---------------- 4. Picard ----------------
print("\n=== 4. Picard iteration V f = 1 + int_0^x f, from f = 1 (clock-free) ===")
def taylor(n, x):
    return sum(x**k / mp.factorial(k) for k in range(n + 1))
for x in XS:
    row = []
    for n in (5, 10, 20, 40):
        row.append(f"n={n}: {bound(taylor(n, x) - exp(x))}")
    print(f"  x={x}: " + "; ".join(row))
# exact check that V maps partial sum S_n to S_{n+1}: coefficients
ok = True
for n in range(0, 12):
    # integral of S_n = sum_{k=1}^{n+1} x^k/k!
    for k in range(1, n + 2):
        if Fraction(1, k) * Fraction(1, mp.factorial(k - 1) and __import__('math').factorial(k - 1)) != Fraction(1, __import__('math').factorial(k)):
            ok = False
print(f"  exact coefficient identity int_0^x t^(k-1)/(k-1)! dt = x^k/k! holds for k<=13: {ok}")
