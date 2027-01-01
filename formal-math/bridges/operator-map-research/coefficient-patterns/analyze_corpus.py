#!/usr/bin/env python3
"""Analyze support, RHS factorizations, 2/3-adic valuations, and structure across the 78-equation corpus."""
import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import sympy as sp

OUT = "/workspace/research/coefficient-patterns"
corpus = [json.loads(l) for l in open(f"{OUT}/corpus.jsonl") if l.strip()]
print(f"Loaded {len(corpus)} verified equations from corpus.jsonl\n")

# 1. Homogeneity & support statistics
cantor_homog = sum(1 for e in corpus if "cantor" in e["seed"] and e["n_nonzero_rhs"] == 0)
cantor_tot = sum(1 for e in corpus if "cantor" in e["seed"])
takagi_inhomog = sum(1 for e in corpus if "takagi" in e["seed"] and e["n_nonzero_rhs"] > 0)
takagi_tot = sum(1 for e in corpus if "takagi" in e["seed"])
print(f"Cantor homogeneous: {cantor_homog}/{cantor_tot}")
print(f"Takagi inhomogeneous: {takagi_inhomog}/{takagi_tot}")

# Sparsity
sparsities = [Fraction(e["n_nonzero_lhs"] + e["n_nonzero_rhs"], e["cols"]) for e in corpus]
print(f"Sparsity (nonzero/cols): min={min(sparsities)}, max={max(sparsities)}, median={sorted(sparsities)[len(sparsities)//2]}")

# 2. Check LHS x-power valuation (common factor x^m in LHS)
print("\n=== LHS COMMON x^m FACTOR & RHS STRUCTURE ===")
x, E = sp.symbols("x E")
takagi_rhs_rows = []
lhs_x_min_counts = Counter()

for e in corpus:
    nz = e["nonzero_terms"]
    lhs = [t for t in nz if t["side"] == "lhs"]
    rhs = [t for t in nz if t["side"] == "rhs"]
    min_xk = min(t["x_power"] for t in lhs)
    max_xk = max(t["x_power"] for t in lhs)
    lhs_x_min_counts[("cantor" if "cantor" in e["seed"] else "takagi", min_xk)] += 1

    if rhs:
        rates = [Fraction(t["exp_rate"]) for t in nz if Fraction(t["exp_rate"]) != 0]
        d_lcm = 1
        for rt in rates: d_lcm = lcm(d_lcm, rt.denominator)
        g_num = 0
        for rt in rates: g_num = gcd(g_num, int(rt * d_lcm))
        base_rate = Fraction(g_num, d_lcm)

        rhs_poly = sp.Integer(0)
        for t in rhs:
            ep = int(Fraction(t["exp_rate"]) / base_rate)
            rhs_poly += sp.Integer(int(t["coeff"])) * (x ** t["x_power"]) * (E ** ep)
        # Constant-in-x part of RHS
        rhs_x0 = rhs_poly.subs(x, 0)
        # Check max power of (E - 1) dividing rhs_x0
        em1_pow = 0
        tmp = sp.expand(rhs_x0)
        while tmp != 0:
            q, rem = sp.div(tmp, E - 1, E)
            if rem == 0:
                em1_pow += 1
                tmp = q
            else:
                break
        # Check Taylor valuation of rhs_poly(x, exp(base_rate*x))!
        # Compute first 10 terms of rhs_poly(x, exp(base_rate*x))
        t_val = None
        for n in range(12):
            # coeff of x^n in sum c * x^k * (base_rate*x)^{n-k}/(n-k)!
            s = Fraction(0)
            for t in rhs:
                k = t["x_power"]
                if k <= n:
                    rt = Fraction(t["exp_rate"])
                    m = n - k
                    from math import factorial
                    s += Fraction(int(t["coeff"])) * (rt ** m) / factorial(m)
            if s != 0:
                t_val = n
                break
        takagi_rhs_rows.append((e["word"], str(base_rate), min_xk, max_xk, t_val, em1_pow, str(sp.factor(rhs_x0)), str(sp.factor(rhs_poly))))

print("LHS min x_power counts by (family, min_xk):", dict(sorted(lhs_x_min_counts.items())))
print(f"\nTakagi RHS analysis ({len(takagi_rhs_rows)} equations):")
for w, br, min_xk, max_xk, t_val, em1_pow, fac_x0, fac_all in takagi_rhs_rows:
    print(f"  {w:38s} | rate={br:4s} | lhs_x=[{min_xk},{max_xk}] | rhs_val={t_val} | (E-1)^{em1_pow} | rhs_x0={fac_x0}")

# 3. Check 2-adic and 3-adic valuations of coefficients in depth-1 & depth-2 equations
def vp(n, p):
    if n == 0: return None
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

print("\n=== PRIME FACTORIZATION OF COEFFICIENTS (smoothness check) ===")
smooth_23 = 0
other_primes = Counter()
for e in corpus:
    primes_in_eq = set()
    for t in e["nonzero_terms"]:
        n = abs(int(t["coeff"]))
        if n > 1:
            for p in sp.factorint(n):
                if p not in (2, 3):
                    primes_in_eq.add(p)
    if not primes_in_eq:
        smooth_23 += 1
    else:
        for p in primes_in_eq:
            other_primes[p] += 1
print(f"Equations with ONLY 2,3-smooth coefficients: {smooth_23}/{len(corpus)}")
print(f"Most common primes > 3 across corpus: {other_primes.most_common(15)}")

# 4. Print all depth-1 equations in full factored form
print("\n=== ALL DEPTH-1 EQUATIONS IN CORPUS ===")
for e in sorted(corpus, key=lambda z: z["word"]):
    if e.get("depth") != 1:
        continue
    nz = e["nonzero_terms"]
    rates = [Fraction(t["exp_rate"]) for t in nz if Fraction(t["exp_rate"]) != 0]
    d_lcm = 1
    for rt in rates: d_lcm = lcm(d_lcm, rt.denominator)
    g_num = 0
    for rt in rates: g_num = gcd(g_num, int(rt * d_lcm))
    base_rate = Fraction(g_num, d_lcm)
    print(f"\n  {e['word']} (prep={e['prep']}, r={e['r']}, E=exp({base_rate}*x))")
    lhs_grp = defaultdict(lambda: sp.Integer(0))
    rhs_poly = sp.Integer(0)
    for t in nz:
        ep = int(Fraction(t["exp_rate"]) / base_rate)
        term = sp.Integer(int(t["coeff"])) * (x ** t["x_power"]) * (E ** ep)
        if t["side"] == "lhs":
            lhs_grp[(t["deriv"], t["scale"])] += term
        else:
            rhs_poly += term
    for (deriv, sc) in sorted(lhs_grp, key=lambda k: (k[0], Fraction(k[1]))):
        print(f"    LHS [D^{deriv} S_{sc}]: {sp.factor(lhs_grp[(deriv, sc)])}")
    if rhs_poly != 0:
        print(f"    RHS: {sp.factor(rhs_poly)}")
