#!/usr/bin/env python3
"""Exact grouped verification of saved equations, using integer arithmetic."""
import sys, json, time, copy
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
from fractions import Fraction
from math import factorial, lcm
from collections import defaultdict
import verify_close as v

N = v.N

def check(eq, series):
    fps = series
    c = list(fps.coeffs)
    prep = []
    if fps.beta != 0:
        ratio = Fraction(1)
        cc = []
        for n, val in enumerate(c):
            if n > 0:
                ratio = ratio * (fps.beta + n) / n
            cc.append(val * ratio)
        c = cc
        prep.append(f"Gamma_unweight({fps.beta})")
    if "ogf" in eq["seed"]:
        c = [c[n] / factorial(n) for n in range(len(c))]
        prep.append("Borel")
    r = eq["r"]
    ds = [c[:N]]
    cur = c[:N+r+1]
    for _ in range(r):
        cur = [cur[n+1]*(n+1) for n in range(len(cur)-1)]
        ds.append(cur[:N])

    # Common denominator per exponential rate, summing integer contributions.
    terms_by_rate = defaultdict(list)
    scales = set()
    nonzero = 0
    for t in eq["terms"]:
        coef = Fraction(t["coeff"])
        if not coef:
            continue
        nonzero += 1
        if t["side"] == "lhs":
            scales.add(Fraction(t["scale"]))
        else:
            assert t["side"] == "rhs"
        terms_by_rate[Fraction(t["exp_rate"])].append((t, coef))

    def clear(a):
        d = 1
        for x in a:
            if x:
                d = lcm(d, x.denominator)
        return d, [x.numerator * (d // x.denominator) if x else 0 for x in a]

    dc, ci = clear(ds[0])
    # Derivatives are integer-weighted combinations of c.
    dsi = [ci]
    curi = c[:N+r+1]
    # Use full c denominator to preserve all derivative information.
    dfull, full = clear(curi)
    dsi = [full[:N]]
    for _ in range(r):
        full = [full[n+1]*(n+1) for n in range(len(full)-1)]
        dsi.append(full[:N])

    groups = {}
    for rt, terms in terms_by_rate.items():
        # Determine common denominator for this rate.
        # Scale each derivative/dilation once.
        h = defaultdict(int)
        denom = 1
        components = []
        for t, coef in terms:
            k = t["x_power"]
            if t["side"] == "lhs":
                pass
            components.append((t, coef, k))
        # Accumulate exact fractions by grouping identical (derivative, scale).
        grouped = defaultdict(lambda: [Fraction(0)]*N)
        rhs = [Fraction(0)]*N
        for t, coef, k in components:
            if t["side"] == "rhs":
                if k < N:
                    rhs[k] += coef
            else:
                grouped[(t["deriv"], Fraction(t["scale"]))][k] += coef if k < N else 0
        Dcoef = 1
        dilations = {}
        for (i, sc), poly in grouped.items():
            dil = [Fraction(0)]*N
            p = Fraction(1)
            for n in range(N):
                dil[n] = p
                p *= sc
            dilations[(i, sc)] = dil
        vals = list(rhs)
        for key, poly in grouped.items():
            pass
        # Compute h using fractions only after integer conversion of each component.
        # Each component: scale powers share denominator sc.denominator**(N-1).
        acc_parts = []
        D = 1
        dr, ri = clear(rhs)
        D = lcm(D, dr)
        scaled_parts = []
        for (i, sc), poly in grouped.items():
            dp, pi = clear(poly)
            # denominator of dilation = dscl
            # Build dilated derivative with one common denominator.
            sd = sc.denominator
            sn = sc.numerator
            top = sd ** (N-1)
            dilated = [0]*N
            for n in range(N):
                x = dsi[i][n]
                if x:
                    dilated[n] = x * (sn**n) * (sd**(N-1-n))
            out = [0]*N
            for k, pc in enumerate(pi):
                if pc:
                    for n in range(k, N):
                        if dilated[n-k]:
                            out[n] += pc * dilated[n-k]
            den = dp * top * dfull
            D = lcm(D, den)
            scaled_parts.append((den, out))
        total = [x * (D // dr) for x in ri]
        for den, out in scaled_parts:
            mult = D // den
            for n in range(N):
                if out[n]:
                    total[n] += out[n] * mult
        groups[rt] = (D, total)

    # Exponential convolution of grouped series.
    D_h = 1
    for D, _ in groups.values():
        D_h = lcm(D_h, D)
    H = {}
    maxbits = 0
    for rt, (D, a) in groups.items():
        m = D_h // D
        H[rt] = [x*m for x in a]

    # Reduce each group to smaller representation before convolution.
    from math import gcd
    reduced = {}
    for rt, a in H.items():
        gcdv = 0
        for x in a:
            if x:
                gcdv = gcd(gcdv, x)
                if gcdv == 1:
                    break
        if gcdv == 0:
            gcdv = 1
        reduced[rt] = (Fraction(gcdv, D_h), [x // gcdv for x in a])

    # E_rt[n] = rt**n / n!
    # Multiply residual by factorial(N-1) * common denominator.
    components = []
    common = 1
    for rt, (factor, a) in reduced.items():
        if rt == 0:
            # represent multiplication by 1 as coefficient 1 at degree 0
            e = [1] + [0]*(N-1)
            # Use the same factorial scaling for consistency below by treating separately.
            continue
        p, q = rt.numerator, rt.denominator
        # n! e_n = p**n / q**n
        # (N-1)! e_n = ((N-1)! / n!) * p**n / q**n
        fac = factorial(N-1)
        den_q = q**(N-1)
        e = [0]*N
        curf = 1
        for n in range(N):
            if n:
                curf *= n
            e[n] = (fac // curf) * p**n * q**(N-1-n)
        components.append((rt, factor / Fraction(fac * den_q), a, e))
    if Fraction(0) in reduced:
        factor, a = reduced[Fraction(0)]
        components.append((Fraction(0), factor, a, [1]+[0]*(N-1)))

    for _, f, _, _ in components:
        common = lcm(common, f.denominator)
    scaled = []
    for rt, f, a, e in components:
        ff = f * common
        assert ff.denominator == 1
        b = [x * ff.numerator for x in a]
        scaled.append((b,e))

    # Kronecker substitution: absolute coefficient bounds prevent carries.
    bound = 0
    for b,e in scaled:
        bound += min(N, max((j+1 for j in range(N) if b[j]), default=1)) * max(map(abs,b),default=0) * max(map(abs,e),default=0)
    width = bound.bit_length() + 3

    def pack(a, shift):
        buf = bytearray(len(a)*(width//8 + 1))
        # pack via divide and conquer to reduce quadratic behavior
        def rec(lo, hi):
            if hi-lo == 1:
                return a[lo]
            mid=(lo+hi)//2
            return rec(lo,mid) + (rec(mid,hi) << (width*(mid-lo)))
        return rec(0,len(a))

    packed = 0
    for b,e in scaled:
        packed += pack(b,0) * pack(e,0)

    mask = (1 << width) - 1
    # Search for nonzero low coefficients. Faster to inspect via bytes.
    def extract(value, lo, hi):
        if hi-lo == 1:
            x = value
            if x >> (width-1):
                x -= 1 << width
            return [x]
        mid=(lo+hi)//2
        bits=width*(mid-lo)
        low=value & ((1 << bits)-1)
        high=value >> bits
        # signed split: interpret high as arithmetic shift after sign correction is not direct.
        raise NotImplementedError

    # Use a byte-based extraction.
    coefficients = []
    first_bad = None
    # Extract in chunks through recursion accounting for two's complement.
    # All digits are biased? Use direct per-coefficient extraction; may be slow but small.
    value = packed
    if value < 0:
        # Make modulo 2**(width*N); lower N coefficients remain valid.
        value %= 1 << (width*N)
    def get(value, lo, hi, out):
        if not value:
            return
        if hi-lo == 1:
            x=value
            if x >> (width-1):
                x -= 1 << width
            if x:
                out.append(lo)
            return
        mid=(lo+hi)//2
        bits=width*(mid-lo)
        low=value & ((1 << bits)-1)
        high=value >> bits
        # Correct borrow caused by negative low half.
        if low >> (bits-1):
            low -= 1 << bits
            high += 1
        get(low,lo,mid,out)
        if not out:
            get(high,mid,hi,out)
    bad=[]
    get(value,0,N,bad)
    if bad:
        first_bad=bad[0]
    cols=eq["cols"]
    held=N-(cols+4)
    prep_ok=prep==eq["prep"]
    ok=first_bad is None and held>=20 and nonzero>0 and len(scales)>=2 and cols==len(eq["terms"])
    return {"word":eq["word"],"group":eq["group"],"ok":ok,"first_nonzero":first_bad,
            "N":N,"held_out":held,"scales":sorted(map(str,scales)),"prep_ok":prep_ok,
            "nonzero_coeffs":nonzero}
