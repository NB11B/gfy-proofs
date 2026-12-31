import json, math, statistics as st
from fractions import Fraction as F

def quart(v):
    v = sorted(v)
    if not v: return None
    q = st.quantiles(v, n=4, method="inclusive") if len(v) > 1 else [v[0]]*3
    return v[len(v)//2] if len(v) % 2 else F(v[len(v)//2 - 1]) + (F(v[len(v)//2]) - F(v[len(v)//2 - 1])) / 2, q[0], q[2], v[-1]

def fmt(x):
    if isinstance(x, F):
        return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, float):
        fr = F(x).limit_denominator(100)
        return str(fr) if fr.denominator != 1 else str(fr.numerator)
    return str(x)

def cell(v):
    if not v: return "-"
    m, q1, q3, mx = quart(v)
    return f"{fmt(m)} [{fmt(q1)}, {fmt(q3)}] ({fmt(mx)})"

def linfit(xs, ys):
    n = len(xs)
    mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    b = sxy/sxx; a = my - b*mx
    ss_res = sum((y - a - b*x)**2 for x, y in zip(xs, ys))
    ss_tot = sum((y-my)**2 for y in ys)
    r2 = 1 - ss_res/ss_tot if ss_tot > 0 else float("nan")
    return a, b, r2

def fits(points):
    # points: list of (n, value>0). power: log(value) = a + b log n ; exponential: log(value) = a + b n
    pts = [(n, v) for n, v in points if v > 0]
    if len(pts) < 3: return None
    ns = [p[0] for p in pts]; lv = [math.log(p[1]) for p in pts]
    a1, b1, r1 = linfit([math.log(n) for n in ns], lv)
    a2, b2, r2 = linfit(ns, lv)
    return dict(k=len(pts), power_exponent=b1, power_r2=r1, exp_rate_per_var=b2, exp_base_per_var=math.exp(b2), exp_r2=r2)

def load(fn):
    return [json.loads(l) for l in open(fn)]
