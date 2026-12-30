#!/usr/bin/env python3
"""
Deterministic evaluation of recursive operator schemes over the
36-tag Shadow Grammar catalog (Stage 3: Repetition & Recursion).

Provenance is not uniform. The origin field distinguishes:
  mechanical_grid
      S1, S4, and S6: systematic grids over declared catalog operators
      and the constants {1, -1, 2}.
  grid_over_hand_chosen_ingredients
      S2: a mechanical 5 x 2 x 15 grid, but the 15 term generators
      (factorial, Mercator, Leibniz, Basel, Wallis, arctan, ...) were
      chosen knowing the series they produce.
      S3: a mechanical 7 x 7 grid, but harm and geom were added as
      derived ingredients knowing they produce AHM, AGM, and GHM.
  hand_written_candidate
      S5a relaxation steps and S5b Newton steps, each written
      individually, and the two previously hand-added S2 routes
      (shadow e-enclosure and the Machin-style pi series).
The evaluation of each filling is deterministic. The candidate lists
are not all mechanical discoveries.

No random sampling, no probabilistic framing. Exact Fraction arithmetic is used
for every rational scheme; IEEE 754 float64 is used for transcendental catalog
operators and explicitly tagged as numerical_only unless backed by a verified
Lean 4 theorem in OperatorMapRecursion.lean.
"""

from __future__ import annotations
import csv
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

OUT_DIR = Path(__file__).resolve().parent

# ---------------------------------------------------------------------------
# 1. Exact rational & float catalog operator evaluators
# ---------------------------------------------------------------------------

def rat_bin(name: str, a: Fraction, b: Fraction) -> Optional[Fraction]:
    if name == "add":
        return a + b
    if name == "sub":
        return a - b
    if name == "mul":
        return a * b
    if name == "div":
        return None if b == 0 else a / b
    if name == "avg":
        return (a + b) / 2
    if name == "harm":
        if a == 0 or b == 0 or (a + b) == 0:
            return None
        return Fraction(2, 1) * a * b / (a + b)
    raise ValueError(f"Unknown rational binary op: {name}")

def rat_un(name: str, a: Fraction) -> Optional[Fraction]:
    if name == "inv":
        return None if a == 0 else Fraction(1, 1) / a
    if name == "half":
        return a / 2
    if name == "minus":
        return -a
    if name == "sqr":
        return a * a
    raise ValueError(f"Unknown rational unary op: {name}")

def flt_un(name: str, x: float) -> Optional[float]:
    try:
        if not math.isfinite(x):
            return None
        if name == "inv":
            return None if x == 0.0 else 1.0 / x
        if name == "half":
            return 0.5 * x
        if name == "minus":
            return -x
        if name == "sqr":
            return float("inf") if abs(x) > 1e150 else x * x
        if name == "exp":
            if x > 700.0:
                return float("inf")
            if x < -745.0:
                return 0.0
            return math.exp(x)
        if name == "ln":
            return None if x <= 0.0 else math.log(x)
        if name == "sqrt":
            return None if x < 0.0 else math.sqrt(x)
        if name == "sigma":
            if x > 700.0:
                return 1.0
            if x < -700.0:
                return 0.0
            return 1.0 / (1.0 + math.exp(-x))
        if name == "sin":
            return math.sin(x)
        if name == "cos":
            return math.cos(x)
        if name == "tan":
            c = math.cos(x)
            return None if abs(c) < 1e-14 else math.tan(x)
        if name == "arcsin":
            return None if (x < -1.0 or x > 1.0) else math.asin(x)
        if name == "arccos":
            return None if (x < -1.0 or x > 1.0) else math.acos(x)
        if name == "arctan":
            return math.atan(x)
        if name == "sinh":
            return float("inf") if abs(x) > 700.0 else math.sinh(x)
        if name == "cosh":
            return float("inf") if abs(x) > 700.0 else math.cosh(x)
        if name == "tanh":
            return math.tanh(x)
        if name == "arsinh":
            return math.asinh(x)
        if name == "arcosh":
            return None if x < 1.0 else math.acosh(x)
        if name == "artanh":
            return None if (x <= -1.0 or x >= 1.0) else math.atanh(x)
    except (OverflowError, ValueError, ZeroDivisionError):
        return None
    raise ValueError(f"Unknown unary op: {name}")

def flt_bin(name: str, a: float, b: float) -> Optional[float]:
    try:
        if not (math.isfinite(a) and math.isfinite(b)):
            return None
        if name == "add":
            return a + b
        if name == "sub":
            return a - b
        if name == "mul":
            return a * b
        if name == "div":
            return None if b == 0.0 else a / b
        if name == "avg":
            return 0.5 * (a + b)
        if name == "harm":
            if a == 0.0 or b == 0.0 or (a + b) == 0.0:
                return None
            return 2.0 * a * b / (a + b)
        if name == "geom":
            p = a * b
            return None if p < 0.0 else math.sqrt(p)
    except (OverflowError, ValueError, ZeroDivisionError):
        return None
    raise ValueError(f"Unknown binary op: {name}")

# ---------------------------------------------------------------------------
# 2. Deterministic trajectory classifiers
# ---------------------------------------------------------------------------

def classify_rat_seq(seq: List[Optional[Fraction]], max_steps: int) -> Tuple[str, str, str]:
    for i, v in enumerate(seq):
        if v is None:
            return ("refused", f"refused_at_step_{i}", "REFUSED")
    seen: Dict[Fraction, int] = {}
    for i, v in enumerate(seq):
        assert v is not None
        if v in seen:
            pre = seen[v]
            per = i - pre
            if per == 1:
                return ("closed_form", f"constant_from_step_{pre}_val_{v}", str(v))
            return ("periodic", f"period_{per}_preperiod_{pre}", str(seq[-1]))
        seen[v] = i
    last = float(seq[-1])
    prev = float(seq[-2])
    if abs(last) > 1e12 or (abs(last) > 1e6 and abs(last) > 1.5 * max(1.0, abs(prev))):
        return ("divergent", "unbounded_growth", f"{last:.6g}")
    tail_diffs = [abs(float(seq[k]) - float(seq[k - 1])) for k in range(len(seq) - 5, len(seq))]
    if max(tail_diffs) < 1e-10:
        return ("convergent", f"approx_limit_{last:.12g}", f"{last:.12g}")
    if tail_diffs[-1] < 0.99 * tail_diffs[0] and max(tail_diffs) < 5e-2:
        return ("convergent", f"slow_convergent_near_{last:.8g}", f"{last:.8g}")
    mags = [abs(float(v)) for v in seq[-6:]]
    if all(mags[i + 1] > mags[i] + 1e-9 for i in range(5)) and mags[-1] > 10.0:
        return ("divergent", "monotone_unbounded", f"{last:.6g}")
    return ("undetermined", f"no_cycle_or_limit_in_{max_steps}_steps", f"{last:.6g}")

def classify_flt_seq(seq: List[Optional[float]], max_steps: int) -> Tuple[str, str, str]:
    for i, v in enumerate(seq):
        if v is None:
            return ("refused", f"refused_at_step_{i}", "REFUSED")
        if not math.isfinite(v) or abs(v) > 1e100:
            return ("divergent", f"overflow_at_step_{i}", "INF")
    vals: List[float] = [v for v in seq if v is not None]
    for per in range(1, 7):
        if len(vals) >= 20 and all(abs(vals[-1 - k] - vals[-1 - k - per]) < 1e-12 for k in range(per * 2)):
            if per == 1:
                if abs(vals[2] - vals[1]) < 1e-14:
                    return ("closed_form", f"constant_val_{vals[-1]:.12g}", f"{vals[-1]:.12g}")
                return ("convergent", f"approx_limit_{vals[-1]:.12g}", f"{vals[-1]:.12g}")
            return ("periodic", f"period_{per}", f"{vals[-1]:.12g}")
    last = vals[-1]
    tail_diffs = [abs(vals[k] - vals[k - 1]) for k in range(len(vals) - 5, len(vals))]
    if max(tail_diffs) < 1e-9:
        return ("convergent", f"approx_limit_{last:.12g}", f"{last:.12g}")
    if tail_diffs[-1] < 0.995 * tail_diffs[0] and max(tail_diffs) < 5e-2:
        return ("convergent", f"slow_convergent_near_{last:.8g}", f"{last:.8g}")
    mags = [abs(v) for v in vals[-6:]]
    if all(mags[i + 1] > mags[i] + 1e-9 for i in range(5)) and mags[-1] > 10.0:
        return ("divergent", "monotone_unbounded", f"{last:.6g}")
    return ("undetermined", f"no_cycle_or_limit_in_{max_steps}_steps", f"{last:.6g}")

# ---------------------------------------------------------------------------
# 3. Run all 6 recursive schemes
# ---------------------------------------------------------------------------

UNARY_OPS = [
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
]
RAT_UNARY = {"inv", "half", "minus", "sqr"}
RAT_BINARY = ["add", "sub", "mul", "div", "avg"]
CONSTS = [("1", Fraction(1, 1)), ("-1", Fraction(-1, 1)), ("2", Fraction(2, 1))]

fillings: List[Dict[str, Any]] = []
routes: List[Dict[str, Any]] = []
fid = 0

def add_filling(
    scheme: str,
    expr: str,
    used_ops: List[str],
    seed_desc: str,
    exact_rat: bool,
    outcome: str,
    detail: str,
    sample_end: str,
    closed_form_rule: str = "",
    target_reached: str = "",
    origin: str = "mechanical_grid",
    evidence_level: str = "numerical_only",
    lean_theorem: str = "",
    duplicate_of: str = "",
) -> None:
    global fid
    if evidence_level == "proved_lean" and not lean_theorem:
        raise ValueError(f"proved_lean without lean_theorem for {expr}")
    fid += 1
    fillings.append({
        "id": fid,
        "scheme": scheme,
        "origin": origin,
        "duplicate_of": duplicate_of,
        "expr": expr,
        "used_ops": ";".join(sorted(set(used_ops))),
        "seed": seed_desc,
        "exact_rational": exact_rat,
        "outcome": outcome,
        "detail": detail,
        "sample_end": sample_end,
        "closed_form_rule": closed_form_rule,
        "target_reached": target_reached,
        "evidence_level": evidence_level,
        "lean_theorem": lean_theorem,
    })

# --- SCHEME S1: iter_unary (50 fillings) ---
S1_SEED_RAT = Fraction(2, 1)

S1_PROVED: Dict[str, Tuple[str, str, str]] = {
    "inv(a)": ("periodic", "a_{2k} = a_0, a_{2k+1} = 1/a_0 (a_0 != 0)", "iter_inv_period2"),
    "half(a)": ("closed_form", "a_n = a_0 / 2^n -> 0", "iter_half_closed;iter_half_tendsto_zero"),
    "minus(a)": ("periodic", "a_{2k} = a_0, a_{2k+1} = -a_0", "iter_minus_period2"),
    "sqr(a)": ("closed_form", "a_n = a_0^(2^n); -> 0 for |a_0|<1", "iter_sqr_closed;iter_sqr_tendsto_zero"),
    "sqrt(a)": ("closed_form", "a_n = a_0^(1/2^n) -> 1 (a_0 > 0)", "iter_sqrt_closed;iter_sqrt_tendsto_one"),
}

for op in UNARY_OPS:
    expr = f"{op}(a)"
    if op in RAT_UNARY:
        seq_r: List[Optional[Fraction]] = [S1_SEED_RAT]
        for _ in range(16):
            cur = seq_r[-1]
            nxt = None if cur is None else rat_un(op, cur)
            seq_r.append(nxt)
            if nxt is None or abs(nxt.numerator) > 10**60:
                break
        out, det, end_s = classify_rat_seq(seq_r, 16)
        cf, ev, thm = "", "exact_rational_symbolic", ""
        if expr in S1_PROVED:
            out, cf, thm = S1_PROVED[expr]
            ev = "proved_lean"
        add_filling("S1_iter_unary", expr, [op], "a0=2 (symbolic x)", True, out, det, end_s, cf, "", "enumerated", ev, thm)
    else:
        seed = 2.0 if op == "arcosh" else 0.5
        seq_f: List[Optional[float]] = [seed]
        for _ in range(120):
            cur = seq_f[-1]
            nxt = None if cur is None else flt_un(op, cur)
            seq_f.append(nxt)
            if nxt is None or not math.isfinite(nxt):
                break
        out, det, end_s = classify_flt_seq(seq_f, 120)
        cf, ev, thm = "", "numerical_only", ""
        if expr in S1_PROVED:
            out, cf, thm = S1_PROVED[expr]
            ev = "proved_lean"
        add_filling("S1_iter_unary", expr, [op], f"a0={seed}", False, out, det, end_s, cf, "", "enumerated", ev, thm)

for b in RAT_BINARY:
    for cname, cval in CONSTS:
        for side in ("left", "right"):
            expr = f"{b}({cname}, a)" if side == "left" else f"{b}(a, {cname})"
            seq_r = [S1_SEED_RAT]
            for _ in range(25):
                cur = seq_r[-1]
                if cur is None:
                    nxt = None
                else:
                    nxt = rat_bin(b, cval, cur) if side == "left" else rat_bin(b, cur, cval)
                seq_r.append(nxt)
                if nxt is None or abs(nxt.numerator) > 10**60 or abs(nxt.denominator) > 10**60:
                    break
            out, det, end_s = classify_rat_seq(seq_r, 25)
            cf, ev, thm = "", "proved_lean", ""
            if b == "add":
                out, cf, thm = "closed_form", f"a_n = a_0 + n*({cname})", "iter_add_c_closed"
            elif b == "sub" and side == "right":
                out, cf, thm = "closed_form", f"a_n = a_0 - n*({cname})", "iter_sub_right_closed"
            elif b == "sub" and side == "left":
                out, cf, thm = "periodic", f"a_{{2k}} = a_0, a_{{2k+1}} = {cname} - a_0 (period 2)", "iter_sub_left_period2"
            elif b == "mul":
                if cval == 1:
                    out, cf, thm = "closed_form", "a_n = 1^n * a_0 = a_0", "iter_mul_c_closed"
                elif cval == -1:
                    out, cf, thm = "periodic", "a_n = (-1)^n * a_0 (period 2)", "iter_mul_c_closed"
                else:
                    out, cf, thm = "closed_form", f"a_n = ({cname})^n * a_0", "iter_mul_c_closed"
            elif b == "div" and side == "right":
                if cval == 1:
                    out, cf, thm = "closed_form", "a_n = a_0 / 1^n = a_0", "iter_div_right_closed"
                elif cval == -1:
                    out, cf, thm = "periodic", "a_n = a_0 / (-1)^n (period 2)", "iter_div_right_closed"
                else:
                    out, cf, thm = "closed_form", f"a_n = a_0 / ({cname})^n -> 0", "iter_div_right_closed"
            elif b == "div" and side == "left":
                out, cf, thm = "periodic", f"a_{{2k}} = a_0, a_{{2k+1}} = ({cname})/a_0 (period 2, a_0 != 0)", "iter_div_left_period2"
            elif b == "avg":
                out, cf, thm = "closed_form", f"a_n = {cname} + (a_0 - {cname}) / 2^n -> {cname}", "iter_avg_c_closed;iter_avg_c_tendsto"
            add_filling("S1_iter_unary", expr, [b], "a0=2 (symbolic x)", True, out, det, end_s, cf, "", "enumerated", ev, thm)

# --- SCHEME S2: accum_range (5 accumulators x 2 seeds x 15 term generators = 150 fillings) ---
def gen_terms(name: str, N: int, x: Fraction = Fraction(1, 2)) -> List[Fraction]:
    terms: List[Fraction] = []
    if name == "const_1":
        return [Fraction(1, 1)] * N
    if name == "const_2":
        return [Fraction(2, 1)] * N
    if name == "geom_half":
        t = Fraction(1, 1)
        for _ in range(N):
            terms.append(t); t /= 2
        return terms
    if name == "geom_neg_half":
        t = Fraction(1, 1)
        for _ in range(N):
            terms.append(t); t = -t / 2
        return terms
    if name == "geom_two":
        t = Fraction(1, 1)
        for _ in range(N):
            terms.append(t); t *= 2
        return terms
    if name == "fact_inv":
        t = Fraction(1, 1)
        for k in range(N):
            terms.append(t); t = t / (k + 1)
        return terms
    if name == "fact_alt_inv":
        t = Fraction(1, 1)
        for k in range(N):
            terms.append(t); t = -t / (k + 1)
        return terms
    if name == "fact_x":
        t = Fraction(1, 1)
        for k in range(N):
            terms.append(t); t = t * x / (k + 1)
        return terms
    if name == "harm_pos":
        return [Fraction(1, k + 1) for k in range(N)]
    if name == "harm_alt":
        return [Fraction((-1) ** k, k + 1) for k in range(N)]
    if name == "log_one_sub_x":
        p = x
        for k in range(N):
            terms.append(p / (k + 1)); p *= x
        return terms
    if name == "odd_alt":
        return [Fraction((-1) ** k, 2 * k + 1) for k in range(N)]
    if name == "sq_inv":
        return [Fraction(1, (k + 1) ** 2) for k in range(N)]
    if name == "wallis_factor":
        return [Fraction(4 * (k + 1) ** 2, 4 * (k + 1) ** 2 - 1) for k in range(N)]
    if name == "arctan_x":
        p = x; x2 = x * x
        for k in range(N):
            terms.append(Fraction((-1) ** k, 2 * k + 1) * p); p *= x2
        return terms
    raise ValueError(name)

TERM_GENS = [
    ("const_1", "1", []),
    ("const_2", "2", []),
    ("geom_half", "1/2^k", ["half"]),
    ("geom_neg_half", "(-1/2)^k", ["half", "minus"]),
    ("geom_two", "2^k", ["mul"]),
    ("fact_inv", "1/k!", ["add", "div"]),
    ("fact_alt_inv", "(-1)^k/k!", ["add", "div", "minus"]),
    ("fact_x", "x^k/k!", ["add", "div", "mul"]),
    ("harm_pos", "1/(k+1)", ["add", "div"]),
    ("harm_alt", "(-1)^k/(k+1)", ["add", "div", "minus"]),
    ("log_one_sub_x", "x^(k+1)/(k+1)", ["add", "div", "mul"]),
    ("odd_alt", "(-1)^k/(2k+1)", ["add", "div", "minus", "mul"]),
    ("sq_inv", "1/(k+1)^2", ["add", "div", "sqr"]),
    ("wallis_factor", "4(k+1)^2/(4(k+1)^2-1)", ["add", "sub", "mul", "div", "sqr"]),
    ("arctan_x", "(-1)^k*x^(2k+1)/(2k+1)", ["add", "div", "minus", "mul"]),
]

N_S2 = 24
for b in RAT_BINARY:
    for a0 in (Fraction(0, 1), Fraction(1, 1)):
        for tname, tdesc, tops in TERM_GENS:
            terms = gen_terms(tname, N_S2, Fraction(1, 2))
            seq_r: List[Optional[Fraction]] = [a0]
            for k in range(N_S2):
                cur = seq_r[-1]
                nxt = None if cur is None else rat_bin(b, cur, terms[k])
                seq_r.append(nxt)
                if nxt is None or abs(nxt.numerator) > 10**80 or abs(nxt.denominator) > 10**80:
                    break
            out, det, end_s = classify_rat_seq(seq_r, N_S2)
            cf, target, ev, thm = "", "", "numerical_only", ""

            if b == "add" and tname == "const_1":
                out, cf, ev, thm = "closed_form", f"A_n = {a0} + n", "proved_lean", "iter_add_c_closed"
            elif b == "add" and tname == "const_2":
                out, cf, ev, thm = "closed_form", f"A_n = {a0} + 2n", "proved_lean", "iter_add_c_closed"
            elif b == "sub" and tname == "const_1":
                out, cf, ev, thm = "closed_form", f"A_n = {a0} - n", "proved_lean", "iter_sub_right_closed"
            elif b == "sub" and tname == "const_2":
                out, cf, ev, thm = "closed_form", f"A_n = {a0} - 2n", "proved_lean", "iter_sub_right_closed"
            elif b == "mul" and a0 == 0:
                out, cf, ev = "closed_form", "A_n = 0", "exact_rational_symbolic"
            elif b == "div" and a0 == 0:
                out, cf, ev = "closed_form", "A_n = 0 (all terms nonzero)", "exact_rational_symbolic"
            elif b == "mul" and a0 == 1 and tname == "const_1":
                out, cf, ev, thm = "closed_form", "A_n = 1", "proved_lean", "iter_mul_c_closed"
            elif b == "mul" and a0 == 1 and tname == "const_2":
                out, cf, ev, thm = "closed_form", "A_n = 2^n", "proved_lean", "iter_mul_c_closed"
            elif b == "div" and a0 == 1 and tname == "const_1":
                out, cf, ev, thm = "closed_form", "A_n = 1", "proved_lean", "iter_div_right_closed"
            elif b == "div" and a0 == 1 and tname == "const_2":
                out, cf, ev, thm = "closed_form", "A_n = 1/2^n -> 0", "proved_lean", "iter_div_right_closed"
            elif b == "add" and a0 == 0 and tname == "geom_half":
                out, cf, ev, thm = "closed_form", "A_n = 2 - 2*(1/2)^n -> 2", "proved_lean", "accum_geom_half_closed;accum_geom_half_tendsto"
            elif b == "add" and a0 == 1 and tname == "geom_half":
                out, cf, ev = "closed_form", "A_n = 3 - 2*(1/2)^n -> 3", "exact_rational_symbolic"
            elif b == "add" and a0 == 0 and tname == "geom_neg_half":
                out, cf, ev, thm = "closed_form", "A_n = (2/3)*(1 - (-1/2)^n) -> 2/3", "proved_lean", "accum_geom_neg_half_closed"
            elif b == "add" and a0 == 1 and tname == "geom_neg_half":
                out, cf, ev = "closed_form", "A_n = 1 + (2/3)*(1 - (-1/2)^n) -> 5/3", "exact_rational_symbolic"
            elif b == "add" and a0 == 0 and tname == "geom_two":
                out, cf, ev, thm = "closed_form", "A_n = 2^n - 1", "proved_lean", "accum_geom_two_closed"
            elif b == "add" and a0 == 1 and tname == "geom_two":
                out, cf, ev = "closed_form", "A_n = 2^n", "exact_rational_symbolic"
            elif b == "add" and a0 == 0 and tname == "fact_inv":
                out, cf, target, ev, thm = "convergent", "A_n = sum_{k=0}^{n-1} 1/k! -> e", "e", "proved_lean", "accum_e_series_tendsto"
            elif b == "add" and a0 == 0 and tname == "fact_alt_inv":
                out, cf, target, ev, thm = "convergent", "A_n = sum_{k=0}^{n-1} (-1)^k/k! -> 1/e", "inv(e)", "proved_lean", "accum_inv_e_series_tendsto"
            elif b == "add" and a0 == 0 and tname == "fact_x":
                out, cf, target, ev, thm = "convergent", "A_n = sum_{k=0}^{n-1} x^k/k! -> exp(x)", "exp", "proved_lean", "accum_exp_series_tendsto"
            elif b == "add" and a0 == 0 and tname == "harm_pos":
                out, cf, ev, thm = "divergent", "Harmonic series sum 1/(k+1) -> +inf", "proved_lean", "accum_harmonic_diverges"
            elif b == "add" and a0 == 1 and tname == "harm_pos":
                out, cf, ev = "divergent", "1 + Harmonic series -> +inf", "exact_rational_symbolic"
            elif b == "add" and a0 == 0 and tname == "harm_alt":
                out, cf, target, ev = "convergent", "Alternating harmonic series -> ln(2)", "ln(2)", "numerical_only"
            elif b == "add" and a0 == 0 and tname == "log_one_sub_x":
                out, cf, target, ev, thm = "convergent", "Mercator series sum x^(k+1)/(k+1) -> -ln(1-x) (|x|<1); at x=1/2 -> ln(2)", "ln", "proved_lean", "accum_log_one_sub_tendsto;accum_log2_geom_tendsto"
            elif b == "add" and a0 == 0 and tname == "odd_alt":
                out, cf, target, ev = "convergent", "Leibniz series -> pi/4", "pi", "numerical_only"
            elif b == "add" and a0 == 0 and tname == "sq_inv":
                out, cf, target, ev = "convergent", "Basel series -> pi^2/6", "pi", "numerical_only"
            elif b == "mul" and a0 == 1 and tname == "wallis_factor":
                out, cf, target, ev = "convergent", "Wallis product -> pi/2", "pi", "numerical_only"
            elif b == "add" and a0 == 0 and tname == "arctan_x":
                out, cf, target, ev = "convergent", "Gregory-Leibniz series -> arctan(x) (|x| <= 1)", "arctan", "numerical_only"
            elif b == "mul" and a0 == 1 and tname == "harm_pos":
                out, cf, ev = "closed_form", "A_n = 1/n! -> 0", "exact_rational_symbolic"
            elif b == "div" and a0 == 1 and tname == "harm_pos":
                out, cf, ev = "closed_form", "A_n = n!", "exact_rational_symbolic"

            expr = f"fold({b}, a0={a0}, t_k={tdesc})"
            add_filling("S2_accum_range", expr, [b] + tops, f"a0={a0}" + (", x=1/2" if "x" in tdesc else ""), True, out, det, end_s, cf, target, "enumerated", ev, thm)

# --- SCHEME S3: coupled_2var (7 x 7 = 49 fillings) ---
S3_OPS = ["add", "sub", "mul", "div", "avg", "harm", "geom"]
S3_OP_DEPS = {
    "add": ["add"], "sub": ["sub"], "mul": ["mul"], "div": ["div"], "avg": ["avg"],
    "harm": ["add", "avg", "div", "inv", "mul"], "geom": ["mul", "sqrt"],
}

for b1 in S3_OPS:
    for b2 in S3_OPS:
        is_rat = (b1 != "geom" and b2 != "geom")
        used = S3_OP_DEPS[b1] + S3_OP_DEPS[b2]
        expr = f"(a, b) -> ({b1}(a, b), {b2}(a, b))"
        if is_rat:
            a_r, b_r = Fraction(2, 1), Fraction(1, 1)
            seq_a: List[Optional[Fraction]] = [a_r]
            seq_b: List[Optional[Fraction]] = [b_r]
            for _ in range(18):
                if a_r is None or b_r is None:
                    break
                na = rat_bin(b1, a_r, b_r)
                nb = rat_bin(b2, a_r, b_r)
                a_r, b_r = na, nb
                seq_a.append(a_r); seq_b.append(b_r)
                if a_r is None or b_r is None:
                    break
                if max(abs(a_r.numerator), abs(a_r.denominator), abs(b_r.numerator), abs(b_r.denominator)) > 10**60:
                    break
            if any(v is None for v in seq_a) or any(v is None for v in seq_b):
                out, det, end_s = "refused", "refused_in_coupled_step", "REFUSED"
            else:
                pairs = list(zip(seq_a, seq_b))
                seen_p: Dict[Tuple[Optional[Fraction], Optional[Fraction]], int] = {}
                cycled = False
                for i, p in enumerate(pairs):
                    if p in seen_p:
                        pre = seen_p[p]; per = i - pre
                        if per == 1:
                            out, det, end_s = "closed_form", f"fixed_pair_from_step_{pre}", f"({p[0]}, {p[1]})"
                        else:
                            out, det, end_s = "periodic", f"period_{per}_preperiod_{pre}", f"({pairs[-1][0]}, {pairs[-1][1]})"
                        cycled = True
                        break
                    seen_p[p] = i
                if not cycled:
                    oa, da, ea = classify_rat_seq(seq_a, 18)
                    ob, db, eb = classify_rat_seq(seq_b, 18)
                    if oa == "convergent" and ob == "convergent":
                        out, det, end_s = "convergent", f"a:{da}; b:{db}", f"({ea}, {eb})"
                    elif oa == "divergent" or ob == "divergent":
                        out, det, end_s = "divergent", f"a:{da}; b:{db}", f"({ea}, {eb})"
                    else:
                        out, det, end_s = "undetermined", f"a:{da}; b:{db}", f"({ea}, {eb})"
        else:
            a_f: Optional[float] = 2.0
            b_f: Optional[float] = 1.0
            seq_af: List[Optional[float]] = [a_f]
            seq_bf: List[Optional[float]] = [b_f]
            for _ in range(40):
                if a_f is None or b_f is None:
                    break
                na = flt_bin(b1, a_f, b_f)
                nb = flt_bin(b2, a_f, b_f)
                a_f, b_f = na, nb
                seq_af.append(a_f); seq_bf.append(b_f)
                if a_f is None or b_f is None or not (math.isfinite(a_f) and math.isfinite(b_f)):
                    break
            oa, da, ea = classify_flt_seq(seq_af, 40)
            ob, db, eb = classify_flt_seq(seq_bf, 40)
            if oa == "refused" or ob == "refused":
                out, det, end_s = "refused", f"a:{da}; b:{db}", "REFUSED"
            elif oa == "divergent" or ob == "divergent":
                out, det, end_s = "divergent", f"a:{da}; b:{db}", f"({ea}, {eb})"
            elif oa == "closed_form" and ob == "closed_form":
                out, det, end_s = "closed_form", f"a:{da}; b:{db}", f"({ea}, {eb})"
            elif oa == "convergent" and ob == "convergent":
                out, det, end_s = "convergent", f"a:{da}; b:{db}", f"({ea}, {eb})"
            elif oa == "periodic" and ob == "periodic":
                out, det, end_s = "periodic", f"a:{da}; b:{db}", f"({ea}, {eb})"
            else:
                out, det, end_s = "undetermined", f"a:{da}; b:{db}", f"({ea}, {eb})"

        cf, target, thm = "", "", ""
        ev = "exact_rational_symbolic" if is_rat and out in ("closed_form", "periodic", "refused") else "numerical_only"
        if b1 == "avg" and b2 == "harm":
            out, cf, target, ev, thm = "convergent", "Arithmetic-Harmonic Mean: a_n*b_n = a_0*b_0; a_n, b_n -> sqrt(a_0*b_0)", "sqrt", "proved_lean", "ahm_pos_and_prod;ahm_tendsto_sqrt"
        elif b1 == "harm" and b2 == "avg":
            out, cf, target, ev = "convergent", "Symmetric AHM (swapped pair) -> sqrt(a_0*b_0)", "sqrt", "numerical_only"
        elif b1 == "avg" and b2 == "geom":
            out, cf, target, ev, thm = "convergent", "Gauss Arithmetic-Geometric Mean M(a_0, b_0) (non-elementary elliptic limit)", "AGM (beyond catalog)", "proved_lean", "agm_bounds;agm_converges"
        elif b1 == "geom" and b2 == "avg":
            out, cf, target, ev = "convergent", "Symmetric AGM (swapped pair) -> M(a_0, b_0)", "AGM (beyond catalog)", "numerical_only"
        elif {b1, b2} == {"harm", "geom"}:
            out, cf, target, ev = "convergent", "Geometric-Harmonic Mean = 1 / AGM(1/a_0, 1/b_0)", "GHM (beyond catalog)", "numerical_only"
        elif b1 == "add" and b2 == "sub":
            out, cf, ev, thm = "closed_form", "(a_{2k}, b_{2k}) = (2^k a_0, 2^k b_0)", "proved_lean", "coupled_add_sub_even"
        elif b1 == "avg" and b2 == "avg":
            out, cf, ev = "closed_form", "(a_n, b_n) = (avg(a_0, b_0), avg(a_0, b_0)) for n >= 1", "exact_rational_symbolic"
        elif b1 == "harm" and b2 == "harm":
            out, cf, ev = "closed_form", "(a_n, b_n) = (harm(a_0, b_0), harm(a_0, b_0)) for n >= 1", "exact_rational_symbolic"
        elif b1 == "geom" and b2 == "geom":
            out, cf, ev = "closed_form", "(a_n, b_n) = (sqrt(a_0*b_0), sqrt(a_0*b_0)) for n >= 1", "exact_rational_symbolic"

        add_filling("S3_coupled_2var", expr, used, "(a0, b0)=(2, 1)", is_rat, out, det, end_s, cf, target, "enumerated", ev, thm)

# --- SCHEME S4: cont_frac / Mobius (54 constant + 6 parametric = 60 fillings) ---
for b1 in ("add", "sub", "avg"):
    for b2 in ("div", "mul"):
        for c1n, c1v in CONSTS:
            for c2n, c2v in CONSTS:
                expr = f"{b1}({c1n}, {b2}({c2n}, a))"
                seq_r: List[Optional[Fraction]] = [Fraction(2, 1)]
                for _ in range(30):
                    cur = seq_r[-1]
                    if cur is None:
                        nxt = None
                    else:
                        mid = rat_bin(b2, c2v, cur)
                        nxt = None if mid is None else rat_bin(b1, c1v, mid)
                    seq_r.append(nxt)
                    if nxt is None or abs(nxt.numerator) > 10**60 or abs(nxt.denominator) > 10**60:
                        break
                out, det, end_s = classify_rat_seq(seq_r, 30)
                cf, target, thm = "", "", ""
                ev = "exact_rational_symbolic" if out in ("closed_form", "periodic", "refused") else "numerical_only"
                if expr == "add(1, div(1, a))":
                    out, cf, target, ev, thm = "convergent", "Fibonacci continued fraction -> phi = (1+sqrt(5))/2", "sqrt(5)", "proved_lean", "cf_golden_tendsto"
                elif expr == "add(2, div(1, a))":
                    out, cf, target, ev, thm = "convergent", "Pell continued fraction -> 1 + sqrt(2)", "sqrt(2)", "proved_lean", "cf_silver_tendsto"
                elif expr == "sub(1, div(1, a))":
                    out, cf, ev, thm = "periodic", "Mobius order-3 cycle: a -> 1 - 1/a -> 1/(1-a) -> a (period 3)", "proved_lean", "mobius_sub1_div1_period3"
                elif expr == "sub(-1, div(1, a))":
                    out, cf, ev, thm = "periodic", "Mobius order-3 cycle: a -> -1 - 1/a -> -1/(1+a) -> a (period 3)", "proved_lean", "mobius_sub_neg1_div1_period3"
                elif expr == "add(1, div(-1, a))":
                    out, cf, ev = "periodic", "Equivalent to 1 - 1/a (period 3)", "exact_rational_symbolic"
                elif expr == "add(-1, div(-1, a))":
                    out, cf, ev = "periodic", "Equivalent to -1 - 1/a (period 3)", "exact_rational_symbolic"
                elif expr == "sub(2, div(1, a))":
                    out, cf, ev, thm = "closed_form", "From a_0=2: a_n = (n+2)/(n+1) -> 1", "proved_lean", "mobius_sub2_div1_closed;mobius_sub2_div1_tendsto_one"
                add_filling("S4_cont_frac", expr, [b1, b2], "a0=2", True, out, det, end_s, cf, target, "enumerated", ev, thm)

for b1 in ("add", "sub", "avg"):
    for c1n, c1v in (("1", Fraction(1, 1)), ("2", Fraction(2, 1))):
        expr = f"{b1}({c1n}, div(x, a))"
        xval = Fraction(2, 1)
        seq_r = [Fraction(2, 1)]
        for _ in range(30):
            cur = seq_r[-1]
            if cur is None:
                nxt = None
            else:
                mid = rat_bin("div", xval, cur)
                nxt = None if mid is None else rat_bin(b1, c1v, mid)
            seq_r.append(nxt)
            if nxt is None or abs(nxt.numerator) > 10**60 or abs(nxt.denominator) > 10**60:
                break
        out, det, end_s = classify_rat_seq(seq_r, 30)
        cf, target = "", ""
        if expr == "add(1, div(x, a))":
            cf, target = "Converges to (1 + sqrt(1 + 4x))/2 for x > 0", "sqrt"
        elif expr == "add(2, div(x, a))":
            cf, target = "Converges to 1 + sqrt(1 + x) for x > 0", "sqrt"
        add_filling("S4_cont_frac", expr, [b1, "div"], "a0=2, x=2", True, out, det, end_s, cf, target, "enumerated", "numerical_only", "")

# --- SCHEME S5: newton_relax (8 relaxation + 12 Newton = 20 fillings) ---
RELAX_G = [
    ("div(x, a)", ["avg", "div"], lambda a, x: rat_bin("avg", a, rat_bin("div", x, a)) if a != 0 else None, "sqrt", "Babylonian/Heron iteration -> sqrt(x) (x > 0)", "proved_lean", "heron_sqrt_tendsto"),
    ("div(1, a)", ["avg", "div"], lambda a, x: rat_bin("avg", a, rat_bin("div", Fraction(1, 1), a)) if a != 0 else None, "1", "Heron at x=1 -> 1 (a_0 > 0)", "proved_lean", "heron_one_tendsto"),
    ("div(2, a)", ["avg", "div"], lambda a, x: rat_bin("avg", a, rat_bin("div", Fraction(2, 1), a)) if a != 0 else None, "sqrt(2)", "Heron at x=2 -> sqrt(2) (a_0 > 0)", "proved_lean", "heron_sqrt2_tendsto"),
    ("inv(a)", ["avg", "inv"], lambda a, x: rat_bin("avg", a, rat_un("inv", a)) if a != 0 else None, "1", "avg(a, 1/a) -> 1 (a_0 > 0)", "proved_lean", "heron_one_tendsto"),
    ("sqr(a)", ["avg", "sqr"], lambda a, x: rat_bin("avg", a, rat_un("sqr", a)), "", "a_{n+1} = (a_n + a_n^2)/2: diverges for a_0 > 1, converges to 0 for |a_0| < 1", "numerical_only", ""),
    ("minus(a)", ["avg", "minus"], lambda a, x: rat_bin("avg", a, rat_un("minus", a)), "0", "a_n = 0 for n >= 1", "exact_rational_symbolic", ""),
    ("half(a)", ["avg", "half"], lambda a, x: rat_bin("avg", a, rat_un("half", a)), "0", "a_n = (3/4)^n * a_0 -> 0", "proved_lean", "relax_avg_half_closed;relax_avg_half_tendsto_zero"),
    ("sub(2, a)", ["avg", "sub"], lambda a, x: rat_bin("avg", a, rat_bin("sub", Fraction(2, 1), a)), "1", "a_n = 1 for n >= 1", "exact_rational_symbolic", ""),
]

for gdesc, ops, fn, tgt, cf, ev, thm in RELAX_G:
    seq_r = [Fraction(2, 1)]
    for _ in range(15):
        cur = seq_r[-1]
        nxt = None if cur is None else fn(cur, Fraction(2, 1))
        seq_r.append(nxt)
        if nxt is None or abs(nxt.numerator) > 10**60 or abs(nxt.denominator) > 10**60:
            break
    out, det, end_s = classify_rat_seq(seq_r, 15)
    if gdesc in ("minus(a)", "sub(2, a)", "half(a)"):
        out = "closed_form"
    elif tgt in ("sqrt", "1", "sqrt(2)"):
        out = "convergent"
    add_filling("S5_newton_relax", f"avg(a, {gdesc})", ops, "a0=2" + (", x=2" if "x" in gdesc else ""), True, out, det, end_s, cf, tgt, "enumerated", ev, thm)

NEWTON_CASES = [
    ("Newton(sqr(a)=x): avg(a, div(x, a))", ["avg", "div"], True, 2.0, 2.0, "sqrt", "Quadratic convergence to sqrt(x)", "proved_lean", "heron_sqrt_tendsto",
     lambda a, x: 0.5 * (a + x / a) if a != 0 else None),
    ("Newton(inv(a)=x): mul(a, sub(2, mul(x, a)))", ["mul", "sub"], True, 0.3, 2.0, "inv", "Newton-Schulz division-free reciprocal: 1 - x*a_n = (1 - x*a_0)^(2^n) -> inv(x)", "proved_lean", "newton_schulz_inv_error;newton_schulz_inv_tendsto",
     lambda a, x: a * (2.0 - x * a)),
    ("Newton(exp(a)=x): add(sub(a, 1), mul(x, exp(minus(a))))", ["add", "sub", "mul", "exp", "minus"], False, 1.0, 2.0, "ln", "Newton for exp(a)=x -> ln(x)", "numerical_only", "",
     lambda a, x: a - 1.0 + x * math.exp(-a)),
    ("Newton(ln(a)=x): mul(a, add(sub(1, ln(a)), x))", ["mul", "add", "sub", "ln"], False, 2.0, 1.0, "exp", "Newton for ln(a)=x -> exp(x)", "numerical_only", "",
     lambda a, x: None if a <= 0 else a * (1.0 + x - math.log(a))),
    ("Newton(sin(a)=x): sub(a, div(sub(sin(a), x), cos(a)))", ["sub", "div", "sin", "cos"], False, 0.5, 0.5, "arcsin", "Newton for sin(a)=x -> arcsin(x)", "numerical_only", "",
     lambda a, x: None if abs(math.cos(a)) < 1e-14 else a - (math.sin(a) - x) / math.cos(a)),
    ("Newton(cos(a)=x): add(a, div(sub(cos(a), x), sin(a)))", ["add", "sub", "div", "cos", "sin"], False, 1.0, 0.5, "arccos", "Newton for cos(a)=x -> arccos(x)", "numerical_only", "",
     lambda a, x: None if abs(math.sin(a)) < 1e-14 else a + (math.cos(a) - x) / math.sin(a)),
    ("Newton(tan(a)=x): sub(a, mul(sub(tan(a), x), sqr(cos(a))))", ["sub", "mul", "tan", "cos", "sqr"], False, 0.5, 0.5, "arctan", "Newton for tan(a)=x -> arctan(x)", "numerical_only", "",
     lambda a, x: a - (math.tan(a) - x) * (math.cos(a) ** 2)),
    ("Newton(sinh(a)=x): sub(a, div(sub(sinh(a), x), cosh(a)))", ["sub", "div", "sinh", "cosh"], False, 0.5, 1.0, "arsinh", "Newton for sinh(a)=x -> arsinh(x)", "numerical_only", "",
     lambda a, x: a - (math.sinh(a) - x) / math.cosh(a)),
    ("Newton(cosh(a)=x): sub(a, div(sub(cosh(a), x), sinh(a)))", ["sub", "div", "cosh", "sinh"], False, 1.5, 2.0, "arcosh", "Newton for cosh(a)=x -> arcosh(x) (x > 1)", "numerical_only", "",
     lambda a, x: None if abs(math.sinh(a)) < 1e-14 else a - (math.cosh(a) - x) / math.sinh(a)),
    ("Newton(tanh(a)=x): sub(a, mul(sub(tanh(a), x), sqr(cosh(a))))", ["sub", "mul", "tanh", "cosh", "sqr"], False, 0.5, 0.5, "artanh", "Newton for tanh(a)=x -> artanh(x) (|x| < 1)", "numerical_only", "",
     lambda a, x: a - (math.tanh(a) - x) * (math.cosh(a) ** 2)),
    ("Newton(sin(a)=0): sub(a, div(sin(a), cos(a)))", ["sub", "div", "sin", "cos"], False, 3.0, 0.0, "pi", "Newton near 3 -> pi (cubic convergence)", "numerical_only", "",
     lambda a, x: None if abs(math.cos(a)) < 1e-14 else a - math.sin(a) / math.cos(a)),
    ("Newton(cos(a)=0): add(a, div(cos(a), sin(a)))", ["add", "div", "cos", "sin"], False, 1.5, 0.0, "pi", "Newton near 3/2 -> pi/2 (cubic convergence)", "numerical_only", "",
     lambda a, x: None if abs(math.sin(a)) < 1e-14 else a + math.cos(a) / math.sin(a)),
]

for expr, ops, is_rat, a0, x0, tgt, cf, ev, thm, fn in NEWTON_CASES:
    if is_rat and "inv(a)=x" in expr:
        ar, xr = Fraction(3, 10), Fraction(2, 1)
        seq_r = [ar]
        for _ in range(8):
            ar = ar * (2 - xr * ar); seq_r.append(ar)
        out, det, end_s = classify_rat_seq(seq_r, 8)
        add_filling("S5_newton_relax", expr, ops, "a0=3/10, x=2", True, "convergent", det, end_s, cf, tgt, "enumerated", ev, thm)
    elif is_rat:
        ar, xr = Fraction(2, 1), Fraction(2, 1)
        seq_r = [ar]
        for _ in range(8):
            ar = (ar + xr / ar) / 2; seq_r.append(ar)
        out, det, end_s = classify_rat_seq(seq_r, 8)
        add_filling("S5_newton_relax", expr, ops, "a0=2, x=2", True, "convergent", det, end_s, cf, tgt, "enumerated", ev, thm)
    else:
        seq_f = [a0]
        for _ in range(30):
            cur = seq_f[-1]
            nxt = None if cur is None else fn(cur, x0)
            seq_f.append(nxt)
            if nxt is None or not math.isfinite(nxt):
                break
        out, det, end_s = classify_flt_seq(seq_f, 30)
        add_filling("S5_newton_relax", expr, ops, f"a0={a0}, x={x0}", False, out, det, end_s, cf, tgt, "enumerated", ev, thm)

# --- SCHEME S6: fixed_point (all 20 unary catalog ops) ---
for op in UNARY_OPS:
    seed = 2.0 if op == "arcosh" else 0.5
    seq_f = [seed]
    for _ in range(250):
        cur = seq_f[-1]
        nxt = None if cur is None else flt_un(op, cur)
        seq_f.append(nxt)
        if nxt is None or not math.isfinite(nxt):
            break
    out, det, end_s = classify_flt_seq(seq_f, 250)
    cf, ev, thm = "", "numerical_only", ""
    if op == "half":
        out, cf, ev, thm = "convergent", "Unique fixed point 0; a_n = a_0 / 2^n -> 0", "proved_lean", "iter_half_tendsto_zero"
    elif op == "minus":
        out, cf, ev, thm = "periodic", "Fixed point 0; period-2 oscillation for a_0 != 0", "proved_lean", "iter_minus_period2"
    elif op == "inv":
        out, cf, ev, thm = "periodic", "Fixed points +/-1; period-2 oscillation elsewhere (refused at 0)", "proved_lean", "iter_inv_period2"
    elif op == "sqr":
        out, cf, ev, thm = "convergent", "Fixed points 0, 1; -> 0 for |a_0|<1, diverges for |a_0|>1", "proved_lean", "iter_sqr_tendsto_zero"
    elif op == "sqrt":
        out, cf, ev, thm = "convergent", "Fixed points 0, 1; -> 1 for all a_0 > 0", "proved_lean", "iter_sqrt_tendsto_one"
    elif op == "cos":
        cf = "Unique real fixed point: Dottie number ~ 0.739085133215"
    elif op == "sigma":
        cf = "Unique real fixed point ~ 0.659046068366"
    elif op in ("sin", "arctan", "tanh"):
        cf = "Converges to fixed point 0 (sublinear)"
    elif op in ("exp", "sinh", "cosh"):
        out, cf = "divergent", "No real fixed point (f(x) > x for all x)"
    elif op == "ln":
        out, cf = "refused", "No real fixed point (ln(x) < x); hits x <= 0 in finitely many steps"
    add_filling("S6_fixed_point", f"fix({op})", [op], f"a0={seed}", op in RAT_UNARY, out, det, end_s, cf, "", "enumerated", ev, thm)

# --- HAND-ADDED ROUTES (explicitly tagged origin = "hand_added") ---
add_filling(
    "S2_accum_range",
    "shadow_e_enclosure: S_n = sum_{k=0}^n 1/k!, W_n = (1/(n+1)!)/(1 - 1/(n+2))",
    ["add", "sub", "div"],
    "t0=1, n=0,1,2,...",
    True,
    "convergent",
    "certified_interval_enclosure_e",
    "S2=5/2, S2+W2=49/18",
    "0 <= e - S_n <= W_n for all n; at n=2: S2=5/2, W2=2/9, S2+W2=49/18 (shadow.txt p. 9)",
    "e",
    "hand_added",
    "proved_lean",
    "shadow_e_enclosure_all_n;shadow_e_enclosure_n2",
)
add_filling(
    "S2_accum_range",
    "machin_catalog_pi: 4 * sum_{k=0}^{n-1} ((-1)^k/(2k+1)) * ((1/2)^(2k+1) + (1/3)^(2k+1))",
    ["add", "div", "minus", "mul"],
    "a0=0",
    True,
    "convergent",
    "geometric_rational_series_to_pi",
    f"{4*(math.atan(0.5)+math.atan(1/3)):.12g}",
    "Geometrically convergent rational series for pi via catalog recipe 4*(arctan(1/2)+arctan(1/3))",
    "pi",
    "hand_added",
    "numerical_only",
    "",
)

# ---------------------------------------------------------------------------
# Provenance relabel, S6 duplicate marks, and condition notes on proved rows
# ---------------------------------------------------------------------------
def provenance_of(f: Dict[str, Any]) -> str:
    if f["origin"] == "hand_added":
        return "hand_written_candidate"
    if f["scheme"] in ("S1_iter_unary", "S4_cont_frac", "S6_fixed_point"):
        return "mechanical_grid"
    if f["scheme"] in ("S2_accum_range", "S3_coupled_2var"):
        return "grid_over_hand_chosen_ingredients"
    if f["scheme"] == "S5_newton_relax":
        return "hand_written_candidate"
    raise ValueError(f["scheme"])

s1_by_expr = {
    f["expr"]: f["id"]
    for f in fillings
    if f["scheme"] == "S1_iter_unary"
}
for f in fillings:
    f["origin"] = provenance_of(f)
    if f["scheme"] == "S6_fixed_point":
        op = f["expr"][len("fix("):-1]
        src = s1_by_expr.get(f"{op}(a)")
        if src is None:
            raise ValueError(f"S6 {f['expr']} has no S1 unary counterpart")
        f["duplicate_of"] = f"S1_iter_unary:{src}:{op}(a)"
    # Condition notes: the Lean statement is narrower than an unqualified claim.
    if f["id"] == 235 or (f["scheme"] == "S3_coupled_2var" and f["expr"] == "(a, b) -> (avg(a, b), geom(a, b))"):
        note = " Proved only for 0 < b_0 <= a_0; recorded seed (2, 1) satisfies this."
        if note.strip() not in f["closed_form_rule"]:
            f["closed_form_rule"] += note
    if f["expr"] in ("add(1, div(1, a))", "add(2, div(1, a))") and f["evidence_level"] == "proved_lean":
        note = " Lean proof is for start a_0 = 2 only."
        if "start a_0 = 2 only" not in f["closed_form_rule"]:
            f["closed_form_rule"] += note
    if f["expr"] == "sub(2, div(1, a))" and f["evidence_level"] == "proved_lean":
        note = " Closed form and limit are proved from start a_0 = 2 only."
        if "start a_0 = 2 only" not in f["closed_form_rule"]:
            f["closed_form_rule"] += note
    if "log_one_sub" in f["expr"] or "x^(k+1)/(k+1)" in f["expr"]:
        if f["evidence_level"] == "proved_lean" and "-ln(1-x)" not in f["closed_form_rule"]:
            raise ValueError("ln route lost the -ln(1-x) statement")
    if f["expr"].startswith("Newton(inv(a)=x)") and f["evidence_level"] == "proved_lean":
        note = " Convergence is proved when x != 0 and |1 - x*a_0| < 1."
        if "|1 - x*a_0| < 1" not in f["closed_form_rule"]:
            f["closed_form_rule"] += note
    if f["expr"] in ("avg(a, div(x, a))", "Newton(sqr(a)=x): avg(a, div(x, a))") and f["evidence_level"] == "proved_lean":
        note = " Proved for x > 0 and a_0 > 0."
        if "a_0 > 0" not in f["closed_form_rule"]:
            f["closed_form_rule"] += note
    if f["expr"] == "(a, b) -> (avg(a, b), harm(a, b))" and f["evidence_level"] == "proved_lean":
        note = " Proved for a_0 > 0 and b_0 > 0; recorded seed (2, 1) satisfies this."
        if "a_0 > 0 and b_0 > 0" not in f["closed_form_rule"]:
            f["closed_form_rule"] += note

# ---------------------------------------------------------------------------
# 4. Extract routes reaching a catalog operator or constant from a weaker base
# ---------------------------------------------------------------------------
for f in fillings:
    if f["target_reached"]:
        used = [u for u in f["used_ops"].split(";") if u]
        tgt = f["target_reached"]
        if tgt not in used:
            routes.append({
                "stage": 3,
                "filling_id": f["id"],
                "scheme": f["scheme"],
                "origin": f["origin"],
                "duplicate_of": f.get("duplicate_of", ""),
                "target": tgt,
                "used_ops": f["used_ops"],
                "expr": f["expr"],
                "rule": f["closed_form_rule"],
                "outcome": f["outcome"],
                "evidence_level": f["evidence_level"],
                "lean_theorem": f["lean_theorem"],
            })

by_scheme: Dict[str, int] = {}
by_outcome: Dict[str, int] = {}
by_origin: Dict[str, int] = {}
by_evidence: Dict[str, int] = {}
routes_by_evidence: Dict[str, int] = {}
for f in fillings:
    by_scheme[f["scheme"]] = by_scheme.get(f["scheme"], 0) + 1
    by_outcome[f["outcome"]] = by_outcome.get(f["outcome"], 0) + 1
    by_origin[f["origin"]] = by_origin.get(f["origin"], 0) + 1
    by_evidence[f["evidence_level"]] = by_evidence.get(f["evidence_level"], 0) + 1
for r in routes:
    routes_by_evidence[r["evidence_level"]] = routes_by_evidence.get(r["evidence_level"], 0) + 1

with open(OUT_DIR / "recursion_fillings.csv", "w", newline="") as fp:
    w = csv.DictWriter(fp, fieldnames=list(fillings[0].keys()))
    w.writeheader()
    w.writerows(fillings)

with open(OUT_DIR / "recursion_routes.csv", "w", newline="") as fp:
    w = csv.DictWriter(fp, fieldnames=list(routes[0].keys()))
    w.writeheader()
    w.writerows(routes)

master_json = {
    "schema_version": "3.0",
    "stage": 3,
    "compatible_with": "operator_map.json (schema_version 2.0, Stages 1-2)",
    "summary": {
        "stage": 3,
        "boundary": {
            "schemes": {
                "S1_iter_unary": "a_{n+1} = f(a_n) over 20 unary catalog ops + 30 partialized rational binary ops B(c,a)/B(a,c) for c in {1,-1,2}",
                "S2_accum_range": "A_{n+1} = B(A_n, t_n) over 5 rational binary ops x 2 seeds {0,1} x 15 bounded rational term generators (+ 2 hand_added routes)",
                "S3_coupled_2var": "(a_{n+1}, b_{n+1}) = (B1(a_n,b_n), B2(a_n,b_n)) over all 7x7 pairs from {add,sub,mul,div,avg,harm,geom}",
                "S4_cont_frac": "a_{n+1} = B1(c1, B2(c2, a_n)) over B1 in {add,sub,avg}, B2 in {div,mul}, c1,c2 in {1,-1,2} (54) + parametric c2=x (6)",
                "S5_newton_relax": "8 relaxation steps avg(a, g(a)) + 12 Newton root-finders a - (h(a)-target)/h'(a) over smooth unary catalog ops",
                "S6_fixed_point": "Fixed-point trajectory classification for all 20 unary catalog ops",
            },
            "deterministic": True,
            "probabilistic_or_random": False,
            "exact_rational_where_possible": True,
        },
        "counts": {
            "fillings_total": len(fillings),
            "fillings_by_origin": dict(by_origin),
            "provenance_note": (
                "mechanical_grid: S1, S4, S6 systematic catalog/constant grids. "
                "grid_over_hand_chosen_ingredients: S2 term generators and S3 harm/geom were chosen knowing where they lead. "
                "hand_written_candidate: S5 relaxation and Newton steps, plus the shadow e-enclosure and Machin-style pi series."
            ),
            "by_scheme": by_scheme,
            "by_outcome": by_outcome,
            "by_evidence": by_evidence,
            "routes_total": len(routes),
            "routes_by_origin": {
                k: sum(1 for r in routes if r["origin"] == k)
                for k in sorted({r["origin"] for r in routes})
            },
            "routes_by_evidence": routes_by_evidence,
        },
        "lean_file": "OperatorMapRecursion.lean",
    },
    "routes": routes,
    "fillings": fillings,
}

with open(OUT_DIR / "recursion_map.json", "w") as fp:
    json.dump(master_json, fp, indent=2)

print("Wrote recursion_fillings.csv, recursion_routes.csv, recursion_map.json")
print("TOTAL FILLINGS:", len(fillings))
print("BY OUTCOME:", json.dumps(by_outcome))
print("BY EVIDENCE:", json.dumps(by_evidence))
print("ROUTES TOTAL:", len(routes), "BY EVIDENCE:", json.dumps(routes_by_evidence))
