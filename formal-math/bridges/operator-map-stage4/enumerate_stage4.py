#!/usr/bin/env python3
"""
Stage 4 — Genuinely Mechanical Enumeration of Recursive DTBR Operator Routes.

Zero hand-inserted candidates. Every expression in Families A, B, and C is
generated mechanically from the 9 rational catalog operators
  {inv, half, minus, sqr, add, sub, mul, div, avg}
and constants {1, 2}, using exact Fraction arithmetic where feasible.

Outputs in this directory:
  - stage4_summary.json
  - family_a_matches.csv, family_a_noncatalog.csv
  - family_b_matches.csv, family_b_noncatalog.csv
  - family_c_matches.csv, family_c_noncatalog.csv
  - stage4_all_routes.csv
"""

from __future__ import annotations
import csv
import json
import math
import time
from collections import Counter
SCREEN_AUDIT = {
 "A_1var": {"original_admitted": 0, "additional_admitted": 0, "matches": []},
 "B_coupled_2var": {"original_admitted": 0, "additional_admitted": 0, "matches": []},
 "C_accum_rec": {"original_admitted": 0, "additional_admitted": 0, "matches": []},
}
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

OUT_DIR = Path(__file__).resolve().parent

UNARY_OPS = ["inv", "half", "minus", "sqr"]
BIN_COMM = ["add", "mul", "avg"]
BIN_NONCOMM = ["sub", "div"]
BINARY_OPS = BIN_COMM + BIN_NONCOMM

# Exact rational bit-length cap before switching to float64 for tail steps
EXACT_BIT_CAP = 1200

def safe_float(v: Fraction) -> float:
    try:
        return float(v)
    except OverflowError:
        return float("inf") if v > 0 else float("-inf")


# ---------------------------------------------------------------------------
# 1. Exact rational & float64 AST representation & evaluation
# ---------------------------------------------------------------------------

def eval_u_rat(op: str, v: Optional[Fraction]) -> Optional[Fraction]:
    if v is None:
        return None
    if op == "inv":
        return None if v == 0 else Fraction(1, 1) / v
    if op == "half":
        return v / 2
    if op == "minus":
        return -v
    if op == "sqr":
        return v * v
    raise ValueError(op)

def eval_b_rat(op: str, u: Optional[Fraction], v: Optional[Fraction]) -> Optional[Fraction]:
    if u is None or v is None:
        return None
    if op == "add":
        return u + v
    if op == "sub":
        return u - v
    if op == "mul":
        return u * v
    if op == "div":
        return None if v == 0 else u / v
    if op == "avg":
        return (u + v) / 2
    raise ValueError(op)

def eval_u_flt(op: str, v: Optional[float]) -> Optional[float]:
    if v is None or not math.isfinite(v):
        return None
    if op == "inv":
        return None if v == 0.0 else 1.0 / v
    if op == "half":
        return 0.5 * v
    if op == "minus":
        return -v
    if op == "sqr":
        if abs(v) > 1e150:
            return float("inf")
        return v * v
    raise ValueError(op)

def eval_b_flt(op: str, u: Optional[float], v: Optional[float]) -> Optional[float]:
    if u is None or v is None or not (math.isfinite(u) and math.isfinite(v)):
        return None
    if op == "add":
        return u + v
    if op == "sub":
        return u - v
    if op == "mul":
        if abs(u) > 1e150 and abs(v) > 1e150:
            return float("inf")
        return u * v
    if op == "div":
        return None if v == 0.0 else u / v
    if op == "avg":
        return 0.5 * (u + v)
    raise ValueError(op)

# AST node:
#   ("leaf", name)
#   ("u", op, child)
#   ("b", op, left, right)

def ast_to_str(node: tuple) -> str:
    tag = node[0]
    if tag == "leaf":
        return node[1]
    if tag == "u":
        return f"{node[1]}({ast_to_str(node[2])})"
    return f"{node[1]}({ast_to_str(node[2])}, {ast_to_str(node[3])})"

def eval_ast_rat(node: tuple, env: Dict[str, Fraction]) -> Optional[Fraction]:
    tag = node[0]
    if tag == "leaf":
        return env[node[1]]
    if tag == "u":
        v = eval_ast_rat(node[2], env)
        if v is None or v.numerator.bit_length() > EXACT_BIT_CAP or v.denominator.bit_length() > EXACT_BIT_CAP:
            return None
        return eval_u_rat(node[1], v)
    u = eval_ast_rat(node[2], env)
    if u is None or u.numerator.bit_length() > EXACT_BIT_CAP or u.denominator.bit_length() > EXACT_BIT_CAP:
        return None
    v = eval_ast_rat(node[3], env)
    if v is None or v.numerator.bit_length() > EXACT_BIT_CAP or v.denominator.bit_length() > EXACT_BIT_CAP:
        return None
    return eval_b_rat(node[1], u, v)

def eval_ast_flt(node: tuple, env: Dict[str, float]) -> Optional[float]:
    tag = node[0]
    if tag == "leaf":
        return env[node[1]]
    if tag == "u":
        return eval_u_flt(node[1], eval_ast_flt(node[2], env))
    return eval_b_flt(node[1], eval_ast_flt(node[2], env), eval_ast_flt(node[3], env))

def build_pool(leaf_names: List[str], grid: List[Dict[str, Fraction]], max_size: int):
    """
    Mechanically builds all ASTs up to max_size over the 9 rational ops.
    Canonical pruning:
      1. Commutative ops {add, mul, avg} require left_idx <= right_idx.
      2. Exact Fraction fingerprint deduplication on deterministic grid;
         earliest (smallest size, then canonical order) representative is kept.
    """
    seen: Dict[tuple, tuple] = {}
    levels: Dict[int, List[Tuple[tuple, int, frozenset, frozenset, tuple]]] = {0: []}
    raw_counts: Dict[int, int] = {0: len(leaf_names)}

    for name in leaf_names:
        fp = tuple(pt[name] for pt in grid)
        node = ("leaf", name)
        if fp not in seen:
            seen[fp] = node
            uv = frozenset([name]) if name not in ("1", "2") else frozenset()
            levels[0].append((node, 0, frozenset(), uv, fp))

    for s in range(1, max_size + 1):
        lvl = []
        raw = 0
        for node1, _, ops1, uv1, fp1 in levels[s - 1]:
            for u in UNARY_OPS:
                raw += 1
                nfp = tuple(eval_u_rat(u, v) for v in fp1)
                if all(v is None for v in nfp):
                    continue
                if nfp not in seen:
                    node = ("u", u, node1)
                    seen[nfp] = node
                    lvl.append((node, s, ops1 | {u}, uv1, nfp))
        for i in range(s):
            j = s - 1 - i
            L = levels[i]
            R = levels[j]
            for idx1, (n1, _, ops1, uv1, fp1) in enumerate(L):
                for idx2, (n2, _, ops2, uv2, fp2) in enumerate(R):
                    for b in BINARY_OPS:
                        if b in BIN_COMM and (i > j or (i == j and idx1 > idx2)):
                            continue
                        raw += 1
                        nfp = tuple(eval_b_rat(b, a, c) for a, c in zip(fp1, fp2))
                        if all(v is None for v in nfp):
                            continue
                        if nfp not in seen:
                            node = ("b", b, n1, n2)
                            seen[nfp] = node
                            lvl.append((node, s, ops1 | ops2 | {b}, uv1 | uv2, nfp))
        levels[s] = lvl
        raw_counts[s] = raw
    return levels, raw_counts

# ---------------------------------------------------------------------------
# 2. All 28 real catalog operators + constants e, pi
# ---------------------------------------------------------------------------

def catalog_unary(name: str, x: float) -> Optional[float]:
    try:
        if name == "inv": return None if x == 0.0 else 1.0 / x
        if name == "half": return 0.5 * x
        if name == "minus": return -x
        if name == "sqr": return x * x
        if name == "exp": return math.exp(x) if x < 700 else None
        if name == "ln": return math.log(x) if x > 0 else None
        if name == "sqrt": return math.sqrt(x) if x >= 0 else None
        if name == "sigma": return 1.0 / (1.0 + math.exp(-x)) if abs(x) < 700 else (1.0 if x > 0 else 0.0)
        if name == "sin": return math.sin(x)
        if name == "cos": return math.cos(x)
        if name == "tan": return None if abs(math.cos(x)) < 1e-12 else math.tan(x)
        if name == "arcsin": return math.asin(x) if -1.0 <= x <= 1.0 else None
        if name == "arccos": return math.acos(x) if -1.0 <= x <= 1.0 else None
        if name == "arctan": return math.atan(x)
        if name == "sinh": return math.sinh(x) if abs(x) < 700 else None
        if name == "cosh": return math.cosh(x) if abs(x) < 700 else None
        if name == "tanh": return math.tanh(x)
        if name == "arsinh": return math.asinh(x)
        if name == "arcosh": return math.acosh(x) if x >= 1.0 else None
        if name == "artanh": return math.atanh(x) if -1.0 < x < 1.0 else None
    except (ValueError, OverflowError):
        return None
    raise ValueError(name)

def catalog_binary(name: str, x: float, y: float) -> Optional[float]:
    try:
        if name == "add": return x + y
        if name == "sub": return x - y
        if name == "mul": return x * y
        if name == "div": return None if y == 0.0 else x / y
        if name == "avg": return 0.5 * (x + y)
        if name == "logx": return None if (x <= 0 or y <= 0 or x == 1.0) else math.log(y) / math.log(x)
        if name == "pow": return None if x <= 0 else math.pow(x, y)
        if name == "hypot": return math.hypot(x, y)
    except (ValueError, OverflowError):
        return None
    raise ValueError(name)

ALL_UNARY = [
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
]
ALL_BINARY = ["add", "sub", "mul", "div", "avg", "logx", "pow", "hypot"]
CATALOG_CONSTS = {"e": math.e, "pi": math.pi}

def approx_eq(a: float, b: float, tol: float = 1e-7) -> bool:
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))

# ---------------------------------------------------------------------------
# 3. Deterministic trajectory runner & classifier (exact Fraction -> float64)
# ---------------------------------------------------------------------------

def run_1var(node: tuple, x_rat: Fraction, a0_rat: Fraction, exact_steps: int = 18, flt_steps: int = 100) -> Tuple[str, Optional[float], str]:
    """
    Runs a' = f(a, x) using exact Fraction up to exact_steps (or EXACT_BIT_CAP),
    then float64 up to flt_steps.
    Returns (outcome, limit_if_convergent_or_const, detail).
    """
    env_r = {"1": Fraction(1), "2": Fraction(2), "x": x_rat, "a": a0_rat}
    seq_r: List[Fraction] = [a0_rat]
    seen_r: Dict[Fraction, int] = {a0_rat: 0}
    hit_cap = False
    for step in range(1, exact_steps + 1):
        nxt = eval_ast_rat(node, env_r)
        if nxt is None:
            # Distinguish true refusal vs bit-length cap
            # Check with float if it was a bit-cap
            if seq_r[-1].numerator.bit_length() > EXACT_BIT_CAP // 2 or seq_r[-1].denominator.bit_length() > EXACT_BIT_CAP // 2:
                hit_cap = True
                break
            # Re-verify refusal in float
            env_f0 = {"1": 1.0, "2": 2.0, "x": float(x_rat), "a": safe_float(seq_r[-1])}
            nf = eval_ast_flt(node, env_f0)
            if nf is None:
                return ("refused", None, f"refused_at_step_{step}")
            hit_cap = True
            break
        if nxt in seen_r:
            pre = seen_r[nxt]
            per = step - pre
            if per == 1:
                return ("closed_form", safe_float(nxt), f"constant_from_step_{pre}")
            return ("periodic", None, f"period_{per}_preperiod_{pre}")
        seen_r[nxt] = step
        seq_r.append(nxt)
        env_r["a"] = nxt

    # Check exact arithmetic or geometric closed form on exact sequence
    if not hit_cap and len(seq_r) >= 6:
        diffs = [seq_r[i + 1] - seq_r[i] for i in range(1, 6)]
        if len(set(diffs)) == 1 and diffs[0] != 0:
            return ("closed_form", None, f"arithmetic_step_{diffs[0]}")
        if all(v != 0 for v in seq_r[1:7]):
            ratios = [seq_r[i + 1] / seq_r[i] for i in range(1, 6)]
            if len(set(ratios)) == 1:
                r = ratios[0]
                if abs(r) < 1:
                    return ("closed_form", 0.0, f"geometric_ratio_{r}_to_0")
                return ("closed_form", None, f"geometric_ratio_{r}")

    # Continue in float64
    env_f = {"1": 1.0, "2": 2.0, "x": float(x_rat), "a": safe_float(seq_r[-1])}
    seq_f: List[float] = [safe_float(v) for v in seq_r]
    for step in range(len(seq_r), flt_steps + 1):
        nf = eval_ast_flt(node, env_f)
        if nf is None:
            return ("refused", None, f"refused_at_step_{step}")
        if not math.isfinite(nf) or abs(nf) > 1e100:
            return ("divergent", None, f"overflow_at_step_{step}")
        seq_f.append(nf)
        env_f["a"] = nf
        if step >= 15 and abs(seq_f[-1] - seq_f[-2]) < 1e-13 and abs(seq_f[-2] - seq_f[-3]) < 1e-13:
            break

    last = seq_f[-1]
    if abs(last) > 1e10:
        return ("divergent", None, "unbounded_growth")
    # Float period check
    for per in range(2, 7):
        if len(seq_f) >= 24 and all(abs(seq_f[-1 - k] - seq_f[-1 - k - per]) < 1e-10 for k in range(per * 2)):
            if abs(seq_f[-1] - seq_f[-2]) > 1e-7:
                return ("periodic", None, f"float_period_{per}")
    tail = [abs(seq_f[k] - seq_f[k - 1]) for k in range(len(seq_f) - 5, len(seq_f))]
    if max(tail) < 1e-8:
        return ("convergent", last, f"limit_{last:.10g}")
    if tail[-1] < 0.98 * tail[0] and max(tail) < 1e-2:
        return ("convergent", last, f"slow_limit_{last:.8g}")
    mags = [abs(v) for v in seq_f[-6:]]
    if all(mags[i + 1] > mags[i] + 1e-8 for i in range(5)) and mags[-1] > 10.0:
        return ("divergent", None, "monotone_unbounded")
    return ("undetermined", None, f"end_{last:.6g}")

# Additional deterministic screens, tried only when the original screen did not admit
# the candidate. Finite convergence to an exact fixed point is also admitted here.
EXTRA_A = [
 (Fraction(-2), Fraction(1)), (Fraction(1, 4), Fraction(1, 4)),
 (Fraction(5), Fraction(2)), (Fraction(-1, 2), Fraction(-1)),
 (Fraction(3, 4), Fraction(-1, 2)), (Fraction(3), Fraction(-2)),
]
EXTRA_B = [
 (Fraction(1, 2), Fraction(1)), (Fraction(3), Fraction(2)),
 (Fraction(-2), Fraction(1)), (Fraction(5), Fraction(3)),
 (Fraction(-1), Fraction(-2)),
]
EXTRA_C = [Fraction(1, 4), Fraction(-1, 2), Fraction(-1), Fraction(1), Fraction(2)]

SELF_MATCHES = []

class MatchCollector(list):
    """Keep primary matches unchanged and retain matches whose canonical spelling
    uses the target operator, so another spelling may avoid that operator."""
    def __init__(self):
        super().__init__()
        self.pending = []

    def append(self, m):
        if m["target"] in m["used_ops"].split(";"):
            self.pending.append(m)
        else:
            super().append(m)

    def flush(self, widened):
        for m in self.pending:
            m["screening"] = "widened" if widened else "original"
            SELF_MATCHES.append(m)
        self.pending.clear()

# ---------------------------------------------------------------------------
# 4. FAMILY A: One-variable iteration a' = f(a, x), size <= 3
# ---------------------------------------------------------------------------

def run_family_a():
    t0 = time.time()
    gridA = [
        {"a": Fraction(2), "x": Fraction(3), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(3), "x": Fraction(2), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(1, 2), "x": Fraction(3, 2), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(-1, 2), "x": Fraction(2), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(5, 3), "x": Fraction(7, 5), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(-3, 2), "x": Fraction(-1, 3), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(7, 2), "x": Fraction(-5, 4), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(3, 5), "x": Fraction(2, 7), "1": Fraction(1), "2": Fraction(2)},
        {"a": Fraction(2), "x": Fraction(0), "1": Fraction(1), "2": Fraction(2)},
    ]
    levels, raw_counts = build_pool(["a", "x", "1", "2"], gridA, 3)

    # Candidates where 'a' appears
    cands = []
    for s in (1, 2, 3):
        for item in levels[s]:
            if "a" in item[3]:
                cands.append(item)

    outcome_counts = Counter()
    # Primary screen on x = 2, a0 = 1/3 (so Newton-Schulz |1 - 2*(1/3)| = 1/3 < 1 converges too!)
    # Plus x = 1/2, a0 = 1
    matches = MatchCollector()
    noncat_sigs: Dict[tuple, Dict[str, Any]] = {}

    X_GRID = [
        Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(-1, 4),
        Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4),
        Fraction(1), Fraction(2), Fraction(3), Fraction(5),
    ]
    A0_GRID = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2)]

    for node, size, ops, uv, _ in cands:
        out1, lim1, det1 = run_1var(node, Fraction(2), Fraction(1, 3), exact_steps=14, flt_steps=80)
        # If refused/divergent at (2, 1/3), check (1/2, 1) as secondary screen for classification
        if out1 in ("divergent", "refused", "undetermined"):
            out2, lim2, det2 = run_1var(node, Fraction(1, 2), Fraction(1), exact_steps=14, flt_steps=80)
            if out2 == "convergent":
                out1, lim1, det1 = out2, lim2, det2
        outcome_counts[out1] += 1
        widened = False
        if out1 != "convergent" or lim1 is None:
            original_out = out1
            for xs, ass in EXTRA_A:
                o3, l3, d3 = run_1var(node, xs, ass, exact_steps=10, flt_steps=60)
                if o3 in ("convergent", "closed_form") and l3 is not None:
                    out1, lim1, det1 = o3, l3, d3
                    widened = True
                    break
            if not widened:
                continue
        SCREEN_AUDIT["A_1var"]["additional_admitted" if widened else "original_admitted"] += 1
        before_matches = len(matches)

        # Multi-point evaluation for convergent candidates
        expr = ast_to_str(node)
        # Quick 3-point check on x in {1/2, 2, 3} at a0 in {1/3, 1}
        x_lims: Dict[Fraction, Tuple[float, List[str]]] = {}
        for xv in X_GRID:
            conv_a0s = []
            lim_val = None
            for a0v in A0_GRID:
                o, l, _ = run_1var(node, xv, a0v, exact_steps=10, flt_steps=100)
                if o in ("convergent", "closed_form") and l is not None:
                    if lim_val is None:
                        lim_val = l
                        conv_a0s.append(str(a0v))
                    elif approx_eq(l, lim_val, 1e-6):
                        conv_a0s.append(str(a0v))
            if lim_val is not None:
                x_lims[xv] = (lim_val, conv_a0s)

        if len(x_lims) < 3:
            continue

        matched_any = False
        # 1. Check unary catalog ops (only if x is in expr)
        if "x" in uv:
            for opname in ALL_UNARY:
                # Skip trivial self-match if opname is in ops (not weaker base)
                ok_xs = []
                bad = False
                for xv, (lv, _) in x_lims.items():
                    cv = catalog_unary(opname, float(xv))
                    if cv is None:
                        continue
                    if approx_eq(lv, cv, 1e-6):
                        ok_xs.append(str(xv))
                    else:
                        bad = True
                        break
                if not bad and len(ok_xs) >= 3:
                    # Check if opname is strictly outside ops
                    if True:  # MatchCollector separates self-matches.
                        # Check if it covers full domain of opname on X_GRID
                        dom_xs = [str(xv) for xv in X_GRID if catalog_unary(opname, float(xv)) is not None]
                        all_a0_full = all(len(x_lims[xv][1]) == len(A0_GRID) for xv in X_GRID if catalog_unary(opname, float(xv)) is not None and xv in x_lims)
                        cov = "strict_on_grid" if (set(ok_xs) == set(dom_xs) and all_a0_full) else "domain_restricted"
                        # Note: if x=0 is in dom_xs and ok_xs, record basin
                        basin = f"x in [{ok_xs[0]}..{ok_xs[-1]}] ({len(ok_xs)}/{len(dom_xs)} dom pts)"
                        matches.append({
                            "family": "A_1var",
                            "size": size,
                            "expr": expr,
                            "used_ops": ";".join(sorted(ops)),
                            "target": opname,
                            "target_kind": "unary_op",
                            "domain_status": cov,
                            "basin": basin,
                            "matched_x_count": len(ok_xs),
                            "domain_x_count": len(dom_xs),
                        })
                        if opname not in ops:
                            matched_any = True
        else:
            # Constant-limit check (independent of x)
            lv = next(iter(x_lims.values()))[0]
            for cname, cval in CATALOG_CONSTS.items():
                if approx_eq(lv, cval, 1e-6):
                    matches.append({
                        "family": "A_1var",
                        "size": size,
                        "expr": expr,
                        "used_ops": ";".join(sorted(ops)),
                        "target": cname,
                        "target_kind": "constant",
                        "domain_status": "constant",
                        "basin": f"a0 in {x_lims[Fraction(2)][1] if Fraction(2) in x_lims else []}",
                        "matched_x_count": 1,
                        "domain_x_count": 1,
                    })
                    matched_any = True

        # Record non-catalog stable limits (deduplicated by rounded limit signature on {1/2, 1, 2, 3})
        if not matched_any:
            key_pts = [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)]
            if all(kp in x_lims for kp in key_pts):
                sig = tuple(round(x_lims[kp][0], 5) for kp in key_pts)
                # Skip trivial integers 0, 1, 2, -1, -2 and identity x
                if not (len(set(sig)) == 1 and sig[0] in (-2.0, -1.0, 0.0, 1.0, 2.0, 0.5, -0.5)):
                    if sig != (0.5, 1.0, 2.0, 3.0) and sig not in noncat_sigs:
                        noncat_sigs[sig] = {
                            "family": "A_1var",
                            "size": size,
                            "expr": expr,
                            "used_ops": ";".join(sorted(ops)),
                            "val_at_half": round(x_lims[Fraction(1, 2)][0], 8),
                            "val_at_1": round(x_lims[Fraction(1)][0], 8),
                            "val_at_2": round(x_lims[Fraction(2)][0], 8),
                            "val_at_3": round(x_lims[Fraction(3)][0], 8),
                        }

        matches.flush(widened)
        if widened:
            for m in matches[before_matches:]:
                m["screening"] = "widened"
                SCREEN_AUDIT["A_1var"]["matches"].append({"expr": m["expr"], "target": m["target"], "original_outcome": original_out})

    elapsed = time.time() - t0
    return {
        "raw_counts": raw_counts,
        "distinct_with_a": len(cands),
        "outcome_counts": dict(outcome_counts),
        "matches": matches,
        "noncatalog": list(noncat_sigs.values()),
        "elapsed_s": round(elapsed, 2),
    }

# ---------------------------------------------------------------------------
# 5. FAMILY B: Two-variable coupled iteration (a', b') = (f1(a, b), f2(a, b))
# ---------------------------------------------------------------------------

def run_2var(n1: tuple, n2: tuple, a0: Fraction, b0: Fraction, exact_steps: int = 12, flt_steps: int = 60):
    env_r = {"a": a0, "b": b0}
    seq_r = [(a0, b0)]
    seen_r = {(a0, b0): 0}
    hit_cap = False
    for step in range(1, exact_steps + 1):
        na = eval_ast_rat(n1, env_r)
        nb = eval_ast_rat(n2, env_r)
        if na is None or nb is None:
            if max(seq_r[-1][0].numerator.bit_length(), seq_r[-1][0].denominator.bit_length(),
                   seq_r[-1][1].numerator.bit_length(), seq_r[-1][1].denominator.bit_length()) > EXACT_BIT_CAP // 2:
                hit_cap = True
                break
            ef = {"a": safe_float(seq_r[-1][0]), "b": safe_float(seq_r[-1][1])}
            if eval_ast_flt(n1, ef) is None or eval_ast_flt(n2, ef) is None:
                return ("refused", None, None)
            hit_cap = True
            break
        pair = (na, nb)
        if pair in seen_r:
            pre = seen_r[pair]
            per = step - pre
            if per == 1:
                return ("closed_form", safe_float(na), safe_float(nb))
            return ("periodic", None, None)
        seen_r[pair] = step
        seq_r.append(pair)
        env_r["a"], env_r["b"] = na, nb

    # Float continuation
    af, bf = safe_float(seq_r[-1][0]), safe_float(seq_r[-1][1])
    seq_f = [(safe_float(p[0]), safe_float(p[1])) for p in seq_r]
    for step in range(len(seq_r), flt_steps + 1):
        ef = {"a": af, "b": bf}
        na = eval_ast_flt(n1, ef)
        nb = eval_ast_flt(n2, ef)
        if na is None or nb is None:
            return ("refused", None, None)
        if not (math.isfinite(na) and math.isfinite(nb)) or max(abs(na), abs(nb)) > 1e100:
            return ("divergent", None, None)
        af, bf = na, nb
        seq_f.append((af, bf))
        if step >= 12 and abs(seq_f[-1][0] - seq_f[-2][0]) < 1e-13 and abs(seq_f[-1][1] - seq_f[-2][1]) < 1e-13:
            break

    if max(abs(af), abs(bf)) > 1e10:
        return ("divergent", None, None)
    ta = [abs(seq_f[k][0] - seq_f[k - 1][0]) for k in range(len(seq_f) - 4, len(seq_f))]
    tb = [abs(seq_f[k][1] - seq_f[k - 1][1]) for k in range(len(seq_f) - 4, len(seq_f))]
    if max(ta) < 1e-8 and max(tb) < 1e-8:
        return ("convergent", af, bf)
    if max(ta) < 1e-2 and max(tb) < 1e-2 and ta[-1] < 0.98 * ta[0] and tb[-1] < 0.98 * tb[0]:
        return ("convergent", af, bf)
    mags = [max(abs(p[0]), abs(p[1])) for p in seq_f[-5:]]
    if all(mags[i + 1] > mags[i] + 1e-8 for i in range(4)) and mags[-1] > 10.0:
        return ("divergent", None, None)
    return ("undetermined", None, None)

def run_family_b():
    t0 = time.time()
    gridB = [
        {"a": Fraction(2), "b": Fraction(3)},
        {"a": Fraction(3), "b": Fraction(2)},
        {"a": Fraction(1, 2), "b": Fraction(5, 3)},
        {"a": Fraction(-1, 2), "b": Fraction(7, 5)},
        {"a": Fraction(7, 2), "b": Fraction(-3, 4)},
        {"a": Fraction(5, 7), "b": Fraction(11, 3)},
    ]
    levels, raw_counts = build_pool(["a", "b"], gridB, 3)

    s1 = [x for x in levels[1] if x[3] == frozenset(["a", "b"])]
    s2 = [x for x in levels[2] if x[3] == frozenset(["a", "b"])]
    s3 = [x for x in levels[3] if x[3] == frozenset(["a", "b"])]

    # Pairs: (size 1, size <= 3) with f1 != f2, plus unordered (size 2, size 2)
    pairs = []
    all_le3 = s1 + s2 + s3
    for i, p1 in enumerate(s1):
        for j, p2 in enumerate(all_le3):
            if p1[0] == p2[0]:
                continue
            pairs.append((p1, p2))
    for i in range(len(s2)):
        for j in range(i + 1, len(s2)):
            pairs.append((s2[i], s2[j]))

    outcome_counts = Counter()
    matches = MatchCollector()
    noncat_sigs: Dict[tuple, Dict[str, Any]] = {}

    XY_GRID = [
        (Fraction(2), Fraction(1)),
        (Fraction(3), Fraction(1)),
        (Fraction(5), Fraction(1)),
        (Fraction(1, 2), Fraction(1)),
        (Fraction(3), Fraction(2)),
        (Fraction(5), Fraction(3)),
    ]

    for p1, p2 in pairs:
        n1, sz1, ops1, _, _ = p1
        n2, sz2, ops2, _, _ = p2
        out, la, lb = run_2var(n1, n2, Fraction(2), Fraction(1), exact_steps=10, flt_steps=50)
        outcome_counts[out] += 1
        widened = False
        if out != "convergent" or la is None or lb is None:
            original_out = out
            for xa, ya in EXTRA_B:
                o3, a3, b3 = run_2var(n1, n2, xa, ya, exact_steps=8, flt_steps=50)
                if o3 in ("convergent", "closed_form") and a3 is not None and b3 is not None:
                    out, la, lb = o3, a3, b3
                    widened = True
                    break
            if not widened:
                continue
        SCREEN_AUDIT["B_coupled_2var"]["additional_admitted" if widened else "original_admitted"] += 1
        before_matches = len(matches)

        # Check multi-point behavior on XY_GRID
        ops = ops1 | ops2
        expr = f"({ast_to_str(n1)}, {ast_to_str(n2)})"
        pts_a = {}
        for xv, yv in XY_GRID:
            o, a_lim, b_lim = run_2var(n1, n2, xv, yv, exact_steps=8, flt_steps=80)
            if o in ("convergent", "closed_form") and a_lim is not None:
                pts_a[(xv, yv)] = (a_lim, b_lim)
        if len(pts_a) < 4:
            continue

        matched_any = False
        # Check unary ops at y = 1 (x in {1/2, 2, 3, 5})
        y1_pts = [(xv, pts_a[(xv, Fraction(1))][0]) for xv in (Fraction(1, 2), Fraction(2), Fraction(3), Fraction(5)) if (xv, Fraction(1)) in pts_a]
        if len(y1_pts) == 4:
            for opname in ALL_UNARY:
                pass  # Self-matches are retained separately for alternative spellings.
                if all((cv := catalog_unary(opname, float(xv))) is not None and approx_eq(lv, cv, 1e-6) for xv, lv in y1_pts):
                    # Also check if a_lim == b_lim (common mean limit)
                    common = all(approx_eq(pts_a[(xv, Fraction(1))][0], pts_a[(xv, Fraction(1))][1], 1e-6) for xv, _ in y1_pts)
                    matches.append({
                        "family": "B_coupled_2var",
                        "size": sz1 + sz2,
                        "expr": expr,
                        "used_ops": ";".join(sorted(ops)),
                        "target": opname,
                        "target_kind": "unary_op_at_y1" + ("_common_limit" if common else ""),
                        "domain_status": "x > 0, y > 0 (coupled positive basin)",
                        "basin": "a0=x>0, b0=1",
                        "matched_x_count": 4,
                        "domain_x_count": 4,
                    })
                    if opname not in ops:
                        matched_any = True

        # Check binary ops on all XY_GRID
        if len(pts_a) == len(XY_GRID):
            for opname in ALL_BINARY:
                pass  # Self-matches are retained separately for alternative spellings.
                if all((cv := catalog_binary(opname, float(xv), float(yv))) is not None and approx_eq(pts_a[(xv, yv)][0], cv, 1e-6) for xv, yv in XY_GRID):
                    matches.append({
                        "family": "B_coupled_2var",
                        "size": sz1 + sz2,
                        "expr": expr,
                        "used_ops": ";".join(sorted(ops)),
                        "target": opname,
                        "target_kind": "binary_op",
                        "domain_status": "x > 0, y > 0",
                        "basin": "a0=x>0, b0=y>0",
                        "matched_x_count": len(XY_GRID),
                        "domain_x_count": len(XY_GRID),
                    })
                    if opname not in ops:
                        matched_any = True

        if not matched_any and len(y1_pts) == 4:
            sig = tuple(round(lv, 5) for _, lv in y1_pts)
            if not (len(set(sig)) == 1 and sig[0] in (0.0, 1.0, 2.0, -1.0)):
                if sig not in noncat_sigs:
                    noncat_sigs[sig] = {
                        "family": "B_coupled_2var",
                        "size": sz1 + sz2,
                        "expr": expr,
                        "used_ops": ";".join(sorted(ops)),
                        "val_at_half": round(y1_pts[0][1], 8),
                        "val_at_2": round(y1_pts[1][1], 8),
                        "val_at_3": round(y1_pts[2][1], 8),
                        "val_at_5": round(y1_pts[3][1], 8),
                    }

        matches.flush(widened)
        if widened:
            for m in matches[before_matches:]:
                m["screening"] = "widened"
                SCREEN_AUDIT["B_coupled_2var"]["matches"].append({"expr": m["expr"], "target": m["target"], "original_outcome": original_out})

    return {
        "raw_counts": raw_counts,
        "pairs_enumerated": len(pairs),
        "outcome_counts": dict(outcome_counts),
        "matches": matches,
        "noncatalog": list(noncat_sigs.values()),
        "elapsed_s": round(time.time() - t0, 2),
    }

# ---------------------------------------------------------------------------
# 6. FAMILY C: Accumulations A' = B(A, t_k) with enumerated t' = g(t, n, x), size <= 2
# ---------------------------------------------------------------------------

def gen_term_seq(node: tuple, t0_rat: Fraction, x_rat: Fraction, N: int = 35) -> Optional[List[float]]:
    """
    Generates t_0, t_1, ..., t_{N-1} using exact Fraction up to N_EXACT=18 (or bit cap),
    then float64 up to N. Returns None if refused or overflows before step 12.
    """
    env_r = {"1": Fraction(1), "2": Fraction(2), "x": x_rat, "t": t0_rat, "n": Fraction(1)}
    seq_r: List[Fraction] = [t0_rat]
    hit_cap = False
    for k in range(1, min(N, 18)):
        env_r["n"] = Fraction(k)
        nxt = eval_ast_rat(node, env_r)
        if nxt is None:
            if seq_r[-1].numerator.bit_length() > EXACT_BIT_CAP // 2 or seq_r[-1].denominator.bit_length() > EXACT_BIT_CAP // 2:
                hit_cap = True
                break
            ef = {"1": 1.0, "2": 2.0, "x": float(x_rat), "t": safe_float(seq_r[-1]), "n": float(k)}
            if eval_ast_flt(node, ef) is None:
                return None
            hit_cap = True
            break
        seq_r.append(nxt)
        env_r["t"] = nxt

    seq_f = [safe_float(v) for v in seq_r]
    tf = seq_f[-1]
    xf = float(x_rat)
    for k in range(len(seq_r), N):
        ef = {"1": 1.0, "2": 2.0, "x": xf, "t": tf, "n": float(k)}
        nf = eval_ast_flt(node, ef)
        if nf is None:
            return None
        if not math.isfinite(nf) or abs(nf) > 1e100:
            seq_f.append(float("inf"))
            break
        seq_f.append(nf)
        tf = nf
    return seq_f

def fold_and_classify(B: str, A0: float, terms: Optional[List[float]]) -> Tuple[str, Optional[float]]:
    if terms is None:
        return ("refused", None)
    A = A0
    seq = [A]
    for tk in terms:
        if not math.isfinite(tk):
            return ("divergent", None)
        nxt = eval_b_flt(B, A, tk)
        if nxt is None:
            return ("refused", None)
        if not math.isfinite(nxt) or abs(nxt) > 1e100:
            return ("divergent", None)
        A = nxt
        seq.append(A)
    if abs(A) > 1e10:
        return ("divergent", None)
    # Constant check
    if len(seq) >= 10 and all(abs(seq[-1] - seq[-1 - k]) < 1e-14 for k in range(1, 6)) and abs(seq[3] - seq[2]) < 1e-14:
        return ("closed_form", A)
    # Period check
    for per in range(2, 5):
        if len(seq) >= 20 and all(abs(seq[-1 - k] - seq[-1 - k - per]) < 1e-10 for k in range(per * 2)):
            if abs(seq[-1] - seq[-2]) > 1e-7:
                return ("periodic", None)
    tail = [abs(seq[k] - seq[k - 1]) for k in range(len(seq) - 5, len(seq))]
    if max(tail) < 1e-8:
        return ("convergent", A)
    if tail[-1] < 0.99 * tail[0] and max(tail) < 1e-2:
        return ("convergent", A)
    mags = [abs(v) for v in seq[-6:]]
    if all(mags[i + 1] > mags[i] + 1e-8 for i in range(5)) and mags[-1] > 10.0:
        return ("divergent", None)
    return ("undetermined", None)

def run_family_c():
    t0 = time.time()
    gridC = [
        {"t": Fraction(2), "n": Fraction(3), "x": Fraction(5), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(3), "n": Fraction(5), "x": Fraction(2), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(1, 2), "n": Fraction(4), "x": Fraction(3, 2), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(-1, 3), "n": Fraction(2), "x": Fraction(7, 5), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(5, 3), "n": Fraction(7), "x": Fraction(-1, 2), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(7, 2), "n": Fraction(1), "x": Fraction(3, 7), "1": Fraction(1), "2": Fraction(2)},
        {"t": Fraction(1), "n": Fraction(2), "x": Fraction(0), "1": Fraction(1), "2": Fraction(2)},
    ]
    levels, raw_counts = build_pool(["t", "n", "x", "1", "2"], gridC, 2)

    # Term recurrences of size 1..2 where t or n appears
    g_cands = []
    for s in (1, 2):
        for item in levels[s]:
            if ("t" in item[3]) or ("n" in item[3]):
                g_cands.append(item)

    outcome_counts = Counter()
    matches = MatchCollector()
    noncat_sigs: Dict[tuple, Dict[str, Any]] = {}
    total_instances = 0

    X_TEST = [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)]

    for node, size, ops, uv, _ in g_cands:
        g_str = ast_to_str(node)
        has_x = "x" in uv
        t0_choices = [("1", Fraction(1)), ("x", None)] if has_x else [("1", Fraction(1))]

        for t0_label, t0_fixed in t0_choices:
            t0_screen = Fraction(1, 2) if t0_fixed is None else t0_fixed
            terms_screen = gen_term_seq(node, t0_screen, Fraction(1, 2), N=32)

            for B in BINARY_OPS:
                for A0 in (0.0, 1.0):
                    total_instances += 1
                    out, lim = fold_and_classify(B, A0, terms_screen)
                    outcome_counts[out] += 1
                    widened = False
                    if out != "convergent" or lim is None:
                        original_out = out
                        if not has_x and t0_label == "1":
                            continue
                        for xs in EXTRA_C:
                            t0v = xs if t0_fixed is None else t0_fixed
                            ts = gen_term_seq(node, t0v, xs, N=45)
                            o3, l3 = fold_and_classify(B, A0, ts)
                            if o3 in ("convergent", "closed_form") and l3 is not None:
                                out, lim = o3, l3
                                widened = True
                                break
                        if not widened:
                            continue
                    SCREEN_AUDIT["C_accum_rec"]["additional_admitted" if widened else "original_admitted"] += 1
                    before_matches = len(matches)

                    used_ops = ops | {B}
                    expr = f"fold({B}, A0={int(A0)}, t0={t0_label}, t'={g_str})"

                    if not has_x and t0_label == "1":
                        # Constant match check (run to N=80 for precision)
                        t_hi = gen_term_seq(node, Fraction(1), Fraction(1, 2), N=80)
                        o_hi, l_hi = fold_and_classify(B, A0, t_hi)
                        if o_hi == "convergent" and l_hi is not None:
                            matched_c = False
                            for cname, cval in CATALOG_CONSTS.items():
                                if approx_eq(l_hi, cval, 1e-6):
                                    matches.append({
                                        "family": "C_accum_rec",
                                        "size": size + 1,
                                        "expr": expr,
                                        "used_ops": ";".join(sorted(used_ops)),
                                        "target": cname,
                                        "target_kind": "constant",
                                        "domain_status": "constant",
                                        "basin": f"A0={int(A0)}, t0=1",
                                        "matched_x_count": 1,
                                        "domain_x_count": 1,
                                    })
                                    matched_c = True
                            if not matched_c:
                                sig = ("const", round(l_hi, 6))
                                if abs(l_hi - round(l_hi)) > 1e-4 and sig not in noncat_sigs:
                                    noncat_sigs[sig] = {
                                        "family": "C_accum_rec",
                                        "size": size + 1,
                                        "expr": expr,
                                        "used_ops": ";".join(sorted(used_ops)),
                                        "val_at_half": round(l_hi, 8),
                                        "val_at_1": round(l_hi, 8),
                                        "val_at_2": round(l_hi, 8),
                                        "val_at_3": round(l_hi, 8),
                                    }
                    else:
                        # Parametric in x: evaluate on X_TEST (N=45)
                        x_lims: Dict[Fraction, float] = {}
                        for xv in X_TEST:
                            t0v = xv if t0_fixed is None else t0_fixed
                            ts = gen_term_seq(node, t0v, xv, N=45)
                            o, l = fold_and_classify(B, A0, ts)
                            if o in ("convergent", "closed_form") and l is not None:
                                x_lims[xv] = l
                        if len(x_lims) < 3:
                            continue
                        matched_u = False
                        for opname in ALL_UNARY:
                            pass  # Self-matches are retained separately for alternative spellings.
                            ok_xs = []
                            bad = False
                            for xv, lv in x_lims.items():
                                cv = catalog_unary(opname, float(xv))
                                if cv is None:
                                    continue
                                if approx_eq(lv, cv, 1e-6):
                                    ok_xs.append(str(xv))
                                else:
                                    bad = True
                                    break
                            if not bad and len(ok_xs) >= 3:
                                dom_xs = [str(xv) for xv in X_TEST if catalog_unary(opname, float(xv)) is not None]
                                cov = "strict_on_grid" if set(ok_xs) == set(dom_xs) else "domain_restricted"
                                matches.append({
                                    "family": "C_accum_rec",
                                    "size": size + 1,
                                    "expr": expr,
                                    "used_ops": ";".join(sorted(used_ops)),
                                    "target": opname,
                                    "target_kind": "unary_op",
                                    "domain_status": cov,
                                    "basin": f"x in [{ok_xs[0]}..{ok_xs[-1]}] ({len(ok_xs)}/{len(dom_xs)} dom pts)",
                                    "matched_x_count": len(ok_xs),
                                    "domain_x_count": len(dom_xs),
                                })
                                if opname not in used_ops:
                                    matched_u = True
                        if not matched_u:
                            kpts = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2)]
                            if all(kp in x_lims for kp in kpts):
                                sig = tuple(round(x_lims[kp], 5) for kp in kpts)
                                if not (len(set(sig)) == 1 and sig[0] in (0.0, 1.0, 2.0, -1.0)):
                                    if sig not in noncat_sigs:
                                        noncat_sigs[sig] = {
                                            "family": "C_accum_rec",
                                            "size": size + 1,
                                            "expr": expr,
                                            "used_ops": ";".join(sorted(used_ops)),
                                            "val_at_half": round(x_lims[Fraction(1, 2)], 8),
                                            "val_at_1": round(x_lims[Fraction(1)], 8),
                                            "val_at_2": round(x_lims[Fraction(2)], 8),
                                            "val_at_3": round(x_lims.get(Fraction(3), float("nan")), 8),
                                        }

                    matches.flush(widened)
                    if widened:
                        for m in matches[before_matches:]:
                            m["screening"] = "widened"
                            SCREEN_AUDIT["C_accum_rec"]["matches"].append({"expr": m["expr"], "target": m["target"], "original_outcome": original_out})

    return {
        "raw_counts": raw_counts,
        "term_recurrences": len(g_cands),
        "total_instances": total_instances,
        "outcome_counts": dict(outcome_counts),
        "matches": matches,
        "noncatalog": list(noncat_sigs.values()),
        "elapsed_s": round(time.time() - t0, 2),
    }

def write_csv(path: Path, rows: List[Dict[str, Any]]) -> None:
    if not rows:
        path.write_text("")
        return
    with path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

def main():
    SELF_MATCHES.clear()
    print("Running Family A (1-var iteration, size <= 3)...")
    resA = run_family_a()
    print(f"  Done in {resA['elapsed_s']}s | cands={resA['distinct_with_a']} | matches={len(resA['matches'])} | noncat={len(resA['noncatalog'])}", flush=True)
    print("  Outcomes A:", resA["outcome_counts"])

    print("Running Family B (2-var coupled iteration, (1,<=3)+(2,2))...")
    resB = run_family_b()
    print(f"  Done in {resB['elapsed_s']}s | pairs={resB['pairs_enumerated']} | matches={len(resB['matches'])} | noncat={len(resB['noncatalog'])}")
    print("  Outcomes B:", resB["outcome_counts"])

    print("Running Family C (accumulations with enumerated t' = g(t,n,x), size <= 2)...")
    resC = run_family_c()
    print(f"  Done in {resC['elapsed_s']}s | instances={resC['total_instances']} | matches={len(resC['matches'])} | noncat={len(resC['noncatalog'])}")
    print("  Outcomes C:", resC["outcome_counts"])

    all_matches = resA["matches"] + resB["matches"] + resC["matches"]
    for m in all_matches:
        m.setdefault("screening", "original")
    (OUT_DIR / "stage4_screening_audit.json").write_text(json.dumps(SCREEN_AUDIT, indent=2), encoding="utf-8")
    write_csv(OUT_DIR / "family_a_matches.csv", resA["matches"])
    write_csv(OUT_DIR / "family_a_noncatalog.csv", resA["noncatalog"])
    write_csv(OUT_DIR / "family_b_matches.csv", resB["matches"])
    write_csv(OUT_DIR / "family_b_noncatalog.csv", resB["noncatalog"])
    write_csv(OUT_DIR / "family_c_matches.csv", resC["matches"])
    write_csv(OUT_DIR / "family_c_noncatalog.csv", resC["noncatalog"])
    write_csv(OUT_DIR / "stage4_all_routes.csv", all_matches)
    write_csv(OUT_DIR / "stage4_self_matches.csv", SELF_MATCHES)

    summary = {
        "family_a": {k: v for k, v in resA.items() if k not in ("matches", "noncatalog")},
        "family_b": {k: v for k, v in resB.items() if k not in ("matches", "noncatalog")},
        "family_c": {k: v for k, v in resC.items() if k not in ("matches", "noncatalog")},
        "total_matches": len(all_matches),
        "matches_by_target": dict(Counter(m["target"] for m in all_matches)),
    }
    (OUT_DIR / "stage4_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print("\n=== ALL CATALOG MATCHES BY TARGET ===")
    print(json.dumps(summary["matches_by_target"], indent=2))
    print("\n=== SAMPLE MATCHES (up to 40) ===")
    for m in all_matches[:40]:
        print(f"  [{m['family']:14s}] sz={m['size']} -> {m['target']:8s} ({m['domain_status']:17s}) ops={{{m['used_ops']}}} | {m['expr']}")

if __name__ == "__main__":
    main()
