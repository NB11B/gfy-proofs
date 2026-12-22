#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.97) — Alternating-Chain Phase Diagram & (3,5) Valuation Diagnostic.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Tracks exact v_3 and v_5 valuations along (m12_5 ∘ m01_3)^k(e0) vs (m12_5 ∘ m01_2)^k(e0) for k in 1..10.
  2. Sweeps all 36 pairs (p, q) in {2,3,4,5,6,7}^2 and k in 1..10, checking:
     - Exact reduced max_den(s_k)
     - Ratio max_den(s_k) / (p * q)^k
     - Classification: EXACT_MULT vs PERIODIC_OR_CANCELLED vs SUB_BOUND
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def apply_pair(state: tuple[Fraction, Fraction, Fraction, Fraction], i: int, j: int, p: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    lst = list(state)
    wi, wj = lst[i], lst[j]
    lst[i] = ((p - 1) * wi + wj) / p
    lst[j] = (wi + (p - 1) * wj) / p
    return (lst[0], lst[1], lst[2], lst[3])


def max_den(state: tuple[Fraction, Fraction, Fraction, Fraction]) -> int:
    return max(x.denominator for x in state)


def v_p(n: int, p: int) -> int:
    if n == 0:
        return -1
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def main() -> int:
    e0 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

    # 1. Exact valuation trace for (p=3, q=5) and (p=2, q=5)
    trace_35 = []
    s35 = e0
    for k in range(1, 11):
        s35 = apply_pair(s35, 0, 1, 3)
        s35 = apply_pair(s35, 1, 2, 5)
        md = max_den(s35)
        trace_35.append({
            "k": k,
            "state": [str(x) for x in s35],
            "max_den": md,
            "v3": v_p(md, 3),
            "v5": v_p(md, 5),
        })

    trace_25 = []
    s25 = e0
    for k in range(1, 11):
        s25 = apply_pair(s25, 0, 1, 2)
        s25 = apply_pair(s25, 1, 2, 5)
        md = max_den(s25)
        trace_25.append({
            "k": k,
            "max_den": md,
            "v2": v_p(md, 2),
            "v5": v_p(md, 5),
        })

    # 2. Full 36-pair phase diagram for p, q in 2..7, k in 1..10
    phase = []
    exact_mult_pairs = []
    heavy_cancel_pairs = []
    bound_ok = True
    for p in range(2, 8):
        for q in range(2, 8):
            s = e0
            tight_all = True
            k10_den = 1
            for k in range(1, 11):
                s = apply_pair(s, 0, 1, p)
                s = apply_pair(s, 1, 2, q)
                md = max_den(s)
                b = (p * q) ** k
                if md > b:
                    bound_ok = False
                if md != b:
                    tight_all = False
                k10_den = md
            b10 = (p * q) ** 10
            cls = "EXACT_MULT" if tight_all else ("BOUNDED_COLLAPSE" if k10_den < b10 // 1000 else "PARTIAL_CANCEL")
            if tight_all:
                exact_mult_pairs.append([p, q])
            elif cls == "BOUNDED_COLLAPSE":
                heavy_cancel_pairs.append([p, q, k10_den])
            phase.append({
                "p": p,
                "q": q,
                "class": cls,
                "k10_max_den": k10_den,
                "k10_bound": b10,
                "k10_ratio_str": f"{Fraction(k10_den, b10)}",
                "k10_state_fixed_check": [str(x) for x in s],
            })

    # Check if (p=3, q=5) actually hits an exact algebraic fixed point or stays pinned!
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.97",
        "float_free": True,
        "rng_free": True,
        "universal_bound_36x10_ok": bound_ok,
        "exact_mult_pairs": exact_mult_pairs,
        "heavy_cancel_pairs_count": len(heavy_cancel_pairs),
        "trace_35_k1_to_k10": trace_35,
        "trace_25_k1_to_k10": trace_25,
        "phase_summary": [
            {k: v for k, v in row.items() if k != "k10_state_fixed_check"}
            for row in phase
        ],
        "all_ok": bool(bound_ok and len(phase) == 36),
    }

    out = HERE / "dtbr_wp697_phase_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP697_PHASE_DIAGRAM: all_ok={receipt['all_ok']} sha256={digest}")
    print("EXACT_MULT pairs:", exact_mult_pairs)
    print("HEAVY_CANCEL pairs (p, q, k10_den):", heavy_cancel_pairs)
    print("--- (p=3, q=5) trace ---")
    for r in trace_35:
        print(f"  k={r['k']:2d} max_den={r['max_den']:>8d} v3={r['v3']} v5={r['v5']} state={r['state']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
