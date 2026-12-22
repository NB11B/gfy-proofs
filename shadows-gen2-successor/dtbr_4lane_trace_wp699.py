#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.99) — Global (3,5) Uniqueness Check & 3-Edge 4-Lane M_{p,q,r} Trace Sweep.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Verifies over all p, q in 2..200 that p | (2q-1) and q | (2p-1) holds ONLY at (3,5) and (5,3).
  2. Computes exact cleared-denominator trace of 4-lane M_{p,q,r} = m23_r ∘ m12_q ∘ m01_p:
       trNum4(p, q, r) = p*q*r + c1_4(p, q, r)
     and sweeps all (p, q, r) in {2..25}^3 checking full cancellation (pqr | c1_4(p, q, r)).
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def mat_pair4(i: int, j: int, p: int) -> list[list[Fraction]]:
    M = [[Fraction(1 if r == c else 0) for c in range(4)] for r in range(4)]
    M[i][i] = Fraction(p - 1, p)
    M[i][j] = Fraction(1, p)
    M[j][i] = Fraction(1, p)
    M[j][j] = Fraction(p - 1, p)
    return M


def mat_mul4(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def c1_4(p: int, q: int, r: int) -> int:
    # Exact formula verified below against matrix multiplication
    return 3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r


def main() -> int:
    # 1. Exhaustive (p, q) in 2..200 check for 2-edge full cancellation
    two_edge_full = []
    for p in range(2, 201):
        for q in range(2, 201):
            if (2 * q - 1) % p == 0 and (2 * p - 1) % q == 0:
                two_edge_full.append([p, q])

    # 2. Verify exact 4-lane trace formula against matrix multiplication on p,q,r in 2..5
    formula_ok = True
    for p in range(2, 6):
        for q in range(2, 6):
            for r in range(2, 6):
                M = mat_mul4(mat_pair4(2, 3, r), mat_mul4(mat_pair4(1, 2, q), mat_pair4(0, 1, p)))
                tr = sum(M[i][i] for i in range(4))
                expected = Fraction(p * q * r + c1_4(p, q, r), p * q * r)
                if tr != expected:
                    formula_ok = False

    # 3. Sweep (p, q, r) in {2..25}^3 for FULL 4-lane trace cancellation: pqr | c1_4(p, q, r)
    # Note: c1_4(p, q, r) = 3pqr - 2(pq+pr+qr) + (p+q+r) - 1, so p | c1_4 <=> p | (q + r - 2qr - 1)
    three_edge_full = []
    three_edge_pair_gcd = 0
    for p in range(2, 26):
        for q in range(2, 26):
            for r in range(2, 26):
                val = c1_4(p, q, r)
                g = math.gcd(val, p * q * r)
                if g > 1:
                    three_edge_pair_gcd += 1
                if val % (p * q * r) == 0:
                    three_edge_full.append([p, q, r, val, val // (p * q * r)])

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.99",
        "float_free": True,
        "rng_free": True,
        "two_edge_full_cancel_2_to_200": two_edge_full,
        "two_edge_exact_35_53_only": (two_edge_full == [[3, 5], [5, 3]]),
        "four_lane_trace_formula_verified_2_to_5": formula_ok,
        "c1_4_formula": "3*p*q*r - 2*p*q - 2*p*r - 2*q*r + p + r",
        "three_edge_range": [2, 25],
        "three_edge_gcd_gt_1_count": three_edge_pair_gcd,
        "three_edge_full_cancel_solutions": three_edge_full,
        "all_ok": bool(two_edge_full == [[3, 5], [5, 3]] and formula_ok),
    }

    out = HERE / "dtbr_wp699_4lane_trace_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP699_4LANE_TRACE: all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
