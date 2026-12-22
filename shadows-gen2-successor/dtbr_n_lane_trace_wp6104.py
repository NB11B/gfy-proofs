#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.104) — Non-Diagonal 3-Edge m=1 Check & General n-Lane Path Trace Law.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Exhaustively checks c1_4(p, q, r) == p * q * r for ALL p, q, r in 2..40.
  2. Verifies the universal n-lane path-chain trace formula across n in {3, 4, 5, 6}:
       tr(M_{p_1,...,p_{n-1}}) = n - 2 * sum(1/p_i) + sum(1/(p_i * p_{i+1}))
     against exact n x n matrix multiplication over random-free deterministic parameter tuples!
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def c1_4(p: int, q: int, r: int) -> int:
    return 3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r


def mat_pair_n(n: int, i: int, j: int, p: int) -> list[list[Fraction]]:
    M = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    M[i][i] = Fraction(p - 1, p)
    M[i][j] = Fraction(1, p)
    M[j][i] = Fraction(1, p)
    M[j][j] = Fraction(p - 1, p)
    return M


def mat_mul_n(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def trace_formula(ps: list[int]) -> Fraction:
    n = len(ps) + 1
    s1 = sum(Fraction(1, p) for p in ps)
    s2 = sum(Fraction(1, ps[i] * ps[i + 1]) for i in range(len(ps) - 1))
    return Fraction(n) - 2 * s1 + s2


def main() -> int:
    # 1. Exhaustive m = 1 check over p, q, r in 2..40
    m1_sols = []
    for p in range(2, 41):
        for q in range(2, 41):
            for r in range(2, 41):
                if c1_4(p, q, r) == p * q * r:
                    m1_sols.append([p, q, r])

    # 2. Universal n-lane trace law across n in {3, 4, 5, 6}
    test_tuples = {
        3: [[2, 2], [2, 3], [3, 5], [4, 7]],
        4: [[2, 2, 2], [2, 3, 5], [3, 2, 3], [4, 5, 12]],
        5: [[2, 2, 2, 2], [2, 3, 5, 7], [3, 2, 3, 5], [4, 3, 2, 5]],
        6: [[2, 2, 2, 2, 2], [2, 3, 5, 7, 11], [3, 4, 5, 6, 7], [5, 2, 3, 2, 5]],
    }
    n_checks = 0
    n_ok = True
    n_summary = []
    for n, tuples in test_tuples.items():
        ok_this = True
        for ps in tuples:
            M = [[Fraction(1 if a == b else 0) for b in range(n)] for a in range(n)]
            for idx, p in enumerate(ps):
                M = mat_mul_n(mat_pair_n(n, idx, idx + 1, p), M)
            tr_actual = sum(M[a][a] for a in range(n))
            tr_pred = trace_formula(ps)
            n_checks += 1
            if tr_actual != tr_pred:
                ok_this = False
                n_ok = False
        n_summary.append({"n_lanes": n, "tuples_checked": len(tuples), "all_exact": ok_this})

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.104",
        "float_free": True,
        "rng_free": True,
        "m1_range": [2, 40],
        "m1_solutions": m1_sols,
        "m1_exact_3_solutions": (m1_sols == [[2, 2, 6], [3, 2, 3], [6, 2, 2]]),
        "universal_trace_formula": "n - 2*sum(1/p_i) + sum(1/(p_i * p_{i+1}))",
        "n_lane_checks": n_checks,
        "n_lane_all_ok": n_ok,
        "n_lane_summary": n_summary,
        "all_ok": bool(m1_sols == [[2, 2, 6], [3, 2, 3], [6, 2, 2]] and n_ok),
    }

    out = HERE / "dtbr_wp6104_n_lane_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6104_N_LANE_TRACE: all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
