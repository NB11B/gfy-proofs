#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.107) — Star-Graph K_{1,k} Trace Law & Path Falsification Sweeper.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Verifies K_{1,3} exact 4x4 matrix trace matches the inclusion-exclusion formula:
       tr(K_{1,3}) = 4 - 2*(1/p + 1/q + 1/r) + (1/pq + 1/pr + 1/qr) - 1/pqr
     across ALL 64 triples (p, q, r) in {2,3,4,5}^3, and falsifies trPath on 64/64!
  2. Verifies the universal K_{1,k} star formula:
       tr(K_{1,k}) = k + prod(1 - 1/p_i) - sum(1/p_i)
     across k in {1, 2, 3, 4, 5}.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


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


def star_formula(ps: list[int]) -> Fraction:
    k = len(ps)
    prod_term = Fraction(1)
    for p in ps:
        prod_term *= Fraction(p - 1, p)
    sum_inv = sum(Fraction(1, p) for p in ps)
    return Fraction(k) + prod_term - sum_inv


def path_formula(ps: list[int]) -> Fraction:
    n = len(ps) + 1
    s1 = sum(Fraction(1, p) for p in ps)
    s2 = sum(Fraction(1, ps[i] * ps[i + 1]) for i in range(len(ps) - 1))
    return Fraction(n) - 2 * s1 + s2


def main() -> int:
    # 1. All 64 triples for K_{1,3}
    k13_ok = True
    path_falsified_count = 0
    for p in range(2, 6):
        for q in range(2, 6):
            for r in range(2, 6):
                M = mat_mul_n(mat_pair_n(4, 0, 3, r), mat_mul_n(mat_pair_n(4, 0, 2, q), mat_pair_n(4, 0, 1, p)))
                tr = sum(M[a][a] for a in range(4))
                if tr != star_formula([p, q, r]):
                    k13_ok = False
                if tr != path_formula([p, q, r]):
                    path_falsified_count += 1

    # 2. Universal K_{1,k} check for k in 1..5
    star_cases = {
        1: [[2], [3], [5]],
        2: [[2, 3], [3, 5]],
        3: [[2, 3, 5], [3, 5, 7]],
        4: [[2, 3, 5, 7], [3, 4, 5, 6]],
        5: [[2, 3, 5, 7, 11], [2, 2, 3, 3, 5]],
    }
    k_checks = 0
    k_ok = True
    for k, tuples in star_cases.items():
        n = k + 1
        for ps in tuples:
            M = [[Fraction(1 if a == b else 0) for b in range(n)] for a in range(n)]
            for idx, p in enumerate(ps):
                M = mat_mul_n(mat_pair_n(n, 0, idx + 1, p), M)
            tr = sum(M[a][a] for a in range(n))
            k_checks += 1
            if tr != star_formula(ps):
                k_ok = False

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.107",
        "float_free": True,
        "rng_free": True,
        "k13_triples_checked": 64,
        "k13_star_formula_all_exact": k13_ok,
        "k13_path_formula_falsified": path_falsified_count,
        "universal_k_star_formula": "k + prod(1 - 1/p_i) - sum(1/p_i)",
        "universal_k_checks": k_checks,
        "universal_k_all_exact": k_ok,
        "witness_222": {
            "star_k13_trace": str(star_formula([2, 2, 2])),
            "path_p4_trace": str(path_formula([2, 2, 2])),
        },
        "all_ok": bool(k13_ok and path_falsified_count == 64 and k_ok),
    }

    out = HERE / "dtbr_wp6107_star_k13_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6107_STAR_K13: all_ok={receipt['all_ok']} path_falsified={path_falsified_count}/64 sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
