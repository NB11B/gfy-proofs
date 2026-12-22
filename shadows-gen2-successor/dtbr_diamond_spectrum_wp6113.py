#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.113) — Complete Diamond K4-e 120-Permutation Spectrum & Bowtie B5 Holonomy Law.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Enumerates ALL 5! = 120 edge orderings of diamond K4-e (uniform p=2) -> exact trace spectrum.
  2. Derives & verifies the exact symbolic Bowtie B5 holonomy coupling formula across ALL 2^6?
     Tests exact closed form against 5x5 matrix multiplication over multiple prime tuples!
"""

from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
from collections import Counter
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


def graph_trace(n: int, edges: list[tuple[int, int, int]]) -> Fraction:
    M = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for i, j, p in edges:
        M = mat_mul_n(mat_pair_n(n, i, j, p), M)
    return sum(M[a][a] for a in range(n))


def vertex_product(n: int, edges: list[tuple[int, int, int]]) -> Fraction:
    total = Fraction(0)
    for v in range(n):
        term = Fraction(1)
        for i, j, p in edges:
            if v == i or v == j:
                term *= Fraction(p - 1, p)
        total += term
    return total


def bowtie_hol_formula(p: int, q: int, r: int, s: int, t: int, u: int) -> Fraction:
    # Exact formula derived from M_00 coupling:
    #   (1 - 1/s)(1 - 1/u) / (p*q*r) + (1 - 1/p)(1 - 1/r) / (s*t*u) + 1 / (p*q*r*s*t*u)
    return (
        Fraction((s - 1) * (u - 1), p * q * r * s * u)
        + Fraction((p - 1) * (r - 1), p * r * s * t * u)
        + Fraction(1, p * q * r * s * t * u)
    )


def main() -> int:
    # 1. All 5! = 120 permutations of diamond K4-e (uniform p=2)
    base_edges = [(0, 1, 2), (1, 2, 2), (0, 2, 2), (2, 3, 2), (3, 0, 2)]
    vp_d = vertex_product(4, base_edges)
    counts: Counter[Fraction] = Counter()
    for perm in itertools.permutations(base_edges):
        counts[graph_trace(4, list(perm))] += 1
    spectrum = [
        {"trace": str(tr), "num_over_32": int(tr * 32), "delta_hol": str(tr - vp_d), "count": cnt}
        for tr, cnt in sorted(counts.items())
    ]

    # 2. Verify exact Bowtie B5 holonomy formula on 6 diverse 6-edge tuples
    b_tuples = [
        (2, 2, 2, 2, 2, 2),
        (2, 3, 5, 7, 11, 13),
        (3, 5, 2, 7, 2, 11),
        (2, 3, 2, 5, 7, 5),
        (4, 3, 2, 5, 6, 7),
        (5, 3, 7, 2, 11, 3),
    ]
    b_ok = True
    b_rows = []
    for p, q, r, s, t, u in b_tuples:
        edges = [(0, 1, p), (1, 2, q), (2, 0, r), (0, 3, s), (3, 4, t), (4, 0, u)]
        tr = graph_trace(5, edges)
        vp = vertex_product(5, edges)
        actual_hol = tr - vp
        pred_hol = bowtie_hol_formula(p, q, r, s, t, u)
        if actual_hol != pred_hol:
            b_ok = False
        b_rows.append({
            "params": [p, q, r, s, t, u],
            "actual_hol": str(actual_hol),
            "pred_hol": str(pred_hol),
            "exact_match": (actual_hol == pred_hol),
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.113",
        "float_free": True,
        "rng_free": True,
        "diamond_permutations": 120,
        "diamond_distinct_traces": len(spectrum),
        "diamond_spectrum": spectrum,
        "bowtie_formula": "(s-1)(u-1)/(pqrsu) + (p-1)(r-1)/(prstu) + 1/(pqrstu)",
        "bowtie_checks": len(b_rows),
        "bowtie_all_exact": b_ok,
        "bowtie_rows": b_rows,
        "all_ok": bool(sum(x["count"] for x in spectrum) == 120 and b_ok),
    }

    out = HERE / "dtbr_wp6113_diamond_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6113_SPECTRUM_BOWTIE: distinct={len(spectrum)} bowtie_ok={b_ok} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
