#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.115) — Complete K4 720-Permutation Spectrum & 3-Triangle Bouquet Hub-Product Test.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Enumerates ALL 6! = 720 edge orderings of complete graph K4 (uniform p=2) -> exact trace spectrum
     and one witness ordering per spectral value.
  2. Tests the 3-triangle bouquet (7 lanes, 3 cycles glued at hub 0) against:
       M_00(B) == M_00(C1) * M_00(C2) * M_00(C3)
     and checks edge-order invariance between cycle blocks!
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


def eval_graph(n: int, edges: list[tuple[int, int, int]]) -> list[list[Fraction]]:
    M = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for i, j, p in edges:
        M = mat_mul_n(mat_pair_n(n, i, j, p), M)
    return M


def vertex_product(n: int, edges: list[tuple[int, int, int]]) -> Fraction:
    total = Fraction(0)
    for v in range(n):
        term = Fraction(1)
        for i, j, p in edges:
            if v == i or v == j:
                term *= Fraction(p - 1, p)
        total += term
    return total


def main() -> int:
    # 1. All 6! = 720 permutations of complete graph K4 (uniform p=2)
    k4_edges = [(0, 1, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2), (0, 2, 2), (1, 3, 2)]
    vp_k4 = vertex_product(4, k4_edges)
    counts: Counter[Fraction] = Counter()
    witnesses: dict[int, list[list[int]]] = {}
    for perm in itertools.permutations(k4_edges):
        M = eval_graph(4, list(perm))
        tr = sum(M[a][a] for a in range(4))
        counts[tr] += 1
        num64 = int(tr * 64)
        if num64 not in witnesses:
            witnesses[num64] = [[i, j] for i, j, _ in perm]

    spectrum = [
        {
            "trace": str(tr),
            "num_over_64": int(tr * 64),
            "delta_hol": str(tr - vp_k4),
            "count": cnt,
            "witness": witnesses[int(tr * 64)],
        }
        for tr, cnt in sorted(counts.items())
    ]

    # 2. 3-triangle bouquet (7 lanes, 3 cycles glued at hub 0)
    bouquet_cases = [
        ((2, 2, 2), (2, 2, 2), (2, 2, 2)),
        ((2, 3, 5), (3, 5, 7), (2, 5, 11)),
        ((2, 3, 2), (4, 3, 5), (3, 2, 7)),
    ]
    b_rows = []
    b_ok = True
    for c1, c2, c3 in bouquet_cases:
        e1 = [(0, 1, c1[0]), (1, 2, c1[1]), (2, 0, c1[2])]
        e2 = [(0, 3, c2[0]), (3, 4, c2[1]), (4, 0, c2[2])]
        e3 = [(0, 5, c3[0]), (5, 6, c3[1]), (6, 0, c3[2])]
        M_123 = eval_graph(7, e1 + e2 + e3)
        M_312 = eval_graph(7, e3 + e1 + e2)
        m00_c1 = Fraction((c1[0] - 1) * (c1[2] - 1) * c1[1] + 1, c1[0] * c1[1] * c1[2])
        m00_c2 = Fraction((c2[0] - 1) * (c2[2] - 1) * c2[1] + 1, c2[0] * c2[1] * c2[2])
        m00_c3 = Fraction((c3[0] - 1) * (c3[2] - 1) * c3[1] + 1, c3[0] * c3[1] * c3[2])
        pred_m00 = m00_c1 * m00_c2 * m00_c3
        ok_m00 = (M_123[0][0] == pred_m00)
        ok_inv = (sum(M_123[a][a] for a in range(7)) == sum(M_312[a][a] for a in range(7)))
        if not (ok_m00 and ok_inv):
            b_ok = False
        b_rows.append({
            "cycles": [list(c1), list(c2), list(c3)],
            "actual_m00": str(M_123[0][0]),
            "pred_m00_product": str(pred_m00),
            "m00_product_exact": ok_m00,
            "block_order_invariant": ok_inv,
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.115",
        "float_free": True,
        "rng_free": True,
        "k4_permutations": 720,
        "k4_distinct_traces": len(spectrum),
        "k4_spectrum": spectrum,
        "bouquet_3_triangles_checks": len(b_rows),
        "bouquet_hub_product_all_exact": b_ok,
        "bouquet_rows": b_rows,
        "all_ok": bool(sum(x["count"] for x in spectrum) == 720 and b_ok),
    }

    out = HERE / "dtbr_wp6115_k4_bouquet_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6115_K4_BOUQUET: distinct={len(spectrum)} bouquet_ok={b_ok} sha256={digest}")
    for s in spectrum:
        print(f"  K4 tr={s['trace']:>5s} ({s['num_over_64']}/64) delta={s['delta_hol']:>5s} count={s['count']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
