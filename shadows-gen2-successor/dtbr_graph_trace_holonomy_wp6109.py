#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.109) — Universal Vertex-Product Tree Trace Law & Cycle-Holonomy Discovery.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Tests the candidate formula:
  V(G) = sum_{v in V} prod_{e incident to v} (1 - 1/p_e)
across:
  1. Acyclic trees: paths (P3..P6), stars (K1,2..K1,5), Y-tree (5 nodes), binary tree (7 nodes),
     under multiple edge orderings!
  2. Cycles: C3 (triangle), C4 (4-cycle), C5 (5-cycle) — measures exact cycle-holonomy residual
       delta_hol(C_m) = tr(M(C_m)) - V(C_m)!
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


def graph_trace(n: int, edges: list[tuple[int, int, int]]) -> Fraction:
    M = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
    for i, j, p in edges:
        M = mat_mul_n(mat_pair_n(n, i, j, p), M)
    return sum(M[a][a] for a in range(n))


def vertex_product_formula(n: int, edges: list[tuple[int, int, int]]) -> Fraction:
    total = Fraction(0)
    for v in range(n):
        term = Fraction(1)
        for i, j, p in edges:
            if v == i or v == j:
                term *= Fraction(p - 1, p)
        total += term
    return total


def main() -> int:
    trees = [
        ("P3", 3, [(0, 1, 2), (1, 2, 3)]),
        ("P4", 4, [(0, 1, 2), (1, 2, 3), (2, 3, 5)]),
        ("P5", 5, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 4, 7)]),
        ("P6", 6, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 4, 7), (4, 5, 11)]),
        ("K1_2", 3, [(0, 1, 3), (0, 2, 5)]),
        ("K1_3", 4, [(0, 1, 2), (0, 2, 3), (0, 3, 5)]),
        ("K1_4", 5, [(0, 1, 2), (0, 2, 3), (0, 3, 5), (0, 4, 7)]),
        ("K1_5", 6, [(0, 1, 2), (0, 2, 3), (0, 3, 5), (0, 4, 7), (0, 5, 11)]),
        ("Y_tree_5", 5, [(0, 1, 2), (1, 2, 3), (1, 3, 5), (3, 4, 7)]),
        ("Y_tree_5_rev", 5, [(3, 4, 7), (1, 3, 5), (0, 1, 2), (1, 2, 3)]),
        ("bin_tree_7", 7, [(0, 1, 2), (0, 2, 3), (1, 3, 5), (1, 4, 7), (2, 5, 11), (2, 6, 13)]),
        ("bin_tree_7_rev", 7, [(2, 6, 13), (2, 5, 11), (1, 4, 7), (1, 3, 5), (0, 2, 3), (0, 1, 2)]),
    ]
    tree_rows = []
    trees_all_ok = True
    for name, n, edges in trees:
        tr = graph_trace(n, edges)
        vp = vertex_product_formula(n, edges)
        ok = (tr == vp)
        if not ok:
            trees_all_ok = False
        tree_rows.append({"name": name, "n": n, "trace": str(tr), "vprod": str(vp), "exact_match": ok})

    cycles = [
        ("C3_222", 3, [(0, 1, 2), (1, 2, 2), (2, 0, 2)]),
        ("C3_235", 3, [(0, 1, 2), (1, 2, 3), (2, 0, 5)]),
        ("C3_357", 3, [(0, 1, 3), (1, 2, 5), (2, 0, 7)]),
        ("C4_2222", 4, [(0, 1, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2)]),
        ("C4_2357", 4, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 0, 7)]),
        ("C5_235711", 5, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 4, 7), (4, 0, 11)]),
    ]
    cycle_rows = []
    holonomy_matches_1_over_prod = True
    for name, n, edges in cycles:
        tr = graph_trace(n, edges)
        vp = vertex_product_formula(n, edges)
        delta = tr - vp
        prod_p = 1
        for _, _, p in edges:
            prod_p *= p
        expected_delta = Fraction(1, prod_p)
        if delta != expected_delta:
            holonomy_matches_1_over_prod = False
        cycle_rows.append({
            "name": name,
            "n": n,
            "trace": str(tr),
            "vprod": str(vp),
            "delta_hol": str(delta),
            "expected_1_over_prod": str(expected_delta),
            "matches_1_over_prod": (delta == expected_delta),
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.109",
        "float_free": True,
        "rng_free": True,
        "trees_tested": len(tree_rows),
        "trees_all_exact_match": trees_all_ok,
        "tree_rows": tree_rows,
        "cycles_tested": len(cycle_rows),
        "cycles_holonomy_eq_1_over_prod": holonomy_matches_1_over_prod,
        "cycle_rows": cycle_rows,
        "all_ok": bool(trees_all_ok and len(cycle_rows) == 6),
    }

    out = HERE / "dtbr_wp6109_holonomy_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6109_HOLONOMY: trees_ok={trees_all_ok} hol_1_over_prod={holonomy_matches_1_over_prod} sha256={digest}")
    for r in cycle_rows:
        print(f"  {r['name']:12s}: tr={r['trace']} vp={r['vprod']} delta={r['delta_hol']} (1/prod={r['expected_1_over_prod']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
