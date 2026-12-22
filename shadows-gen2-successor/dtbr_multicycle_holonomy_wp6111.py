#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.111) — Multi-Cycle Holonomy & Edge-Order Dependence Sweeper.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Tests:
  1. Bowtie graph B5 (two triangles sharing vertex 0, NO shared edge): exact holonomy vs sum(1/prod C_i).
  2. Diamond graph K4-e (two triangles sharing edge (0,2)): multiple edge orderings!
  3. Complete graph K4 (6 edges): multiple edge orderings!
  4. General cycle C_m for m in {3, 4, 5, 6, 7}: verifies delta_hol == 1 / prod(p_e).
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
    # 1. General single cycles C3..C7
    cm_rows = []
    cm_ok = True
    primes = [2, 3, 5, 7, 11, 13, 17]
    for m in range(3, 8):
        edges = [(i, (i + 1) % m, primes[i]) for i in range(m)]
        tr = graph_trace(m, edges)
        vp = vertex_product(m, edges)
        delta = tr - vp
        prod_p = 1
        for i in range(m):
            prod_p *= primes[i]
        ok = (delta == Fraction(1, prod_p))
        if not ok:
            cm_ok = False
        cm_rows.append({"m": m, "delta_hol": str(delta), "expected": str(Fraction(1, prod_p)), "ok": ok})

    # 2. Bowtie B5: C1=(0,1,2) with 2,3,5 and C2=(0,3,4) with 7,11,13
    b_edges_1 = [(0, 1, 2), (1, 2, 3), (2, 0, 5), (0, 3, 7), (3, 4, 11), (4, 0, 13)]
    b_edges_2 = [(0, 3, 7), (3, 4, 11), (4, 0, 13), (0, 1, 2), (1, 2, 3), (2, 0, 5)]
    b_tr1 = graph_trace(5, b_edges_1)
    b_tr2 = graph_trace(5, b_edges_2)
    b_vp = vertex_product(5, b_edges_1)
    b_naive_sum = Fraction(1, 2 * 3 * 5) + Fraction(1, 7 * 11 * 13)
    b_prod = Fraction(1, 2 * 3 * 5 * 7 * 11 * 13)
    b_delta = b_tr1 - b_vp

    # 3. Diamond K4-e: two triangles sharing diagonal (0, 2)
    d_edges_1 = [(0, 1, 2), (1, 2, 2), (0, 2, 2), (2, 3, 2), (3, 0, 2)]
    d_edges_2 = [(0, 1, 2), (0, 2, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2)]
    d_edges_3 = [(0, 1, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2), (0, 2, 2)]
    d_vp = vertex_product(4, d_edges_1)
    d_trs = [graph_trace(4, e) for e in (d_edges_1, d_edges_2, d_edges_3)]
    d_deltas = [str(t - d_vp) for t in d_trs]

    # 4. Complete graph K4 (uniform p=2)
    k4_1 = [(0, 1, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2), (0, 2, 2), (1, 3, 2)]
    k4_2 = [(0, 1, 2), (0, 2, 2), (0, 3, 2), (1, 2, 2), (1, 3, 2), (2, 3, 2)]
    k4_vp = vertex_product(4, k4_1)
    k4_tr1 = graph_trace(4, k4_1)
    k4_tr2 = graph_trace(4, k4_2)

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.111",
        "float_free": True,
        "rng_free": True,
        "single_cycles_c3_to_c7_all_exact": cm_ok,
        "single_cycles": cm_rows,
        "bowtie_b5": {
            "trace_order1": str(b_tr1),
            "trace_order2": str(b_tr2),
            "order_invariant": (b_tr1 == b_tr2),
            "vprod": str(b_vp),
            "delta_hol": str(b_delta),
            "naive_sum_1_over_prod_ci": str(b_naive_sum),
            "exact_residual_minus_naive": str(b_delta - b_naive_sum),
            "prod_all_edges": str(b_prod),
        },
        "diamond_k4_minus_e": {
            "vprod": str(d_vp),
            "traces": [str(t) for t in d_trs],
            "deltas": d_deltas,
            "order_dependent": (len(set(d_trs)) > 1),
        },
        "complete_k4_uniform_2": {
            "vprod": str(k4_vp),
            "trace_order1": str(k4_tr1),
            "trace_order2": str(k4_tr2),
            "delta1": str(k4_tr1 - k4_vp),
            "delta2": str(k4_tr2 - k4_vp),
            "order_dependent": (k4_tr1 != k4_tr2),
        },
        "all_ok": bool(cm_ok and len(set(d_trs)) > 1),
    }

    out = HERE / "dtbr_wp6111_multicycle_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6111_MULTICYCLE: cm_ok={cm_ok} diamond_order_dep={receipt['diamond_k4_minus_e']['order_dependent']} k4_order_dep={receipt['complete_k4_uniform_2']['order_dependent']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
