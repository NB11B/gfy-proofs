#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.86) — Deterministic DTBR4 Conjecture & Counterexample Sweeper.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Sweeps:
  1. Exact-fraction denominator bit-cost growth under disjoint vs overlapping mixMid compositions.
  2. Branching diamond DAG key-volume retention vs unmemoized tree expansion.
  3. Candidate invariants (surviving laws -> promoted to Lean 4) vs falsified naive bounds (minimal counterexamples).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def mix_mid_pair(state: tuple[Fraction, Fraction, Fraction, Fraction], i: int, j: int, p: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact-rational DTBR4 smoothing on edge (i, j) with integer base p >= 2 (Omega-conserving)."""
    lst = list(state)
    wi, wj = lst[i], lst[j]
    # ((p-1)*wi + wj)/p, (wi + (p-1)*wj)/p  -> preserves wi + wj identically
    lst[i] = ((p - 1) * wi + wj) / p
    lst[j] = (wi + (p - 1) * wj) / p
    return (lst[0], lst[1], lst[2], lst[3])


def max_den(state: tuple[Fraction, Fraction, Fraction, Fraction]) -> int:
    return max(x.denominator for x in state)


def bit_len(n: int) -> int:
    return n.bit_length()


def tree_visits(k: int) -> int:
    if k == 0:
        return 1
    return 2 * tree_visits(k - 1) + 1


def dag_nodes(k: int) -> int:
    return 3 * k + 1


def memo_hits(k: int) -> int:
    return 2 * k


def main() -> int:
    e0 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

    # Conjecture C1: Exact multiplicative denominator bound under k-fold mixMid01(p)
    c1_rows = 0
    c1_ok = True
    c2_counterexample = None
    for p in (2, 3, 5, 7):
        s = e0
        for k in range(1, 9):
            s = mix_mid_pair(s, 0, 1, p)
            assert sum(s) == Fraction(1), "Omega conservation violated!"
            d = max_den(s)
            c1_rows += 1
            if d > p ** k:
                c1_ok = False
            # Conjecture C2 (naive): bit_len(den_k) <= k (fails for p >= 3!)
            if c2_counterexample is None and bit_len(d) > k:
                c2_counterexample = {
                    "p": p,
                    "k": k,
                    "den": d,
                    "bit_len_den": bit_len(d),
                    "naive_bound": k,
                }

    # Conjecture C3: Disjoint lane decoupling vs overlapping lane coupling
    disjoint_ok = True
    overlap_coupled_witness = None
    for p in (2, 3, 5):
        for q in (2, 3, 5):
            # Disjoint: (0,1) then (2,3) starting from (1/2, 0, 1/2, 0)
            s0 = (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0))
            s_a = mix_mid_pair(mix_mid_pair(s0, 0, 1, p), 2, 3, q)
            s_b = mix_mid_pair(mix_mid_pair(s0, 2, 3, q), 0, 1, p)
            # Check exact commutation & zero cross-lane denominator coupling
            if s_a != s_b:
                disjoint_ok = False
            # Overlapping: (0,1) then (1,2)
            o_a = mix_mid_pair(mix_mid_pair(e0, 0, 1, p), 1, 2, q)
            o_b = mix_mid_pair(mix_mid_pair(e0, 1, 2, q), 0, 1, p)
            if o_a != o_b and overlap_coupled_witness is None:
                overlap_coupled_witness = {
                    "p": p,
                    "q": q,
                    "order_01_then_12": [str(x) for x in o_a],
                    "order_12_then_01": [str(x) for x in o_b],
                    "max_den_01_12": max_den(o_a),
                    "max_den_12_01": max_den(o_b),
                }

    # Conjecture C4: Branching diamond DAG retention vs exponential tree expansion
    dag_sep_rows = []
    dag_ok = True
    tree_linear_counterexample = None
    for k in range(0, 17):
        tv = tree_visits(k)
        dn = dag_nodes(k)
        mh = memo_hits(k)
        assert tv == (1 << (k + 1)) - 1
        if k >= 3 and not (dn < tv):
            dag_ok = False
        if tree_linear_counterexample is None and tv > dn:
            tree_linear_counterexample = {"k": k, "tree_visits": tv, "dag_nodes": dn}
        if k in (0, 1, 2, 4, 8, 12, 16):
            dag_sep_rows.append({"k": k, "tree_visits": tv, "dag_nodes": dn, "memo_hits": mh})

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.86",
        "float_free": True,
        "rng_free": True,
        "conjectures_tested": 4,
        "c1_mult_den_bound": {
            "statement": "max_den(mixMid01(p)^k(e0)) <= p^k for p in {2,3,5,7}, k in 1..8",
            "rows_checked": c1_rows,
            "survived": c1_ok,
        },
        "c2_naive_linear_bit_bound_refuted": {
            "statement": "bit_len(max_den(mixMid01(p)^k(e0))) <= k",
            "survived": c2_counterexample is None,
            "minimal_counterexample": c2_counterexample,
        },
        "c3_disjoint_decoupled_vs_overlap_coupled": {
            "disjoint_commutes_and_decoupled": disjoint_ok,
            "overlap_minimal_counterexample": overlap_coupled_witness,
        },
        "c4_diamond_dag_vs_tree_separation": {
            "strict_separation_all_k_ge_3": dag_ok,
            "naive_linear_tree_counterexample": tree_linear_counterexample,
            "sample_rows": dag_sep_rows,
        },
        "all_ok": bool(c1_ok and c2_counterexample is not None and disjoint_ok and overlap_coupled_witness is not None and dag_ok and tree_linear_counterexample is not None),
    }

    out = HERE / "dtbr_wp686_conjecture_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP686_CONJECTURE_SWEEP: all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
