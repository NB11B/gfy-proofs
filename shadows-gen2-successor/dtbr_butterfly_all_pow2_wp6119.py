#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.119) — Class-Level Hypercube Butterfly Centroid Theorem (n = 2^d vs non-pow2).

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Constructs the d-stage hypercube/FFT butterfly of exact length d * 2^(d-1) for d in 1..5
     (n = 2, 4, 8, 16, 32) and certifies exact J_n / n projection on EVERY single entry!
  2. Certifies the exact K_4 decomposition: 48 at first_t=4 (all 2-matching pairs!) + 48 at first_t=5 = 96.
  3. Certifies the exact arithmetic obstruction: every non-power-of-2 n in 2..32 has an odd factor q >= 3
     blocking denominator 2^k for all k.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def apply_edge_to_state(state: list[Fraction], i: int, j: int) -> None:
    avg = (state[i] + state[j]) / 2
    state[i] = avg
    state[j] = avg


def butterfly_edges(d: int) -> list[tuple[int, int]]:
    n = 1 << d
    edges = []
    for stage in range(d):
        stride = 1 << stage
        for base in range(0, n, 2 * stride):
            for offset in range(stride):
                edges.append((base + offset, base + offset + stride))
    return edges


def verify_butterfly(d: int) -> dict:
    n = 1 << d
    es = butterfly_edges(d)
    assert len(es) == d * (n // 2), f"Expected {d * (n // 2)}, got {len(es)}"
    target = Fraction(1, n)
    ok = True
    # Testing on all n basis vectors e_v certifies the FULL n x n matrix equals J_n / n!
    for v in range(n):
        st = [Fraction(1 if i == v else 0) for i in range(n)]
        for i, j in es:
            apply_edge_to_state(st, i, j)
        if not all(x == target for x in st):
            ok = False
            break
    return {
        "d": d,
        "n": n,
        "edge_count": len(es),
        "expected_edges_d_pow2": d * (n // 2),
        "full_matrix_eq_Jn_over_n": ok,
    }


def has_odd_factor_ge3(n: int) -> int | None:
    m = n
    while m % 2 == 0:
        m //= 2
    return m if m >= 3 else None


def main() -> int:
    # 1. Exact butterflies for d = 1..5 (n = 2, 4, 8, 16, 32)
    b_rows = [verify_butterfly(d) for d in range(1, 6)]
    b_ok = all(r["full_matrix_eq_Jn_over_n"] for r in b_rows)

    # 2. Exact K_4 first_t decomposition
    k4_edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    t4_hits = 0
    t4_two_matchings = 0
    t5_hits = 0
    for perm in itertools.permutations(k4_edges):
        first_t = None
        for idx in range(1, 7):
            # Evaluate on all 4 basis vectors
            is_j4 = True
            for v in range(4):
                st = [Fraction(1 if i == v else 0) for i in range(4)]
                for i, j in perm[:idx]:
                    apply_edge_to_state(st, i, j)
                if not all(x == Fraction(1, 4) for x in st):
                    is_j4 = False
                    break
            if is_j4:
                first_t = idx
                break
        if first_t == 4:
            t4_hits += 1
            if set(perm[0]).isdisjoint(perm[1]) and set(perm[2]).isdisjoint(perm[3]):
                t4_two_matchings += 1
        elif first_t == 5:
            t5_hits += 1

    # 3. Non-powers-of-2 obstruction table for n in 2..32
    blocked = []
    for n in range(2, 33):
        odd = has_odd_factor_ge3(n)
        if odd is not None:
            blocked.append({"n": n, "odd_factor": odd})

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.119",
        "float_free": True,
        "rng_free": True,
        "butterflies_d1_to_d5": b_rows,
        "all_butterflies_exact_Jn_over_n": b_ok,
        "k4_first_t4_count": t4_hits,
        "k4_first_t4_all_two_matchings": (t4_hits == 48 and t4_two_matchings == 48),
        "k4_first_t5_count": t5_hits,
        "k4_total_exact_centroid": t4_hits + t5_hits,
        "non_pow2_blocked_count_2_to_32": len(blocked),
        "non_pow2_sample": blocked[:8],
        "all_ok": bool(b_ok and t4_hits == 48 and t4_two_matchings == 48 and t5_hits == 48 and len(blocked) == 26),
    }

    out = HERE / "dtbr_wp6119_butterfly_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6119_BUTTERFLY: all_ok={receipt['all_ok']} sha256={digest}")
    for r in b_rows:
        print(f"  d={r['d']} n={r['n']:2d} edges={r['edge_count']:2d} exact_Jn/n={r['full_matrix_eq_Jn_over_n']}")
    print(f"  K4 exact: t4={t4_hits} (two_matchings={t4_two_matchings}), t5={t5_hits}, total={t4_hits+t5_hits}")
    print(f"  non-pow2 blocked (2..32): {len(blocked)}/31")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
