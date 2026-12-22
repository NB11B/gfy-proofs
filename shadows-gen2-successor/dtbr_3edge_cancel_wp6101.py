#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.101) — 3-Edge Full-Cancellation Empirical Test & Diagonal p=r Classification.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Iterates all 13 full-cancellation 3-edge triples from WP 6.99 along (m23_r o m12_q o m01_p)^k(e0)
     for k in 1..6 and compares max_den against (p*q*r)^k and generic control triples.
  2. Sweeps the diagonal p = r family c1_4(p, q, p) = p * (3*p*q - 2*p - 4*q + 2) for p, q in 2..300
     for m in {1, 2} where c1_4(p, q, p) = m * p^2 * q.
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


def c1_4(p: int, q: int, r: int) -> int:
    return 3 * p * q * r - 2 * p * q - 2 * p * r - 2 * q * r + p + r


def eval_triple(p: int, q: int, r: int, k_max: int = 6) -> dict:
    s = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    for _ in range(k_max):
        s = apply_pair(s, 0, 1, p)
        s = apply_pair(s, 1, 2, q)
        s = apply_pair(s, 2, 3, r)
    md = max_den(s)
    b = (p * q * r) ** k_max
    return {
        "triple": [p, q, r],
        "c1_4": c1_4(p, q, r),
        "k6_max_den": md,
        "k6_bound": b,
        "cancel_factor_exact": str(Fraction(b, md)),
        "cancel_bits_saved": b.bit_length() - md.bit_length(),
    }


def main() -> int:
    full_triples = [
        (2, 2, 6), (3, 2, 3), (3, 8, 15), (3, 14, 9), (4, 5, 12),
        (5, 8, 5), (6, 2, 2), (6, 5, 6), (7, 4, 7), (9, 14, 3),
        (10, 3, 10), (12, 5, 4), (15, 8, 3),
    ]
    controls = [(2, 3, 5), (3, 5, 7), (4, 5, 6)]

    full_results = [eval_triple(p, q, r, 6) for p, q, r in full_triples]
    ctrl_results = [eval_triple(p, q, r, 6) for p, q, r in controls]
    max_saved = max(full_results, key=lambda x: x["cancel_bits_saved"])

    # Diagonal p = r classification over p, q in 2..300
    diag_m1 = []
    diag_m2 = []
    diag_m3 = []
    for p in range(2, 301):
        for q in range(2, 301):
            val = c1_4(p, q, p)
            denom = p * p * q
            if val == denom:
                diag_m1.append([p, q])
            elif val == 2 * denom:
                diag_m2.append([p, q])
            elif val == 3 * denom:
                diag_m3.append([p, q])

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.101",
        "float_free": True,
        "rng_free": True,
        "full_cancel_triples_k6": full_results,
        "control_triples_k6": ctrl_results,
        "max_cancel_triple": max_saved,
        "diag_c1_4_eq_1_p2q": diag_m1,
        "diag_c1_4_eq_2_p2q": diag_m2,
        "diag_c1_4_eq_3_p2q": diag_m3,
        "all_ok": bool(len(diag_m1) == 1 and diag_m1[0] == [3, 2] and max_saved["cancel_bits_saved"] > 20),
    }

    out = HERE / "dtbr_wp6101_3edge_cancel_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6101_3EDGE_CANCEL: all_ok={receipt['all_ok']} sha256={digest}")
    print(f"MAX CANCEL: {max_saved}")
    print(f"diag m=1: {diag_m1}")
    print(f"diag m=2: {diag_m2}")
    print(f"diag m=3: {diag_m3}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
