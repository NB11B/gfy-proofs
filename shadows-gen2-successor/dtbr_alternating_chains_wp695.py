#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.95) — Two-Edge Alternating Chains (m12_q ∘ m01_p)^k Sweeper.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Sweeps (p, q) in {(2,2), (2,3), (3,2), (3,3), (2,5), (3,5)} and k in 1..6 starting from e0 = (1,0,0,0).
Measures exact reduced denominator, naive (p*q)^k product bound, bit-length growth delta, and whether
alternating primes couple multiplicatively (ratio = 1) or collapse/cancel strictly (ratio < 1).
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


def main() -> int:
    e0 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    pairs = [(2, 2), (2, 3), (3, 2), (3, 3), (2, 5), (3, 5)]
    universal_bound_ok = True
    results = []

    for p, q in pairs:
        s = e0
        prev_bits = 1
        rows = []
        for k in range(1, 7):
            s = apply_pair(s, 0, 1, p)
            s = apply_pair(s, 1, 2, q)
            assert sum(s) == Fraction(1), "Omega conservation violated!"
            md = max_den(s)
            bound = (p * q) ** k
            if md > bound:
                universal_bound_ok = False
            bits = md.bit_length()
            delta_bits = bits - prev_bits
            prev_bits = bits
            rows.append({
                "k": k,
                "max_den": md,
                "pq_pow_k": bound,
                "exact_tight": (md == bound),
                "bit_len": bits,
                "delta_bits": delta_bits,
            })
        results.append({
            "p": p,
            "q": q,
            "regime": "COLLAPSE_22" if (p, q) == (2, 2) else ("EXACT_MULT" if all(r["exact_tight"] for r in rows) else "STRICT_CANCEL_OR_MIXED"),
            "k1_to_k6": rows,
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.95",
        "float_free": True,
        "rng_free": True,
        "pairs_tested": [[p, q] for p, q in pairs],
        "universal_pq_pow_k_bound_ok": universal_bound_ok,
        "results": results,
        "all_ok": bool(universal_bound_ok),
    }

    out = HERE / "dtbr_wp695_alternating_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP695_ALTERNATING_SWEEP: all_ok={receipt['all_ok']} sha256={digest}")
    for entry in results:
        last = entry["k1_to_k6"][-1]
        print(f"  (p={entry['p']}, q={entry['q']}) {entry['regime']}: k=6 max_den={last['max_den']} vs bound={last['pq_pow_k']} (bits={last['bit_len']}, last_delta={last['delta_bits']})")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
