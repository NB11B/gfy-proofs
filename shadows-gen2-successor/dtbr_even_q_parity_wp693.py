#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.93) — Complete 3-Way Parity Classification Sweeper (q in 2..10, k in 1..6).

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Verifies exact reduced denominator of w1 after m12_q^k(m01_2(e0)) and exact reverse m01_2(m12_q^k(e0)).
"""

from __future__ import annotations

import hashlib
import json
import math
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
    rows = []
    q2_ok = True
    odd_ok = True
    even_ok = True
    rev_ok = True

    for q in range(2, 11):
        for k in range(1, 7):
            # Forward: m01_2 then k times m12_q
            sf = apply_pair(e0, 0, 1, 2)
            for _ in range(k):
                sf = apply_pair(sf, 1, 2, q)
            # Reverse: k times m12_q then m01_2
            sr = e0
            for _ in range(k):
                sr = apply_pair(sr, 1, 2, q)
            sr = apply_pair(sr, 0, 1, 2)
            df = max_den(sf)
            dr = max_den(sr)
            if dr != 2:
                rev_ok = False
            if q == 2:
                cls = "COLLAPSE_Q2"
                if df != 4:
                    q2_ok = False
            elif q % 2 == 1:
                cls = "ODD_IRREDUCIBLE"
                if df != 2 * (q ** k):
                    odd_ok = False
            else:
                cls = "EVEN_2ADIC_CANCEL"
                m = q // 2
                # Reduced denominator of (m^k + (m-1)^k) / (4 * m^k)
                expected = (Fraction(m ** k + (m - 1) ** k, 4 * (m ** k))).denominator
                if df != expected:
                    even_ok = False
            if k in (1, 2, 3, 6):
                rows.append({
                    "q": q,
                    "k": k,
                    "parity_class": cls,
                    "gcd_qm2_q": math.gcd(q - 2, q),
                    "den_fwd": df,
                    "den_rev": dr,
                    "w1_diff_den": (sf[1] - sf[2]).denominator,
                })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.93",
        "float_free": True,
        "rng_free": True,
        "q_range": [2, 10],
        "k_range": [1, 6],
        "q2_collapse_at_4_ok": q2_ok,
        "odd_q_exact_2qk_ok": odd_ok,
        "even_q_2adic_formula_ok": even_ok,
        "all_reverses_pinned_at_2": rev_ok,
        "sample_rows": rows,
        "all_ok": bool(q2_ok and odd_ok and even_ok and rev_ok),
    }

    out = HERE / "dtbr_wp693_even_q_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP693_PARITY_CLASSIFICATION: all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
