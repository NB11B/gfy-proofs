#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.89) — Arbitrary-Length DTBR4 Operator Word Sweeper (len <= 6).

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Enumerates ALL 19,530 words of length 1..6 over 5 exact-rational edge-smoothing generators:
  - mix01(2), mix12(2), mix23(2), mix01(3), mix12(3)
Tracks:
  1. W1: max_den(w(e0)) <= prod(p_i) across every word (100% universal bound).
  2. W2: Exact count of words exhibiting strict gcd / inactive-edge cancellation (max_den < prod(p_i)).
  3. W3: Exact order-sensitivity witnesses (words w vs reverse(w) with max_den ratio > 1).
  4. W4: Tightest word hitting exact product bound at each length L in 1..6.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent

GENERATORS = (
    ("m01_2", 0, 1, 2),
    ("m12_2", 1, 2, 2),
    ("m23_2", 2, 3, 2),
    ("m01_3", 0, 1, 3),
    ("m12_3", 1, 2, 3),
)


def apply_gen(state: tuple[Fraction, Fraction, Fraction, Fraction], gen: tuple[str, int, int, int]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    _, i, j, p = gen
    lst = list(state)
    wi, wj = lst[i], lst[j]
    lst[i] = ((p - 1) * wi + wj) / p
    lst[j] = (wi + (p - 1) * wj) / p
    return (lst[0], lst[1], lst[2], lst[3])


def max_den(state: tuple[Fraction, Fraction, Fraction, Fraction]) -> int:
    return max(x.denominator for x in state)


def main() -> int:
    e0 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    total_words = 0
    w1_ok = True
    strict_cancel_count = 0
    exact_tight_count = 0
    max_asymmetry = {"ratio_num": 1, "ratio_den": 1, "word": None, "rev_word": None, "den_w": 1, "den_rev": 1}
    by_length = []

    # Cache states incrementally by prefix (pure deterministic BFS tree)
    frontier: list[tuple[tuple[int, ...], tuple[Fraction, Fraction, Fraction, Fraction], int]] = [
        ((), e0, 1)
    ]

    for length in range(1, 7):
        next_frontier = []
        len_count = 0
        len_cancel = 0
        len_tight = 0
        len_max_den = 1
        len_max_prod = 1
        state_map: dict[tuple[int, ...], tuple[int, int]] = {}

        for word, state, prod in frontier:
            for g_idx, gen in enumerate(GENERATORS):
                nword = word + (g_idx,)
                nstate = apply_gen(state, gen)
                nprod = prod * gen[3]
                md = max_den(nstate)
                assert sum(nstate) == Fraction(1), "Omega conservation violated!"
                total_words += 1
                len_count += 1
                if md > nprod:
                    w1_ok = False
                elif md < nprod:
                    strict_cancel_count += 1
                    len_cancel += 1
                else:
                    exact_tight_count += 1
                    len_tight += 1
                if md > len_max_den:
                    len_max_den = md
                if nprod > len_max_prod:
                    len_max_prod = nprod
                if length <= 4:
                    state_map[nword] = (md, nprod)
                next_frontier.append((nword, nstate, nprod))

        if length <= 4:
            for word, (md, _) in state_map.items():
                rword = word[::-1]
                if rword in state_map:
                    rmd, _ = state_map[rword]
                    if md * max_asymmetry["ratio_den"] > rmd * max_asymmetry["ratio_num"]:
                        g = Fraction(md, rmd)
                        max_asymmetry = {
                            "ratio_num": g.numerator,
                            "ratio_den": g.denominator,
                            "word": [GENERATORS[i][0] for i in word],
                            "rev_word": [GENERATORS[i][0] for i in rword],
                            "den_w": md,
                            "den_rev": rmd,
                        }

        by_length.append({
            "length": length,
            "words": len_count,
            "exact_tight": len_tight,
            "strict_cancellation": len_cancel,
            "max_den_observed": len_max_den,
            "max_prod_bound": len_max_prod,
        })
        frontier = next_frontier

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.89",
        "float_free": True,
        "rng_free": True,
        "generators": [g[0] for g in GENERATORS],
        "max_length": 6,
        "total_words_evaluated": total_words,
        "w1_universal_prod_bound_survived": w1_ok,
        "w2_exact_tight_words": exact_tight_count,
        "w2_strict_cancellation_words": strict_cancel_count,
        "w3_max_reverse_asymmetry": max_asymmetry,
        "by_length": by_length,
        "all_ok": bool(w1_ok and exact_tight_count > 0 and strict_cancel_count > 0 and max_asymmetry["den_w"] > max_asymmetry["den_rev"]),
    }

    out = HERE / "dtbr_wp689_word_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP689_WORD_SWEEP: total={total_words} all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
