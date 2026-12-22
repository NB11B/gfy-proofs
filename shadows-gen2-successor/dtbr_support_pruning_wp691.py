#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.91) — Support-Active Pruning & Unbounded q^k:1 Asymmetry Sweeper.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Tests:
  1. Support-activity predicate: support_active(g, s) <=> (s[i] != s[j]).
  2. S1: Whenever support_active(g, s) == False, apply(g, s) == s (zero denominator growth).
  3. S2: Active-product bound max_den(w(s0)) <= (prod_{active} p_g) * max_den(s0) across
         5 diverse rational start states and all words of length 1..4 (3,900 trajectories).
  4. S3: Unbounded q^k : 1 reverse-word asymmetry:
         - For odd q in {3, 5, 7} and k in 1..6: max_den(m12_q^k(m01_2(e0))) == 2 * q^k,
           while max_den(m01_2(m12_q^k(e0))) == 2 (exact ratio q^k : 1!).
         - At q == 2: exact collapse caught! max_den stays pinned at 4 for all k in 1..6.
"""

from __future__ import annotations

import hashlib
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

START_STATES = [
    ("e0", (Fraction(1), Fraction(0), Fraction(0), Fraction(0))),
    ("e3", (Fraction(0), Fraction(0), Fraction(0), Fraction(1))),
    ("half_02", (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0))),
    ("third_01", (Fraction(1, 3), Fraction(2, 3), Fraction(0), Fraction(0))),
    ("fifth_full", (Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5))),
]


def support_active(state: tuple[Fraction, Fraction, Fraction, Fraction], gen: tuple[str, int, int, int]) -> bool:
    _, i, j, _ = gen
    return state[i] != state[j]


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
    # S1 & S2: Multi-start-state support pruning across all words of len 1..4
    total_trajectories = 0
    inactive_steps = 0
    inactive_noop_ok = True
    active_bound_ok = True
    strict_tightening_count = 0

    for _, s0 in START_STATES:
        d0 = max_den(s0)
        frontier = [(s0, 1, 1)]  # (state, active_prod, blind_prod)
        for _ in range(4):
            next_frontier = []
            for state, aprod, bprod in frontier:
                for gen in GENERATORS:
                    active = support_active(state, gen)
                    nstate = apply_gen(state, gen)
                    naprod = aprod * gen[3] if active else aprod
                    nbprod = bprod * gen[3]
                    if not active:
                        inactive_steps += 1
                        if nstate != state:
                            inactive_noop_ok = False
                    if max_den(nstate) > naprod * d0:
                        active_bound_ok = False
                    if naprod < nbprod:
                        strict_tightening_count += 1
                    total_trajectories += 1
                    next_frontier.append((nstate, naprod, nbprod))
            frontier = next_frontier

    # S3: Generalized q^k : 1 reverse-word asymmetry (and q=2 midpoint collapse!)
    e0 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    m01_2 = ("m01_2", 0, 1, 2)
    odd_q_rows = []
    odd_q_ok = True
    for q in (3, 5, 7):
        m12_q = (f"m12_{q}", 1, 2, q)
        for k in range(1, 7):
            # Forward: m01_2 then k times m12_q
            sf = apply_gen(e0, m01_2)
            for _ in range(k):
                sf = apply_gen(sf, m12_q)
            # Reverse: k times m12_q then m01_2
            sr = e0
            for _ in range(k):
                sr = apply_gen(sr, m12_q)
            sr = apply_gen(sr, m01_2)
            expected_fwd = 2 * (q ** k)
            df = max_den(sf)
            dr = max_den(sr)
            if df != expected_fwd or dr != 2:
                odd_q_ok = False
            if k in (1, 3, 6):
                odd_q_rows.append({"q": q, "k": k, "den_fwd": df, "expected_fwd": expected_fwd, "den_rev": dr, "ratio": f"{df // dr}:1"})

    q2_collapse = []
    q2_ok = True
    m12_2 = ("m12_2", 1, 2, 2)
    for k in range(1, 7):
        sf = apply_gen(e0, m01_2)
        for _ in range(k):
            sf = apply_gen(sf, m12_2)
        df = max_den(sf)
        if df != 4:
            q2_ok = False
        q2_collapse.append({"k": k, "den_fwd": df})

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.91",
        "float_free": True,
        "rng_free": True,
        "start_states": [name for name, _ in START_STATES],
        "total_trajectories": total_trajectories,
        "inactive_steps": inactive_steps,
        "s1_inactive_is_exact_noop": inactive_noop_ok,
        "s2_active_prod_bound_survived": active_bound_ok,
        "s2_strictly_tightened_trajectories": strict_tightening_count,
        "s3_odd_q_exact_2qk_survived": odd_q_ok,
        "s3_odd_q_samples": odd_q_rows,
        "s3_q2_collapses_at_4": q2_ok,
        "s3_q2_rows": q2_collapse,
        "all_ok": bool(inactive_noop_ok and active_bound_ok and strict_tightening_count > 0 and odd_q_ok and q2_ok),
    }

    out = HERE / "dtbr_wp691_support_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP691_SUPPORT_SWEEP: total={total_trajectories} all_ok={receipt['all_ok']} sha256={digest}")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
