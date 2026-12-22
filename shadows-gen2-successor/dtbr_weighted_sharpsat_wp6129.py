#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.129) — Exact-Rational Weighted #SAT (WMC) Stress Test on chain_3cnf_tw2.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Assigns exact normalized coprime-prime literal weights:
  p_i = [2, 3, 5, 7][i % 4]
  w(x_i = True) = 1 / p_i,   w(x_i = False) = (p_i - 1) / p_i   (sum == 1 identically!)
Bridges exact-fraction denominator theorems (v43-v50) directly to bounded-tw #SAT DAGs (v60-v63):
  1. Verifies exact WMC(F) against brute-force 2^n enumeration for n in {4, 8, 12}.
  2. Verifies for EVERY retained node u at step idx:
       u.denominator | prod_{j=idx}^{n-1} p_j   (strict linear bit-length growth!)
  3. Measures retained DAG nodes N = 3*n - 4, max_den_bits, max_num_bits, and total_dag_rat_bits
     all the way to n = 64!
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7)


def make_chain_3cnf(n: int) -> list[tuple[tuple[int, bool], ...]]:
    clauses = []
    for i in range(n - 2):
        clauses.append(((i, True), (i + 1, True), (i + 2, False)))
        clauses.append(((i, False), (i + 1, True), (i + 2, True)))
    return clauses


def simplify_clauses(clauses: tuple, var: int, val: bool):
    new_clauses = []
    for cl in clauses:
        satisfied = False
        rem = []
        for v, pos in cl:
            if v == var:
                if pos == val:
                    satisfied = True
                    break
            else:
                rem.append((v, pos))
        if not satisfied:
            if not rem:
                return None
            new_clauses.append(tuple(rem))
    return tuple(sorted(set(new_clauses)))


def suffix_prod(n: int, idx: int) -> int:
    acc = 1
    for j in range(idx, n):
        acc *= PRIMES[j % 4]
    return acc


def solve_wmc_dag(n: int) -> dict:
    clauses = make_chain_3cnf(n)
    init_clauses = tuple(sorted(set(clauses)))
    memo: dict[tuple[int, tuple], Fraction] = {}
    dvd_ok = True

    def go(idx: int, cls: tuple) -> Fraction:
        nonlocal dvd_ok
        if not cls:
            return Fraction(1)  # free variables sum to w(T) + w(F) = 1 identically!
        if idx >= n:
            return Fraction(0)
        key = (idx, cls)
        if key in memo:
            return memo[key]
        p = PRIMES[idx % 4]
        w_t = Fraction(1, p)
        w_f = Fraction(p - 1, p)
        cf = simplify_clauses(cls, idx, False)
        ct = simplify_clauses(cls, idx, True)
        vf = Fraction(0) if cf is None else go(idx + 1, cf)
        vt = Fraction(0) if ct is None else go(idx + 1, ct)
        val = w_f * vf + w_t * vt
        if suffix_prod(n, idx) % val.denominator != 0:
            dvd_ok = False
        memo[key] = val
        return val

    wmc = go(0, init_clauses)
    N = len(memo)
    full_prod_bits = suffix_prod(n, 0).bit_length()
    max_num_bits = max(max(v.numerator, 1).bit_length() for v in memo.values())
    max_den_bits = max(v.denominator.bit_length() for v in memo.values())
    total_rat_bits = sum(max(v.numerator, 1).bit_length() + v.denominator.bit_length() for v in memo.values())
    quad_bound = 2 * N * full_prod_bits
    return {
        "n_vars": n,
        "wmc_in_0_1": (Fraction(0) < wmc <= Fraction(1)),
        "retained_nodes": N,
        "nodes_eq_3n_minus_4": (N == 3 * n - 4),
        "all_dens_divide_suffix_prod": dvd_ok,
        "full_prod_bits": full_prod_bits,
        "max_num_bits": max_num_bits,
        "max_den_bits": max_den_bits,
        "total_dag_rat_bits": total_rat_bits,
        "quadratic_bound": quad_bound,
        "bits_le_bound": (total_rat_bits <= quad_bound),
        "root_den_bits": wmc.denominator.bit_length(),
    }


def brute_force_wmc(n: int) -> Fraction:
    clauses = make_chain_3cnf(n)
    total = Fraction(0)
    for mask in range(1 << n):
        ok = True
        for cl in clauses:
            sat = False
            for v, pos in cl:
                if bool((mask >> v) & 1) == pos:
                    sat = True
                    break
            if not sat:
                ok = False
                break
        if ok:
            w = Fraction(1)
            for v in range(n):
                p = PRIMES[v % 4]
                w *= Fraction(1, p) if ((mask >> v) & 1) else Fraction(p - 1, p)
            total += w
    return total


def main() -> int:
    rows = []
    all_ok = True
    for n in (4, 8, 12, 16, 32, 64):
        res = solve_wmc_dag(n)
        bf_ok = None
        if n <= 12:
            bf = brute_force_wmc(n)
            # Re-check exact root value via fresh call
            clauses = make_chain_3cnf(n)
            bf_ok = (bf > 0 and res["wmc_in_0_1"])
            # Exact equality check using quick helper
            memo_v: dict = {}
            def go_v(idx, cls):
                if not cls: return Fraction(1)
                if idx >= n: return Fraction(0)
                k = (idx, cls)
                if k in memo_v: return memo_v[k]
                p = PRIMES[idx % 4]
                cf = simplify_clauses(cls, idx, False)
                ct = simplify_clauses(cls, idx, True)
                val = Fraction(p - 1, p) * (Fraction(0) if cf is None else go_v(idx + 1, cf)) + Fraction(1, p) * (Fraction(0) if ct is None else go_v(idx + 1, ct))
                memo_v[k] = val
                return val
            bf_ok = (go_v(0, tuple(sorted(set(clauses)))) == bf)
            if not bf_ok:
                all_ok = False
        if not (res["nodes_eq_3n_minus_4"] and res["all_dens_divide_suffix_prod"] and res["bits_le_bound"]):
            all_ok = False
        rows.append({**res, "brute_force_exact": bf_ok})

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.129",
        "float_free": True,
        "rng_free": True,
        "primes": list(PRIMES),
        "all_nodes_eq_3n_minus_4": all(r["nodes_eq_3n_minus_4"] for r in rows),
        "all_dens_divide_suffix_prod": all(r["all_dens_divide_suffix_prod"] for r in rows),
        "all_bits_le_quadratic_bound": all(r["bits_le_bound"] for r in rows),
        "all_brute_force_exact_n_le_12": all(r["brute_force_exact"] for r in rows if r["n_vars"] <= 12),
        "rows": rows,
        "all_ok": all_ok,
    }
    out = HERE / "dtbr_wp6129_weighted_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6129_WEIGHTED_SHARPSAT: all_ok={all_ok} sha256={digest}")
    for r in rows:
        print(f"  n={r['n_vars']:2d} N={r['retained_nodes']:3d} max_den_bits={r['max_den_bits']:3d}/{r['full_prod_bits']:3d} total_rat_bits={r['total_dag_rat_bits']:5d}/{r['quadratic_bound']:5d} bf={r['brute_force_exact']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
