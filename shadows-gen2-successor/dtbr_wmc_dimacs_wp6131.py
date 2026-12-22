#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.131) — Exact-Rational Weighted #SAT on DIMACS CNFs with Min-Fill Ordering.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Includes a real DIMACS (`p cnf <n> <m>`) parser and deterministic min-fill elimination ordering
(ties broken canonically by smallest variable index). Evaluates 4 standard DIMACS benchmarks:
  - dimacs_chain_12 (12 vars, bounded tw=2)
  - dimacs_grid_3x3 (9 vars, 3x3 lattice)
  - dimacs_php_3_2 (6 vars, UNSAT pigeonhole PHP(3,2) -> exact WMC = 0)
  - dimacs_ladder_16 (16 vars, 2x8 ladder)
Verifies:
  1. Exact WMC parity between natural order and min-fill order on all 4 DIMACS CNFs.
  2. Exact brute-force 2^n parity on n <= 12.
  3. Universal suffix-product divisibility: u.den | prod_{j>=idx} p_j on 100% of retained nodes!
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7)


def parse_dimacs(text: str) -> tuple[int, list[tuple[tuple[int, bool], ...]]]:
    n_vars = 0
    clauses = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            parts = line.split()
            assert parts[1] == "cnf"
            n_vars = int(parts[2])
            continue
        lits = []
        for tok in line.split():
            v = int(tok)
            if v == 0:
                break
            lits.append((abs(v) - 1, v > 0))
        if lits:
            clauses.append(tuple(lits))
    return n_vars, clauses


def min_fill_order(n: int, clauses: list[tuple[tuple[int, bool], ...]]) -> list[int]:
    """Deterministic min-fill variable elimination ordering (tie-break by smallest variable ID)."""
    adj: list[set[int]] = [set() for _ in range(n)]
    for cl in clauses:
        vs = [v for v, _ in cl]
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                adj[vs[i]].add(vs[j])
                adj[vs[j]].add(vs[i])
    remaining = set(range(n))
    order = []
    while remaining:
        best_v = None
        best_key = None
        for v in sorted(remaining):
            nbrs = sorted(adj[v] & remaining)
            fill = 0
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    if nbrs[j] not in adj[nbrs[i]]:
                        fill += 1
            key = (fill, len(nbrs), v)
            if best_key is None or key < best_key:
                best_key = key
                best_v = v
        assert best_v is not None
        nbrs = sorted(adj[best_v] & remaining)
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                adj[nbrs[i]].add(nbrs[j])
                adj[nbrs[j]].add(nbrs[i])
        remaining.remove(best_v)
        order.append(best_v)
    return order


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


def solve_wmc_ordered(n: int, clauses: list, order: list[int]) -> dict:
    init_cls = tuple(sorted(set(clauses)))
    memo: dict[tuple[int, tuple], Fraction] = {}
    dvd_ok = True

    def suf_prod(step: int) -> int:
        acc = 1
        for j in range(step, n):
            acc *= PRIMES[order[j] % 4]
        return acc

    def go(step: int, cls: tuple) -> Fraction:
        nonlocal dvd_ok
        if not cls:
            return Fraction(1)
        if step >= n:
            return Fraction(0)
        key = (step, cls)
        if key in memo:
            return memo[key]
        var = order[step]
        p = PRIMES[var % 4]
        cf = simplify_clauses(cls, var, False)
        ct = simplify_clauses(cls, var, True)
        vf = Fraction(0) if cf is None else go(step + 1, cf)
        vt = Fraction(0) if ct is None else go(step + 1, ct)
        val = Fraction(p - 1, p) * vf + Fraction(1, p) * vt
        if suf_prod(step) % val.denominator != 0:
            dvd_ok = False
        memo[key] = val
        return val

    wmc = go(0, init_cls)
    return {
        "wmc": wmc,
        "wmc_str": str(wmc),
        "retained_nodes": len(memo),
        "all_dens_divide_suffix_prod": dvd_ok,
        "total_rat_bits": sum(max(v.numerator, 1).bit_length() + v.denominator.bit_length() for v in memo.values()),
    }


def brute_force_wmc(n: int, clauses: list) -> Fraction:
    total = Fraction(0)
    for mask in range(1 << n):
        ok = True
        for cl in clauses:
            if not any(bool((mask >> v) & 1) == pos for v, pos in cl):
                ok = False
                break
        if ok:
            w = Fraction(1)
            for v in range(n):
                p = PRIMES[v % 4]
                w *= Fraction(1, p) if ((mask >> v) & 1) else Fraction(p - 1, p)
            total += w
    return total


def build_dimacs_benchmarks() -> list[tuple[str, str]]:
    # 1. Chain 12
    c12 = []
    for i in range(1, 11):
        c12.append(f"{i} {i+1} -{i+2} 0")
        c12.append(f"-{i} {i+1} {i+2} 0")
    d_chain = f"c chain 12\np cnf 12 {len(c12)}\n" + "\n".join(c12) + "\n"

    # 2. Grid 3x3 (9 vars)
    g9 = []
    for r in range(3):
        for c in range(3):
            u = r * 3 + c + 1
            if c + 1 < 3:
                v = r * 3 + (c + 1) + 1
                g9.append(f"{u} {v} 0")
                g9.append(f"-{u} -{v} 0")
            if r + 1 < 3:
                v = (r + 1) * 3 + c + 1
                g9.append(f"{u} {v} 0")
    d_grid = f"c grid 3x3\np cnf 9 {len(g9)}\n" + "\n".join(g9) + "\n"

    # 3. Pigeonhole PHP(3, 2) (6 vars, UNSAT -> WMC = 0)
    php = [
        "1 2 0", "3 4 0", "5 6 0",
        "-1 -3 0", "-1 -5 0", "-3 -5 0",
        "-2 -4 0", "-2 -6 0", "-4 -6 0",
    ]
    d_php = f"c PHP(3,2) UNSAT\np cnf 6 {len(php)}\n" + "\n".join(php) + "\n"

    # 4. Ladder 2x8 (16 vars)
    lad = []
    for i in range(8):
        a = 2 * i + 1
        b = 2 * i + 2
        lad.append(f"{a} {b} 0")
        if i + 1 < 8:
            lad.append(f"-{a} {a+2} 0")
            lad.append(f"{b} -{b+2} 0")
    d_lad = f"c ladder 2x8\np cnf 16 {len(lad)}\n" + "\n".join(lad) + "\n"

    return [
        ("dimacs_chain_12", d_chain),
        ("dimacs_grid_3x3", d_grid),
        ("dimacs_php_3_2_unsat", d_php),
        ("dimacs_ladder_16", d_lad),
    ]


def main() -> int:
    rows = []
    all_ok = True
    for name, text in build_dimacs_benchmarks():
        n, clauses = parse_dimacs(text)
        nat_order = list(range(n))
        mf_order = min_fill_order(n, clauses)
        res_nat = solve_wmc_ordered(n, clauses, nat_order)
        res_mf = solve_wmc_ordered(n, clauses, mf_order)
        order_parity = (res_nat["wmc"] == res_mf["wmc"])
        bf_ok = None
        if n <= 12:
            bf = brute_force_wmc(n, clauses)
            bf_ok = (bf == res_mf["wmc"])
            if not bf_ok:
                all_ok = False
        if not (order_parity and res_nat["all_dens_divide_suffix_prod"] and res_mf["all_dens_divide_suffix_prod"]):
            all_ok = False
        rows.append({
            "name": name,
            "n_vars": n,
            "n_clauses": len(clauses),
            "order_parity_ok": order_parity,
            "brute_force_exact": bf_ok,
            "nat_nodes": res_nat["retained_nodes"],
            "min_fill_nodes": res_mf["retained_nodes"],
            "nat_rat_bits": res_nat["total_rat_bits"],
            "min_fill_rat_bits": res_mf["total_rat_bits"],
            "all_dens_dvd_suffix": (res_nat["all_dens_divide_suffix_prod"] and res_mf["all_dens_divide_suffix_prod"]),
            "wmc_is_zero": (res_mf["wmc"] == Fraction(0)),
            "min_fill_order": mf_order,
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.131",
        "float_free": True,
        "rng_free": True,
        "benchmarks": len(rows),
        "all_order_parity_ok": all(r["order_parity_ok"] for r in rows),
        "all_dens_dvd_suffix": all(r["all_dens_dvd_suffix"] for r in rows),
        "all_bf_exact_n_le_12": all(r["brute_force_exact"] for r in rows if r["n_vars"] <= 12),
        "php_3_2_unsat_zero": any(r["name"] == "dimacs_php_3_2_unsat" and r["wmc_is_zero"] for r in rows),
        "rows": rows,
        "all_ok": all_ok,
    }
    out = HERE / "dtbr_wp6131_dimacs_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6131_DIMACS: all_ok={all_ok} sha256={digest}")
    for r in rows:
        print(f"  {r['name']:22s} n={r['n_vars']:2d} nat_N={r['nat_nodes']:3d} mf_N={r['min_fill_nodes']:3d} dvd={r['all_dens_dvd_suffix']} bf={r['brute_force_exact']} zero={r['wmc_is_zero']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
