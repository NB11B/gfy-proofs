#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.136) — Shuffled-Label & Irregular 3-CNF Ordering Falsification.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Tests all 4 deterministic heuristics (natural, min_fill, min_degree, min_cut_width) on:
  1. Shuffled grid_4x4 (n=16, pi(v) = (7v+3) % 16) — destroys row-major numbering!
  2. Shuffled grid_5x5 (n=25, pi(v) = (7v+3) % 25) — destroys row-major numbering!
  3. Irregular sparse modular 3-CNF (n=16, 20) — zero built-in grid structure!
Verifies exact 4-way WMC parity and suffix-product divisibility on 100% of retained nodes.
"""

from __future__ import annotations

import hashlib
import json
import math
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
            n_vars = int(line.split()[2])
            continue
        lits = [(abs(int(t)) - 1, int(t) > 0) for t in line.split() if int(t) != 0]
        if lits:
            clauses.append(tuple(lits))
    return n_vars, clauses


def relabel_clauses(n: int, clauses: list, a: int, b: int) -> list:
    assert math.gcd(a, n) == 1
    perm = {v: (a * v + b) % n for v in range(n)}
    return [tuple((perm[v], pos) for v, pos in cl) for cl in clauses]


def build_adj(n: int, clauses: list) -> list[set[int]]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for cl in clauses:
        vs = [v for v, _ in cl]
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                adj[vs[i]].add(vs[j])
                adj[vs[j]].add(vs[i])
    return adj


def min_fill_order(n: int, clauses: list) -> list[int]:
    adj = build_adj(n, clauses)
    rem = set(range(n))
    order = []
    while rem:
        best_v, best_k = None, None
        for v in sorted(rem):
            nbrs = sorted(adj[v] & rem)
            fill = sum(1 for i in range(len(nbrs)) for j in range(i + 1, len(nbrs)) if nbrs[j] not in adj[nbrs[i]])
            k = (fill, len(nbrs), v)
            if best_k is None or k < best_k:
                best_k, best_v = k, v
        assert best_v is not None
        nbrs = sorted(adj[best_v] & rem)
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                adj[nbrs[i]].add(nbrs[j])
                adj[nbrs[j]].add(nbrs[i])
        rem.remove(best_v)
        order.append(best_v)
    return order


def min_degree_order(n: int, clauses: list) -> list[int]:
    adj = build_adj(n, clauses)
    rem = set(range(n))
    order = []
    while rem:
        best_v = min(sorted(rem), key=lambda v: (len(adj[v] & rem), v))
        nbrs = sorted(adj[best_v] & rem)
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                adj[nbrs[i]].add(nbrs[j])
                adj[nbrs[j]].add(nbrs[i])
        rem.remove(best_v)
        order.append(best_v)
    return order


def min_cut_width_order(n: int, clauses: list) -> list[int]:
    adj = build_adj(n, clauses)
    chosen: set[int] = set()
    rem = set(range(n))
    order = []
    while rem:
        best_v, best_k = None, None
        for v in sorted(rem):
            cand = chosen | {v}
            frontier = sum(1 for u in cand if any(w not in cand for w in adj[u]))
            unseen_nbrs = len(adj[v] & rem)
            k = (frontier, unseen_nbrs, v)
            if best_k is None or k < best_k:
                best_k, best_v = k, v
        assert best_v is not None
        chosen.add(best_v)
        rem.remove(best_v)
        order.append(best_v)
    return order


def simplify_clauses(clauses: tuple, var: int, val: bool):
    new_clauses = []
    for cl in clauses:
        sat = False
        rem = []
        for v, pos in cl:
            if v == var:
                if pos == val:
                    sat = True
                    break
            else:
                rem.append((v, pos))
        if not sat:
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
        "retained_nodes": len(memo),
        "all_dens_dvd_suffix": dvd_ok,
    }


def make_grid_clauses(rows: int, cols: int) -> tuple[int, list]:
    n = rows * cols
    cls = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if c + 1 < cols:
                v = r * cols + (c + 1)
                cls.append(((u, True), (v, True)))
                cls.append(((u, False), (v, False)))
            if r + 1 < rows:
                v = (r + 1) * cols + c
                cls.append(((u, True), (v, True)))
    return n, cls


def make_irregular_3cnf(n: int) -> tuple[int, list]:
    cls = []
    for i in range(n):
        a = i
        b = (i + 1) % n
        c = (3 * i + 2) % n
        if len({a, b, c}) == 3:
            cls.append(((a, i % 2 == 0), (b, True), (c, i % 3 != 0)))
    return n, cls


def main() -> int:
    benches = [
        ("shuffled_grid_4x4", *relabel_pair(*make_grid_clauses(4, 4), 7, 3)),
        ("shuffled_grid_5x5", *relabel_pair(*make_grid_clauses(5, 5), 7, 3)),
        ("irregular_3cnf_16", *make_irregular_3cnf(16)),
        ("irregular_3cnf_20", *make_irregular_3cnf(20)),
    ]
    rows = []
    all_ok = True
    for name, n, clauses in benches:
        orders = {
            "natural": list(range(n)),
            "min_fill": min_fill_order(n, clauses),
            "min_degree": min_degree_order(n, clauses),
            "min_cut_width": min_cut_width_order(n, clauses),
        }
        res = {h: solve_wmc_ordered(n, clauses, o) for h, o in orders.items()}
        ref = res["natural"]["wmc"]
        parity = all(r["wmc"] == ref for r in res.values())
        dvd = all(r["all_dens_dvd_suffix"] for r in res.values())
        if not (parity and dvd):
            all_ok = False
        best_h = min(orders.keys(), key=lambda h: (res[h]["retained_nodes"], h))
        rows.append({
            "name": name,
            "n_vars": n,
            "order_parity_4way": parity,
            "all_dens_dvd_suffix": dvd,
            "best_heuristic": best_h,
            "nodes": {h: res[h]["retained_nodes"] for h in orders},
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.136",
        "float_free": True,
        "rng_free": True,
        "all_order_parity_4way": all(r["order_parity_4way"] for r in rows),
        "all_dens_dvd_suffix": all(r["all_dens_dvd_suffix"] for r in rows),
        "min_cut_width_beats_all_on_shuffled_grids": (
            rows[0]["best_heuristic"] == "min_cut_width" and
            rows[1]["best_heuristic"] == "min_cut_width"
        ),
        "rows": rows,
        "all_ok": all_ok,
    }
    out = HERE / "dtbr_wp6136_shuffled_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6136_SHUFFLED: all_ok={all_ok} sha256={digest}")
    for r in rows:
        print(f"  {r['name']:20s} n={r['n_vars']:2d} nodes={r['nodes']} best={r['best_heuristic']}")
    return 0 if all_ok else 1


def relabel_pair(n: int, clauses: list, a: int, b: int) -> tuple[int, list]:
    return n, relabel_clauses(n, clauses, a, b)


if __name__ == "__main__":
    raise SystemExit(main())
