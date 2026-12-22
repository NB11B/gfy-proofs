#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.132) — 4-Heuristic Ordering Comparator on Exact-Rational WMC DIMACS CNFs.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Compares 4 deterministic elimination heuristics (ties broken canonically by smallest var ID):
  1. natural (row-major)
  2. min_fill (minimum fill-in edges added)
  3. min_degree (minimum active primal degree)
  4. min_cut_width (greedy frontier-size minimization at each step!)
Across:
  - dimacs_grid_3x3 (9 vars)
  - dimacs_grid_4x4 (16 vars)
  - dimacs_ladder_16 (16 vars)
  - dimacs_ladder_32 (32 vars, 2^32 search space!)
Verifies exact WMC parity across ALL 4 heuristics on every benchmark + suffix-product divisibility!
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
            n_vars = int(line.split()[2])
            continue
        lits = [(abs(int(t)) - 1, int(t) > 0) for t in line.split() if int(t) != 0]
        if lits:
            clauses.append(tuple(lits))
    return n_vars, clauses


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
    """Greedy frontier-width ordering: pick next var minimizing active cutset size."""
    adj = build_adj(n, clauses)
    chosen: set[int] = set()
    rem = set(range(n))
    order = []
    while rem:
        best_v, best_k = None, None
        for v in sorted(rem):
            cand = chosen | {v}
            # Active frontier = chosen vars with at least one unchosen neighbor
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
    full_prod_bits = suf_prod(0).bit_length()
    N = len(memo)
    total_rat_bits = sum(max(v.numerator, 1).bit_length() + v.denominator.bit_length() for v in memo.values())
    bound = 2 * N * full_prod_bits
    return {
        "wmc": wmc,
        "retained_nodes": N,
        "total_rat_bits": total_rat_bits,
        "rat_bound": bound,
        "bits_le_bound": (total_rat_bits <= bound),
        "all_dens_dvd_suffix": dvd_ok,
    }


def make_grid_dimacs(rows: int, cols: int) -> str:
    n = rows * cols
    cls = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c + 1
            if c + 1 < cols:
                v = r * cols + (c + 1) + 1
                cls.append(f"{u} {v} 0")
                cls.append(f"-{u} -{v} 0")
            if r + 1 < rows:
                v = (r + 1) * cols + c + 1
                cls.append(f"{u} {v} 0")
    return f"c grid {rows}x{cols}\np cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def make_ladder_dimacs(rungs: int) -> str:
    n = 2 * rungs
    cls = []
    for i in range(rungs):
        a = 2 * i + 1
        b = 2 * i + 2
        cls.append(f"{a} {b} 0")
        if i + 1 < rungs:
            cls.append(f"-{a} {a+2} 0")
            cls.append(f"{b} -{b+2} 0")
    return f"c ladder 2x{rungs}\np cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def main() -> int:
    benches = [
        ("dimacs_grid_3x3", make_grid_dimacs(3, 3)),
        ("dimacs_grid_4x4", make_grid_dimacs(4, 4)),
        ("dimacs_ladder_16", make_ladder_dimacs(8)),
        ("dimacs_ladder_32", make_ladder_dimacs(16)),
    ]
    rows = []
    all_ok = True
    for name, text in benches:
        n, clauses = parse_dimacs(text)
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
        bnd = all(r["bits_le_bound"] for r in res.values())
        if not (parity and dvd and bnd):
            all_ok = False
        best_h = min(orders.keys(), key=lambda h: (res[h]["retained_nodes"], h))
        rows.append({
            "name": name,
            "n_vars": n,
            "order_parity_4way": parity,
            "all_dens_dvd_suffix": dvd,
            "all_bits_le_bound": bnd,
            "best_heuristic": best_h,
            "nodes": {h: res[h]["retained_nodes"] for h in orders},
            "rat_bits": {h: res[h]["total_rat_bits"] for h in orders},
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.132",
        "float_free": True,
        "rng_free": True,
        "heuristics": ["natural", "min_fill", "min_degree", "min_cut_width"],
        "all_order_parity_4way": all(r["order_parity_4way"] for r in rows),
        "all_dens_dvd_suffix": all(r["all_dens_dvd_suffix"] for r in rows),
        "all_bits_le_bound": all(r["all_bits_le_bound"] for r in rows),
        "rows": rows,
        "all_ok": all_ok,
    }
    out = HERE / "dtbr_wp6132_comparator_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6132_COMPARATOR: all_ok={all_ok} sha256={digest}")
    for r in rows:
        print(f"  {r['name']:18s} n={r['n_vars']:2d} nodes={r['nodes']} best={r['best_heuristic']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
