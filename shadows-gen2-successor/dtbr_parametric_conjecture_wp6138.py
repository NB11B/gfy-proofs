#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.138) — Parametric Frontier-Width & Automated Conjecture Synthesizer.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Sweeps whole parameterized CNF families rather than single instances:
  1. Ladder/strip family strip(r, c) for r in {1, 2}, c in {3, 4, 5, 6, 7, 8}
  2. Grid family grid(r, c) for (r, c) in {(2,3), (2,4), (3,3), (3,4), (4,4), (4,5), (5,5)}
  3. Torus family torus(r, c) for (r, c) in {(3,3), (3,4), (4,4)}
  4. Multi-permutation shuffled grids: grid(4,4) and grid(5,5) across 6 coprime affine maps
     pi_a(v) = (a*v + 3) % n, a in {3, 7, 11, 13, 17, 19} (12 shuffled instances!)

Automatically evaluates candidate universal conjectures over ALL (instance x heuristic) runs,
separating SURVIVING universal laws from REFUTED conjectures with exact counterexamples.
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7)


def make_grid_clauses(rows: int, cols: int, torus: bool = False) -> tuple[int, list]:
    """Deterministic 2-CNF/3-CNF interaction graph on an r x c grid (or torus)."""
    n = rows * cols
    clauses = []
    def vid(r: int, c: int) -> int:
        return r * cols + c
    for r in range(rows):
        for c in range(cols):
            u = vid(r, c)
            if c + 1 < cols:
                v = vid(r, c + 1)
                clauses.append(((u, True), (v, True)))
                clauses.append(((u, False), (v, False)))
            elif torus and cols >= 3:
                v = vid(r, 0)
                clauses.append(((u, True), (v, True)))
                clauses.append(((u, False), (v, False)))
            if r + 1 < rows:
                v = vid(r + 1, c)
                clauses.append(((u, True), (v, False)))
            elif torus and rows >= 3:
                v = vid(0, c)
                clauses.append(((u, True), (v, False)))
    return n, clauses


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


def max_vertex_frontier(n: int, clauses: list, order: list[int]) -> int:
    adj = build_adj(n, clauses)
    chosen: set[int] = set()
    mx = 0
    for v in order:
        chosen.add(v)
        f = sum(1 for u in chosen if any(w not in chosen for w in adj[u]))
        if f > mx:
            mx = f
    return mx


def simplify_clauses(clauses: tuple, var: int, val: bool):
    new_clauses = []
    for cl in clauses:
        sat = False
        new_cl = []
        for v, pos in cl:
            if v == var:
                if pos == val:
                    sat = True
                    break
            else:
                new_cl.append((v, pos))
        if not sat:
            if not new_cl:
                return None
            new_clauses.append(tuple(sorted(new_cl)))
    return tuple(sorted(set(new_clauses)))


def exact_wmc_dag(n: int, clauses: list, order: list[int]) -> dict:
    primes = [PRIMES[i % len(PRIMES)] for i in range(n)]
    pos_w = [Fraction(1, primes[i]) for i in range(n)]
    neg_w = [Fraction(primes[i] - 1, primes[i]) for i in range(n)]
    suffix_prod = [1] * (n + 1)
    for idx in range(n - 1, -1, -1):
        suffix_prod[idx] = primes[order[idx]] * suffix_prod[idx + 1]

    memo: dict[tuple[int, tuple], Fraction] = {}
    dens_ok = True

    def solve(idx: int, cls: tuple | None) -> Fraction:
        nonlocal dens_ok
        if cls is None:
            return Fraction(0)
        if not cls:
            return Fraction(1)
        if idx >= n:
            return Fraction(1)
        key = (idx, cls)
        if key in memo:
            return memo[key]
        v = order[idx]
        present = any(lv == v for cl in cls for lv, _ in cl)
        if not present:
            ans = solve(idx + 1, cls)
        else:
            hi = solve(idx + 1, simplify_clauses(cls, v, True))
            lo = solve(idx + 1, simplify_clauses(cls, v, False))
            ans = pos_w[v] * hi + neg_w[v] * lo
        if suffix_prod[idx] % ans.denominator != 0:
            dens_ok = False
        memo[key] = ans
        return ans

    root_cls = tuple(sorted(set(tuple(sorted(cl)) for cl in clauses)))
    val = solve(0, root_cls)
    return {
        "value": f"{val.numerator}/{val.denominator}",
        "nodes": len(memo) + 1,
        "max_frontier": max_vertex_frontier(n, clauses, order),
        "dens_dvd_suffix": dens_ok,
    }


def main() -> int:
    instances = []
    # 1. Strip / ladder family
    for r in (1, 2):
        for c in (3, 4, 5, 6, 7, 8):
            n, cls = make_grid_clauses(r, c, torus=False)
            instances.append((f"strip_{r}x{c}", "strip", (r, c), n, cls))
    # 2. Grid family
    for r, c in ((2, 3), (2, 4), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5)):
        n, cls = make_grid_clauses(r, c, torus=False)
        instances.append((f"grid_{r}x{c}", "grid", (r, c), n, cls))
    # 3. Torus family
    for r, c in ((3, 3), (3, 4), (4, 4)):
        n, cls = make_grid_clauses(r, c, torus=True)
        instances.append((f"torus_{r}x{c}", "torus", (r, c), n, cls))
    # 4. Multi-permutation shuffled grids (6 coprime affine maps each)
    coprime_as = (3, 7, 11, 13, 17, 19)
    for r, c in ((4, 4), (5, 5)):
        n, base_cls = make_grid_clauses(r, c, torus=False)
        for a in coprime_as:
            cls = relabel_clauses(n, base_cls, a, 3)
            instances.append((f"shuf_grid_{r}x{c}_a{a}", "shuffled_grid", (r, c), n, cls))

    heuristics = ("natural", "min_fill", "min_degree", "min_cut_width")
    rows = []
    c1_dag_bound_ok = True
    c1_max_ratio_num = 0
    c1_max_ratio_den = 1
    c2_linear_refuted = None
    c3_suffix_ok = True
    c4_parity_ok = True
    shuf_wins = 0
    shuf_total = 0
    torus_ge_grid_ok = True
    grid_frontiers: dict[tuple[int, int], int] = {}
    torus_frontiers: dict[tuple[int, int], int] = {}

    for name, family, dims, n, cls in instances:
        orders = {
            "natural": list(range(n)),
            "min_fill": min_fill_order(n, cls),
            "min_degree": min_degree_order(n, cls),
            "min_cut_width": min_cut_width_order(n, cls),
        }
        res = {h: exact_wmc_dag(n, cls, orders[h]) for h in heuristics}
        vals = {res[h]["value"] for h in heuristics}
        if len(vals) != 1:
            c4_parity_ok = False
        for h in heuristics:
            nd = res[h]["nodes"]
            fw = res[h]["max_frontier"]
            if not res[h]["dens_dvd_suffix"]:
                c3_suffix_ok = False
            bound = n * (1 << fw) + 1
            if nd > bound:
                c1_dag_bound_ok = False
            if nd * c1_max_ratio_den > c1_max_ratio_num * bound:
                c1_max_ratio_num, c1_max_ratio_den = nd, bound
            if c2_linear_refuted is None and nd > n * (fw + 1):
                c2_linear_refuted = {
                    "instance": name,
                    "heuristic": h,
                    "n": n,
                    "max_frontier": fw,
                    "nodes": nd,
                    "linear_bound": n * (fw + 1),
                }
        if family == "shuffled_grid":
            shuf_total += 1
            mcw = res["min_cut_width"]["nodes"]
            if all(mcw < res[h]["nodes"] for h in ("natural", "min_fill", "min_degree")):
                shuf_wins += 1
        if family == "grid":
            grid_frontiers[dims] = res["min_cut_width"]["max_frontier"]
        if family == "torus":
            torus_frontiers[dims] = res["min_cut_width"]["max_frontier"]

        rows.append({
            "name": name,
            "family": family,
            "n_vars": n,
            "nodes": {h: res[h]["nodes"] for h in heuristics},
            "max_frontier": {h: res[h]["max_frontier"] for h in heuristics},
        })

    for dims, tfw in sorted(torus_frontiers.items()):
        if dims in grid_frontiers and tfw < grid_frontiers[dims]:
            torus_ge_grid_ok = False

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.138",
        "float_free": True,
        "rng_free": True,
        "total_instances": len(instances),
        "total_runs": len(instances) * len(heuristics),
        "conjectures": {
            "C1_exact_shannon_dag_width_bound": {
                "formula": "nodes <= n * 2^max_frontier + 1",
                "status": "SURVIVED" if c1_dag_bound_ok else "REFUTED",
                "max_ratio": f"{c1_max_ratio_num}/{c1_max_ratio_den}",
            },
            "C2_naive_linear_frontier_bound": {
                "formula": "nodes <= n * (max_frontier + 1)",
                "status": "REFUTED" if c2_linear_refuted is not None else "SURVIVED",
                "counterexample": c2_linear_refuted,
            },
            "C3_wmc_suffix_product_divisibility": {
                "formula": "forall u, u.den | prod_{j>=idx(u)} p_j",
                "status": "SURVIVED" if c3_suffix_ok else "REFUTED",
            },
            "C4_four_way_exact_wmc_parity": {
                "formula": "WMC(natural) == WMC(min_fill) == WMC(min_degree) == WMC(min_cut_width)",
                "status": "SURVIVED" if c4_parity_ok else "REFUTED",
            },
            "C5_min_cut_width_strictly_beats_all_on_shuffled_grids": {
                "wins": shuf_wins,
                "total": shuf_total,
                "status": "SURVIVED" if shuf_wins == shuf_total else "PARTIAL",
            },
            "C6_torus_cutwidth_ge_grid_cutwidth": {
                "status": "SURVIVED" if torus_ge_grid_ok else "REFUTED",
                "grid_frontiers": {f"{r}x{c}": v for (r, c), v in sorted(grid_frontiers.items())},
                "torus_frontiers": {f"{r}x{c}": v for (r, c), v in sorted(torus_frontiers.items())},
            },
        },
        "all_ok": bool(c1_dag_bound_ok and (c2_linear_refuted is not None) and c3_suffix_ok and c4_parity_ok and torus_ge_grid_ok),
        "rows": rows,
    }
    out = HERE / "dtbr_wp6138_parametric_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6138_PARAMETRIC: all_ok={receipt['all_ok']} instances={len(instances)} runs={len(instances)*4} sha256={digest}")
    print(f"  C1={receipt['conjectures']['C1_exact_shannon_dag_width_bound']['status']} max_ratio={receipt['conjectures']['C1_exact_shannon_dag_width_bound']['max_ratio']}")
    print(f"  C2={receipt['conjectures']['C2_naive_linear_frontier_bound']['status']} ce={c2_linear_refuted}")
    print(f"  C3={receipt['conjectures']['C3_wmc_suffix_product_divisibility']['status']} C4={receipt['conjectures']['C4_four_way_exact_wmc_parity']['status']}")
    print(f"  C5={receipt['conjectures']['C5_min_cut_width_strictly_beats_all_on_shuffled_grids']['status']} ({shuf_wins}/{shuf_total})")
    print(f"  C6={receipt['conjectures']['C6_torus_cutwidth_ge_grid_cutwidth']['status']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
