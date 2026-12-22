#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.123) — Exact #SAT CNF Benchmark Suite on Retained Sum-Product DAGs.

Pure Python stdlib ONLY (zero floats, zero RNG, deterministic formula generation, byte-identical across PYTHONHASHSEED).
Evaluates real Boolean CNF formulas over n in {4, 8, 12, 16} variables using exact memoized
Boolean-to-arithmetic sum-product contraction DAGs (OBDD/d-DNNF-style Shannon expansion with
exact clause-state memoization):
  - Evaluates exact model count #SAT(F)
  - Cross-checks brute-force 2^n enumeration for n in {4, 8, 12}
  - Tracks retained DAG nodes N, max syntactic degree deg_max, max_node_bits, total_dag_bits
  - Verifies universal theorem: every node satisfies val(u) <= 2^deg(u) and total_bits <= N * (deg_max + 1)!
"""

from __future__ import annotations

import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent


def make_chain_3cnf(n: int) -> list[tuple[tuple[int, bool], ...]]:
    """Bounded-treewidth (tw <= 2) sliding-window 3-CNF over n variables."""
    clauses = []
    for i in range(n - 2):
        clauses.append(((i, True), (i + 1, True), (i + 2, False)))
        clauses.append(((i, False), (i + 1, True), (i + 2, True)))
    return clauses


def make_cyclic_3cnf(n: int) -> list[tuple[tuple[int, bool], ...]]:
    """Higher-coupling deterministic modular 3-CNF over n variables (zero RNG!)."""
    clauses = []
    for i in range(n):
        a = i
        b = (i + 1) % n
        c = (2 * i + 3) % n
        if len({a, b, c}) == 3:
            clauses.append(((a, i % 2 == 0), (b, True), (c, i % 3 != 0)))
    return clauses


def simplify_clauses(clauses: tuple[tuple[tuple[int, bool], ...], ...], var: int, val: bool):
    """Condition CNF formula on x_var = val; return None on conflict (unsat)."""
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


def solve_sharpsat_dag(n: int, clauses: list[tuple[tuple[int, bool], ...]]) -> dict:
    """Exact memoized Shannon-expansion #SAT compiling directly into a retained sum-product DAG."""
    # Canonical key: (var_idx, remaining_clauses_tuple)
    # Node value: (count, deg) where:
    #   leaf 0 -> (0, 0), leaf 1 -> (1, 0)
    #   sum(a, b) -> (val_a + val_b, max(deg_a, deg_b) + 1)
    #   prod(2^k, child) -> (child * 2^k, deg_child + k)  [skipped free vars]
    memo: dict[tuple[int, tuple], tuple[int, int]] = {}
    init_clauses = tuple(sorted(set(clauses)))
    val_bound_ok = True

    def go(idx: int, cls: tuple) -> tuple[int, int]:
        nonlocal val_bound_ok
        if not cls:
            rem_vars = n - idx
            res = (1 << rem_vars, rem_vars)
            assert res[0] <= (1 << res[1])
            return res
        if idx >= n:
            return (0, 0)
        key = (idx, cls)
        if key in memo:
            return memo[key]

        # Count if x_idx = False and x_idx = True
        c_false = simplify_clauses(cls, idx, False)
        c_true = simplify_clauses(cls, idx, True)
        vf, df = (0, 0) if c_false is None else go(idx + 1, c_false)
        vt, dt = (0, 0) if c_true is None else go(idx + 1, c_true)
        val = vf + vt
        deg = max(df, dt) + 1
        if val > (1 << deg):
            val_bound_ok = False
        memo[key] = (val, deg)
        return (val, deg)

    total_count, root_deg = go(0, init_clauses)
    retained_nodes = len(memo)
    max_deg = max((d for _, d in memo.values()), default=0)
    max_bits = max((max(v, 1).bit_length() for v, _ in memo.values()), default=1)
    total_bits = sum(max(v, 1).bit_length() for v, _ in memo.values())
    poly_bound = retained_nodes * (max_deg + 1)
    return {
        "model_count": total_count,
        "retained_dag_nodes": retained_nodes,
        "root_deg": root_deg,
        "max_deg": max_deg,
        "max_node_bits": max_bits,
        "total_dag_bits": total_bits,
        "poly_bound_N_times_deg1": poly_bound,
        "val_le_2_pow_deg_all_nodes": val_bound_ok,
        "total_bits_le_bound": (total_bits <= poly_bound),
        "count_le_2_pow_n": (total_count <= (1 << n)),
    }


def brute_force_sharpsat(n: int, clauses: list[tuple[tuple[int, bool], ...]]) -> int:
    total = 0
    for mask in range(1 << n):
        ok = True
        for cl in clauses:
            sat = False
            for v, pos in cl:
                bit = bool((mask >> v) & 1)
                if bit == pos:
                    sat = True
                    break
            if not sat:
                ok = False
                break
        if ok:
            total += 1
    return total


def main() -> int:
    rows = []
    all_ok = True
    for family, builder in (("chain_3cnf_tw2", make_chain_3cnf), ("cyclic_3cnf_dense", make_cyclic_3cnf)):
        for n in (4, 8, 12, 16):
            cls = builder(n)
            res = solve_sharpsat_dag(n, cls)
            bf_ok = None
            if n <= 12:
                bf = brute_force_sharpsat(n, cls)
                bf_ok = (bf == res["model_count"])
                if not bf_ok:
                    all_ok = False
            if not (res["val_le_2_pow_deg_all_nodes"] and res["total_bits_le_bound"] and res["count_le_2_pow_n"]):
                all_ok = False
            rows.append({
                "family": family,
                "n_vars": n,
                "n_clauses": len(cls),
                "brute_force_match": bf_ok,
                **res,
            })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.123",
        "float_free": True,
        "rng_free": True,
        "benchmarks_run": len(rows),
        "all_val_le_2pow_deg": all(r["val_le_2_pow_deg_all_nodes"] for r in rows),
        "all_total_bits_le_bound": all(r["total_bits_le_bound"] for r in rows),
        "all_brute_force_matched_n_le_12": all(r["brute_force_match"] for r in rows if r["n_vars"] <= 12),
        "rows": rows,
        "all_ok": all_ok,
    }

    out = HERE / "dtbr_wp6123_cnf_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6123_CNF_SUITE: all_ok={all_ok} sha256={digest}")
    for r in rows:
        print(f"  {r['family']:18s} n={r['n_vars']:2d} #SAT={r['model_count']:5d} N={r['retained_dag_nodes']:4d} deg={r['max_deg']:2d} bits={r['total_dag_bits']:5d}/{r['poly_bound_N_times_deg1']:5d} bf={r['brute_force_match']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
