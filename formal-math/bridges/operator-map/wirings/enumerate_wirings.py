#!/usr/bin/env python3
"""
Exhaustive, deterministic enumeration of small operator wirings over the
9 purely rational catalog operators (4 unary, 5 binary).

Pre-declared choices (Grok Bot):
- Grammar: expression trees with input leaves (x for unary-output; x, y for
  binary-output, requiring both x and y syntactically) and typed operator holes
  u1, u2, ... (filled from U = {inv, half, minus, sqr}) and b1, b2, ...
  (filled from B = {add, sub, mul, div, avg}).
- Size = number of operator-application nodes.
- Bounds:
  * Bound A: ALL wirings of size 1, 2, 3 (no hole-count cap).
  * Bound B: ALL wirings of size 4 with at most 2 distinct operator holes.
- Exact rational evaluation on fixed grids with explicit None for division-by-0 refusal:
  * G1 = (-3, -2, -1, -1/2, 0, 1/2, 1, 2, 3)  [9 points]
  * G2 = (-2, -1, 0, 1/2, 2)^2                [25 pairs]
- Deduplication: two wirings with the same output arity and hole-type counts
  (nu, nb) are behaviorally equivalent (on the grid) if their exact result
  tables match across all fillings, up to permutation of same-kind holes.
  Keep the smallest (fewest nodes, then lexicographically first) representative.
- Triviality filter: drop wirings that equal a single hole (u1(x) or b1(x,y)),
  or that ignore any declared operator hole (output table invariant when varying
  that hole).
- Scoring (pre-declared):
  * distinct_catalog_targets: number of distinct Level-1 catalog ops (+ id for unary)
    reproduced exactly on the grid (including refusal positions) by at least one filling.
  * catalog_hits: total number of fillings reproducing a Level-1 catalog op (+ id for unary).
  * recurrence_score = 10 * distinct_catalog_targets + catalog_hits
  * distinct_new_behaviors: number of distinct non-refused, non-constant, non-catalog
    behaviors produced across all fillings.
"""
from __future__ import annotations
import csv
import itertools
import json
import time
from fractions import Fraction
from pathlib import Path
from typing import Optional

OUT_DIR = Path(__file__).resolve().parent

# =============================================================================
# 1. Exact Level-1 Rational Catalog Operators
# =============================================================================

Val = Optional[Fraction]

def op_inv(x: Val) -> Val:
    if x is None or x == 0:
        return None
    return Fraction(1, 1) / x

def op_half(x: Val) -> Val:
    return None if x is None else x / 2

def op_minus(x: Val) -> Val:
    return None if x is None else -x

def op_sqr(x: Val) -> Val:
    return None if x is None else x * x

def op_add(x: Val, y: Val) -> Val:
    return None if (x is None or y is None) else x + y

def op_sub(x: Val, y: Val) -> Val:
    return None if (x is None or y is None) else x - y

def op_mul(x: Val, y: Val) -> Val:
    return None if (x is None or y is None) else x * y

def op_div(x: Val, y: Val) -> Val:
    if x is None or y is None or y == 0:
        return None
    return x / y

def op_avg(x: Val, y: Val) -> Val:
    return None if (x is None or y is None) else (x + y) / 2

UNARY_NAMES = ("inv", "half", "minus", "sqr")
UNARY_FNS = (op_inv, op_half, op_minus, op_sqr)

BINARY_NAMES = ("add", "sub", "mul", "div", "avg")
BINARY_FNS = (op_add, op_sub, op_mul, op_div, op_avg)

G1: tuple[Fraction, ...] = (
    Fraction(-3), Fraction(-2), Fraction(-1), Fraction(-1, 2),
    Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3),
)
G2_BASE: tuple[Fraction, ...] = (Fraction(-2), Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2))
G2: tuple[tuple[Fraction, Fraction], ...] = tuple((x, y) for x in G2_BASE for y in G2_BASE)

# Catalog target signatures on G1 and G2
UNARY_TARGETS: dict[tuple[Val, ...], str] = {
    tuple(G1): "id",
}
for name, fn in zip(UNARY_NAMES, UNARY_FNS):
    UNARY_TARGETS[tuple(fn(x) for x in G1)] = name

BINARY_TARGETS: dict[tuple[Val, ...], str] = {}
for name, fn in zip(BINARY_NAMES, BINARY_FNS):
    BINARY_TARGETS[tuple(fn(x, y) for (x, y) in G2)] = name

# =============================================================================
# 2. Wiring Tree Representation & Exhaustive Generator
# =============================================================================
# Tree nodes:
#   ("var", "x") or ("var", "y")
#   ("u", idx, child)          where idx in 0, 1, 2...
#   ("b", idx, left, right)    where idx in 0, 1, 2...

Tree = tuple

def tree_str(t: Tree) -> str:
    kind = t[0]
    if kind == "var":
        return t[1]
    if kind == "u":
        return f"u{t[1]+1}({tree_str(t[2])})"
    return f"b{t[1]+1}({tree_str(t[2])}, {tree_str(t[3])})"

def tree_vars(t: Tree) -> set[str]:
    if t[0] == "var":
        return {t[1]}
    if t[0] == "u":
        return tree_vars(t[2])
    return tree_vars(t[2]) | tree_vars(t[3])

def canonicalize(t: Tree) -> tuple[Tree, int, int]:
    """Renumber u-holes and b-holes in left-to-right preorder of first appearance."""
    umap: dict[int, int] = {}
    bmap: dict[int, int] = {}
    def rec(node: Tree) -> Tree:
        k = node[0]
        if k == "var":
            return node
        if k == "u":
            idx = node[1]
            if idx not in umap:
                umap[idx] = len(umap)
            return ("u", umap[idx], rec(node[2]))
        idx = node[1]
        if idx not in bmap:
            bmap[idx] = len(bmap)
        return ("b", bmap[idx], rec(node[2]), rec(node[3]))
    ct = rec(t)
    return ct, len(umap), len(bmap)

def generate_shapes(arity: int, max_size: int) -> dict[int, list[Tree]]:
    """
    Generate all unlabelled operator-type tree shapes of size 0..max_size.
    Node kinds at shape stage: ("var", "x"/"y"), ("u", 0, c), ("b", 0, l, r).
    """
    shapes: dict[int, list[Tree]] = {0: [("var", "x")] if arity == 1 else [("var", "x"), ("var", "y")]}
    for s in range(1, max_size + 1):
        cur: list[Tree] = []
        # Unary root: child has size s-1
        for c in shapes[s - 1]:
            cur.append(("u", 0, c))
        # Binary root: left has size sl, right has size s-1-sl
        for sl in range(s):
            sr = s - 1 - sl
            for l in shapes[sl]:
                for r in shapes[sr]:
                    cur.append(("b", 0, l, r))
        shapes[s] = cur
    return shapes

def assign_holes(shape: Tree, max_total_holes: Optional[int]) -> list[tuple[Tree, int, int]]:
    """
    Assign canonical hole indices to all internal nodes of a shape using
    set-partition growth (Bell-number style) separately for u-nodes and b-nodes.
    """
    # Collect positions of u and b nodes in preorder
    u_count = 0
    b_count = 0
    def count_nodes(node: Tree) -> None:
        nonlocal u_count, b_count
        if node[0] == "u":
            u_count += 1
            count_nodes(node[2])
        elif node[0] == "b":
            b_count += 1
            count_nodes(node[2])
            count_nodes(node[3])
    count_nodes(shape)

    def gen_partitions(n: int, max_parts: int) -> list[tuple[int, ...]]:
        if n == 0:
            return [()]
        res: list[tuple[int, ...]] = []
        def bt(pos: int, cur: list[int], next_id: int) -> None:
            if pos == n:
                res.append(tuple(cur))
                return
            for i in range(next_id):
                cur.append(i)
                bt(pos + 1, cur, next_id)
                cur.pop()
            if next_id < max_parts:
                cur.append(next_id)
                bt(pos + 1, cur, next_id + 1)
                cur.pop()
        bt(0, [], 0)
        return res

    max_u = u_count if max_total_holes is None else min(u_count, max_total_holes)
    max_b = b_count if max_total_holes is None else min(b_count, max_total_holes)
    u_parts = gen_partitions(u_count, max_u)
    b_parts = gen_partitions(b_count, max_b)

    out: list[tuple[Tree, int, int]] = []
    for up in u_parts:
        nu = (max(up) + 1) if up else 0
        for bp in b_parts:
            nb = (max(bp) + 1) if bp else 0
            if max_total_holes is not None and (nu + nb) > max_total_holes:
                continue
            ui = 0
            bi = 0
            def fill(node: Tree) -> Tree:
                nonlocal ui, bi
                if node[0] == "var":
                    return node
                if node[0] == "u":
                    idx = up[ui]; ui += 1
                    return ("u", idx, fill(node[2]))
                idx = bp[bi]; bi += 1
                return ("b", idx, fill(node[2]), fill(node[3]))
            t = fill(shape)
            out.append((t, nu, nb))
    return out

def eval_tree_on_grid(t: Tree, u_fill: tuple[int, ...], b_fill: tuple[int, ...], arity: int) -> tuple[Val, ...]:
    if arity == 1:
        def ev1(node: Tree, x: Fraction) -> Val:
            k = node[0]
            if k == "var":
                return x
            if k == "u":
                return UNARY_FNS[u_fill[node[1]]](ev1(node[2], x))
            return BINARY_FNS[b_fill[node[1]]](ev1(node[2], x), ev1(node[3], x))
        return tuple(ev1(t, x) for x in G1)
    else:
        def ev2(node: Tree, x: Fraction, y: Fraction) -> Val:
            k = node[0]
            if k == "var":
                return x if node[1] == "x" else y
            if k == "u":
                return UNARY_FNS[u_fill[node[1]]](ev2(node[2], x, y))
            return BINARY_FNS[b_fill[node[1]]](ev2(node[2], x, y), ev2(node[3], x, y))
        return tuple(ev2(t, x, y) for (x, y) in G2)

def is_constant_or_all_refused(vec: tuple[Val, ...]) -> bool:
    non_none = {v for v in vec if v is not None}
    return len(non_none) <= 1

def explore_arity(arity: int) -> dict:
    t0 = time.time()
    shapes = generate_shapes(arity, max_size=4)
    # Collect all candidate wirings under Bounds A (size 1..3, no hole cap) and B (size 4, <=2 holes)
    candidates: list[tuple[int, Tree, int, int]] = []
    raw_by_size: dict[int, int] = {}
    for s in (1, 2, 3, 4):
        max_h = None if s <= 3 else 2
        cnt = 0
        for sh in shapes[s]:
            if arity == 2 and tree_vars(sh) != {"x", "y"}:
                continue
            for (t, nu, nb) in assign_holes(sh, max_h):
                candidates.append((s, t, nu, nb))
                cnt += 1
        raw_by_size[s] = cnt

    # Sort by (size, expr_str) so smallest representative is encountered first
    candidates.sort(key=lambda item: (item[0], tree_str(item[1])))

    targets = UNARY_TARGETS if arity == 1 else BINARY_TARGETS
    grid_len = len(G1) if arity == 1 else len(G2)

    seen_sigs: dict[tuple, dict] = {}
    dropped_trivial_single_hole = 0
    dropped_ignores_hole = 0
    dropped_dup = 0

    for (size, t, nu, nb) in candidates:
        # Trivial single-hole check
        if size == 1 and ((arity == 1 and t == ("u", 0, ("var", "x"))) or
                          (arity == 2 and t == ("b", 0, ("var", "x"), ("var", "y")))):
            dropped_trivial_single_hole += 1
            continue

        # Evaluate across all fillings
        u_fills = list(itertools.product(range(len(UNARY_NAMES)), repeat=nu))
        b_fills = list(itertools.product(range(len(BINARY_NAMES)), repeat=nb))
        table: dict[tuple[tuple[int, ...], tuple[int, ...]], tuple[Val, ...]] = {}
        for uf in u_fills:
            for bf in b_fills:
                table[(uf, bf)] = eval_tree_on_grid(t, uf, bf, arity)

        # Check if any operator hole is ignored
        ignores = False
        for ui in range(nu):
            # Does varying ui ever change table?
            depends = False
            for uf in u_fills:
                if uf[ui] != 0:
                    continue
                base_val = table[(uf, b_fills[0])] if b_fills else None
                for bf in b_fills:
                    ref = table[(uf, bf)]
                    for alt in range(1, len(UNARY_NAMES)):
                        uf2 = uf[:ui] + (alt,) + uf[ui+1:]
                        if table[(uf2, bf)] != ref:
                            depends = True
                            break
                    if depends:
                        break
                if depends:
                    break
            if not depends:
                ignores = True
                break
        if not ignores:
            for bi in range(nb):
                depends = False
                for bf in b_fills:
                    if bf[bi] != 0:
                        continue
                    for uf in u_fills:
                        ref = table[(uf, bf)]
                        for alt in range(1, len(BINARY_NAMES)):
                            bf2 = bf[:bi] + (alt,) + bf[bi+1:]
                            if table[(uf, bf2)] != ref:
                                depends = True
                                break
                        if depends:
                            break
                    if depends:
                        break
                if not depends:
                    ignores = True
                    break
        if ignores:
            dropped_ignores_hole += 1
            continue

        # Canonical behavioral signature up to permutation of same-kind holes
        u_perms = list(itertools.permutations(range(nu)))
        b_perms = list(itertools.permutations(range(nb)))
        best_sig = None
        for up in u_perms:
            for bp in b_perms:
                sig_rows = []
                for uf in u_fills:
                    uf_p = tuple(uf[p] for p in up)
                    for bf in b_fills:
                        bf_p = tuple(bf[p] for p in bp)
                        sig_rows.append(tuple((0,) if v is None else (1, v.numerator, v.denominator) for v in table[(uf_p, bf_p)]))
                sig = (nu, nb, tuple(sig_rows))
                if best_sig is None or sig < best_sig:
                    best_sig = sig

        if best_sig in seen_sigs:
            seen_sigs[best_sig]["equiv_count"] += 1
            dropped_dup += 1
            continue

        # Compute scores mechanically
        catalog_hits = 0
        hit_targets: set[str] = set()
        hit_examples: list[str] = []
        new_behaviors: set[tuple[Val, ...]] = set()
        total_evals = len(table) * grid_len
        refused_evals = 0

        for (uf, bf), vec in table.items():
            refused_evals += sum(1 for v in vec if v is None)
            if vec in targets:
                catalog_hits += 1
                tname = targets[vec]
                hit_targets.add(tname)
                if len(hit_examples) < 8:
                    fill_parts = [f"u{i+1}={UNARY_NAMES[u]}" for i, u in enumerate(uf)] +                                  [f"b{i+1}={BINARY_NAMES[b]}" for i, b in enumerate(bf)]
                    hit_examples.append(f"({', '.join(fill_parts)}) -> {tname}")
            elif not is_constant_or_all_refused(vec):
                new_behaviors.add(vec)

        rec_score = 10 * len(hit_targets) + catalog_hits
        seen_sigs[best_sig] = {
            "arity": arity,
            "size": size,
            "expr": tree_str(t),
            "nu": nu,
            "nb": nb,
            "num_fillings": len(table),
            "equiv_count": 1,
            "distinct_catalog_targets": len(hit_targets),
            "catalog_targets": sorted(hit_targets),
            "catalog_hits": catalog_hits,
            "recurrence_score": rec_score,
            "distinct_new_behaviors": len(new_behaviors),
            "refusal_rate": round(refused_evals / total_evals, 4),
            "hit_examples": hit_examples,
            "table": table,  # kept in memory only for L3 analysis
        }

    records = list(seen_sigs.values())
    records.sort(key=lambda r: (-r["recurrence_score"], -r["distinct_new_behaviors"], r["size"], r["expr"]))
    elapsed = round(time.time() - t0, 2)
    return {
        "arity": arity,
        "raw_by_size": raw_by_size,
        "raw_total": sum(raw_by_size.values()),
        "dropped_trivial_single_hole": dropped_trivial_single_hole,
        "dropped_ignores_hole": dropped_ignores_hole,
        "dropped_dup": dropped_dup,
        "unique_nontrivial": len(records),
        "elapsed_sec": elapsed,
        "records": records,
    }

def main() -> None:
    res1 = explore_arity(1)
    res2 = explore_arity(2)

    # Save full CSV (without in-memory table)
    csv_path = OUT_DIR / "wirings_ranked.csv"
    fieldnames = [
        "arity", "rank_recurrence", "size", "expr", "nu", "nb", "num_fillings",
        "equiv_count", "distinct_catalog_targets", "catalog_hits", "recurrence_score",
        "distinct_new_behaviors", "refusal_rate", "catalog_targets", "hit_examples"
    ]
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        for res in (res1, res2):
            for idx, r in enumerate(res["records"], start=1):
                w.writerow({
                    "arity": r["arity"],
                    "rank_recurrence": idx,
                    "size": r["size"],
                    "expr": r["expr"],
                    "nu": r["nu"],
                    "nb": r["nb"],
                    "num_fillings": r["num_fillings"],
                    "equiv_count": r["equiv_count"],
                    "distinct_catalog_targets": r["distinct_catalog_targets"],
                    "catalog_hits": r["catalog_hits"],
                    "recurrence_score": r["recurrence_score"],
                    "distinct_new_behaviors": r["distinct_new_behaviors"],
                    "refusal_rate": r["refusal_rate"],
                    "catalog_targets": ";".join(r["catalog_targets"]),
                    "hit_examples": " | ".join(r["hit_examples"]),
                })

    # Print summary
    for label, res in (("UNARY-OUTPUT", res1), ("BINARY-OUTPUT", res2)):
        print(f"=== {label} (elapsed {res['elapsed_sec']}s) ===")
        print(f"  raw_by_size={res['raw_by_size']} total={res['raw_total']}")
        print(f"  dropped: single_hole={res['dropped_trivial_single_hole']}, ignores_hole={res['dropped_ignores_hole']}, dup={res['dropped_dup']}")
        print(f"  unique_nontrivial={res['unique_nontrivial']}")
        print("  Top 15 by recurrence_score:")
        for idx, r in enumerate(res["records"][:15], start=1):
            print(f"    #{idx:2d} [s={r['size']}, u={r['nu']}, b={r['nb']}] {r['expr']:28s} | targets={r['distinct_catalog_targets']} hits={r['catalog_hits']:3d} score={r['recurrence_score']:3d} new={r['distinct_new_behaviors']:3d} eq={r['equiv_count']:2d} | {','.join(r['catalog_targets'])}")

    # Check exact ranks of known forms
    known_checks = [
        (1, "Diag", "b1(x, x)"),
        (1, "Comp", "u1(u2(x))"),
        (1, "Iter2", "u1(u1(x))"),
        (1, "Iter3", "u1(u1(u1(x)))"),
        (1, "Conj_invol", "u1(u2(u1(x)))"),
        (2, "Swap", "b1(y, x)"),
        (2, "RightTwist", "b1(x, u1(y))"),
        (2, "LeftTwist", "b1(u1(x), y)"),
        (2, "PostComp", "u1(b1(x, y))"),
        (2, "BothTwist", "b1(u1(x), u1(y))"),
        (2, "BinTransport_invol", "u1(b1(u1(x), u1(y)))"),
    ]
    print("\n=== RECOVERY OF KNOWN FORMS ===")
    for ar, name, expr in known_checks:
        recs = res1["records"] if ar == 1 else res2["records"]
        matches = [(i+1, r) for i, r in enumerate(recs) if r["expr"] == expr]
        if matches:
            rk, r = matches[0]
            print(f"  {name:20s} ({expr:22s}) -> rank #{rk:4d}/{len(recs)} | score={r['recurrence_score']:3d} targets={r['distinct_catalog_targets']} hits={r['catalog_hits']:3d} new={r['distinct_new_behaviors']:3d} | {','.join(r['catalog_targets'])}")
        else:
            print(f"  {name:20s} ({expr:22s}) -> NOT PRESENT (check if equivalent to smaller rep!)")

    # Also save JSON summary (without raw tables)
    def strip_tables(res: dict) -> dict:
        return {
            **{k: v for k, v in res.items() if k != "records"},
            "top25": [{k: v for k, v in r.items() if k != "table"} for r in res["records"][:25]],
        }
    (OUT_DIR / "summary.json").write_text(json.dumps({"unary": strip_tables(res1), "binary": strip_tables(res2)}, indent=2), encoding="utf-8")

if __name__ == "__main__":
    main()
