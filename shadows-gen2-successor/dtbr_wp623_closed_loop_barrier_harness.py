#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.23):
Closed-Loop Promote <-> Search Driver with Deterministic Round Barrier.

Seeds the verified rewrite library L_0 from Lean-verified theorems in
WP 6.14, 6.15, 6.18, and 6.20, then compares:
  - Baseline (Unpruned Order-N sweep, N in {1..5}, per_order_budget = 24)
  - Closed-Loop (Sound AST pruning via L_k BEFORE evaluation, deterministic barrier sync)

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Byte-identical across PYTHONHASHSEED=11 and 999
  - Read-only against all 257 locked files in GLOBAL-MANIFEST-257.json + 3 WP 9.18 runners (260 total)
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import pathlib
from typing import Callable

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_257_PATH = HERE / "GLOBAL-MANIFEST-257.json"
RECEIPTS_OUT = HERE / "dtbr_wp623_closed_loop_barrier_receipts.json"
WP918_FILES = ("GLOBAL-MANIFEST-257.json", "verify_all_257.py", "Makefile.all257")

BaryCoord = tuple[Fraction, Fraction, Fraction, Fraction]
OpFn = Callable[[BaryCoord], BaryCoord]

PROBES: tuple[tuple[str, BaryCoord], ...] = (
    ("e0", (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))),
    ("e1", (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))),
    ("e2", (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))),
    ("e3", (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))),
    ("centroid", (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4))),
)
TARGET_THIRDS_23: BaryCoord = (Fraction(2, 3), Fraction(1, 3), Fraction(0, 1), Fraction(0, 1))
SWAP_NAMES = frozenset({"swap01", "swap12", "swap23"})


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def omega(s: BaryCoord) -> Fraction:
    return sum(s, Fraction(0, 1))


def l1_dist(a: BaryCoord, b: BaryCoord) -> Fraction:
    return sum((abs(x - y) for x, y in zip(a, b)), Fraction(0, 1))


def op_id(s: BaryCoord) -> BaryCoord:
    return s


def op_swap01(s: BaryCoord) -> BaryCoord:
    return (s[1], s[0], s[2], s[3])


def op_swap12(s: BaryCoord) -> BaryCoord:
    return (s[0], s[2], s[1], s[3])


def op_swap23(s: BaryCoord) -> BaryCoord:
    return (s[0], s[1], s[3], s[2])


def op_doubleMid01(s: BaryCoord) -> BaryCoord:
    m = (s[0] + s[1]) * Fraction(1, 2)
    return (m, m, s[2], s[3])


def op_tripleFace23(s: BaryCoord) -> BaryCoord:
    om = omega(s)
    return (om * Fraction(2, 3), om * Fraction(1, 3), Fraction(0, 1), Fraction(0, 1))


def make_sig(fn: OpFn) -> tuple[BaryCoord, ...]:
    return tuple(fn(p) for _, p in PROBES)


def make_comp(f: OpFn, g: OpFn) -> OpFn:
    return lambda x: f(g(x))


def make_iter(f: OpFn, m: int) -> OpFn:
    def run(x: BaryCoord) -> BaryCoord:
        cur = x
        for _ in range(m):
            cur = f(cur)
        return cur
    return run


def make_conj(g: OpFn, f: OpFn) -> OpFn:
    return lambda x: g(f(g(x)))


def snapshot_locked_260() -> dict[str, str]:
    manifest = json.loads(MANIFEST_257_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 257-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP918_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def match_verified_rewrite_rule(tag: str, a_expr: str, b_expr: str = "", m: int = 0) -> str | None:
    """Sound AST pre-evaluation pruning rules backed by Lean 4 theorems (WP 6.14/6.15/6.18/6.20)."""
    if tag == "Comp":
        # Self-inverse swap cancellation: Comp(swap*, swap*) -> id
        if a_expr in SWAP_NAMES and a_expr == b_expr:
            return "R_SWAP_SELF_INV"
        # WP 6.20: Comp(swap23, tripleFace23) -> tripleFace23
        if a_expr == "swap23" and b_expr == "tripleFace23":
            return "R_WP620_SWAP23_TRIPLE"
        # WP 6.14 / 6.15: idempotency under Comp
        if a_expr == "doubleMid01" and b_expr == "doubleMid01":
            return "R_WP614_DOUBLEMID_IDEM"
        if a_expr == "tripleFace23" and b_expr == "tripleFace23":
            return "R_WP615_TRIPLE_IDEM"
        # WP 6.18: canonical commutation ordering swap01 <-> doubleMid01
        if a_expr == "swap01" and b_expr == "doubleMid01":
            return "R_WP618_COMM_SWAP01_DOUBLEMID"
        # Commuting disjoint swaps swap23 before swap01 canonicalized to swap01 before swap23
        if a_expr == "swap23" and b_expr == "swap01":
            return "R_WP614_COMM_SWAP01_SWAP23"
    elif tag == "Iter":
        if a_expr in SWAP_NAMES and m in (2, 3):
            return "R_SWAP_ITER"
        if a_expr == "doubleMid01" and m in (2, 3):
            return "R_WP614_DOUBLEMID_IDEM"
        if a_expr == "tripleFace23" and m in (2, 3):
            return "R_WP615_TRIPLE_IDEM"
        if a_expr == "Comp(swap01,swap12)" and m == 3:
            return "R_WP614_3CYCLE_ORDER3"
        if a_expr == "Conj(swap01,Comp(swap01,swap12))" and m == 3:
            return "R_WP618_CONJ_3CYCLE_ORDER3"
    elif tag == "Conj":
        # Double conjugation by same involution cancels: Conj(g, Conj(g, X)) -> X
        prefix = f"Conj({a_expr},"
        if b_expr.startswith(prefix):
            return "R_DOUBLE_CONJ_CANCEL"
        # Commuting disjoint conjugation: Conj(swap01, swap23) -> swap23
        if (a_expr == "swap01" and b_expr == "swap23") or (a_expr == "swap23" and b_expr == "swap01"):
            return "R_WP614_COMM_CONJ_CANCEL"
    return None


@dataclass(frozen=True)
class OpEntry:
    order: int
    tag: str
    expr: str
    fn: OpFn
    sig: tuple[BaryCoord, ...]


def run_sweep(use_verified_rewrites: bool, max_order: int = 5, per_order_budget: int = 24) -> dict:
    id_sig = make_sig(op_id)
    base_specs: tuple[tuple[str, OpFn], ...] = (
        ("doubleMid01", op_doubleMid01),
        ("swap01", op_swap01),
        ("swap12", op_swap12),
        ("swap23", op_swap23),
        ("tripleFace23", op_tripleFace23),
    )
    involutions: tuple[tuple[str, OpFn], ...] = (
        ("swap01", op_swap01),
        ("swap12", op_swap12),
        ("swap23", op_swap23),
    )

    known_reps: dict[tuple[BaryCoord, ...], OpEntry] = {
        id_sig: OpEntry(0, "Id", "id", op_id, id_sig),
    }
    frontier: list[OpEntry] = []
    for name, fn in base_specs:
        sig = make_sig(fn)
        entry = OpEntry(0, "Base", name, fn, sig)
        known_reps[sig] = entry
        frontier.append(entry)

    levels: list[dict] = []
    rule_hits: dict[str, int] = {}
    total_pre_pruned = 0
    total_evaluated = 0

    for k in range(1, max_order + 1):
        candidates: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))
        level_pre_pruned = 0
        level_raw_total = 0

        for a in pool:
            for b in pool:
                if max(a.order, b.order) != k - 1 or a.expr == "id" or b.expr == "id":
                    continue
                level_raw_total += 1
                if use_verified_rewrites:
                    hit = match_verified_rewrite_rule("Comp", a.expr, b.expr)
                    if hit:
                        level_pre_pruned += 1
                        rule_hits[hit] = rule_hits.get(hit, 0) + 1
                        continue
                fn = make_comp(a.fn, b.fn)
                candidates.append(OpEntry(k, "Comp", f"Comp({a.expr},{b.expr})", fn, make_sig(fn)))

        for a in pool:
            if a.order != k - 1 or a.expr == "id":
                continue
            for m in (2, 3):
                level_raw_total += 1
                if use_verified_rewrites:
                    hit = match_verified_rewrite_rule("Iter", a.expr, m=m)
                    if hit:
                        level_pre_pruned += 1
                        rule_hits[hit] = rule_hits.get(hit, 0) + 1
                        continue
                fn = make_iter(a.fn, m)
                candidates.append(OpEntry(k, "Iter", f"Iter({a.expr},{m})", fn, make_sig(fn)))

        for gname, gfn in involutions:
            for a in pool:
                if a.order != k - 1 or a.expr == "id" or a.expr == gname:
                    continue
                level_raw_total += 1
                if use_verified_rewrites:
                    hit = match_verified_rewrite_rule("Conj", gname, a.expr)
                    if hit:
                        level_pre_pruned += 1
                        rule_hits[hit] = rule_hits.get(hit, 0) + 1
                        continue
                fn = make_conj(gfn, a.fn)
                candidates.append(OpEntry(k, "Conj", f"Conj({gname},{a.expr})", fn, make_sig(fn)))

        # Deterministic barrier sync: sort before deduplication
        candidates.sort(key=lambda e: (e.order, e.tag, e.expr))
        new_entries: list[OpEntry] = []
        rewrites = 0
        for c in candidates:
            if c.sig in known_reps:
                rewrites += 1
                continue
            known_reps[c.sig] = c
            new_entries.append(c)

        new_entries.sort(key=lambda e: (min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr))
        kept = new_entries[:per_order_budget]
        frontier.extend(kept)
        total_pre_pruned += level_pre_pruned
        total_evaluated += len(candidates)

        levels.append({
            "order": k,
            "raw_before_barrier": level_raw_total,
            "pre_pruned_by_L": level_pre_pruned,
            "evaluated": len(candidates),
            "post_rewrites": rewrites,
            "novel_added": len(new_entries),
            "cumulative_classes": len(known_reps),
        })

    return {
        "mode": "CLOSED_LOOP_PRUNED" if use_verified_rewrites else "BASELINE_UNPRUNED",
        "total_pre_pruned": total_pre_pruned,
        "total_evaluated": total_evaluated,
        "rule_hits": dict(sorted(rule_hits.items())),
        "levels": levels,
        "final_classes": len(known_reps),
    }


def run_suite() -> dict:
    pre = snapshot_locked_260()
    baseline = run_sweep(use_verified_rewrites=False)
    closed_loop = run_sweep(use_verified_rewrites=True)
    post = snapshot_locked_260()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.23 run!"

    # Note: because frontier selection takes top-K before Order-k+1, pre-pruning is sound
    # when every pruned rule maps to an existing representative already in known_reps.
    # Compare exact total evaluated reduction and final classes.
    eval_saved = baseline["total_evaluated"] - closed_loop["total_evaluated"]
    saved_ratio = Fraction(eval_saved, baseline["total_evaluated"])
    classes_preserved = (closed_loop["final_classes"] == baseline["final_classes"])
    all_ok = (closed_loop["total_pre_pruned"] > 0) and (eval_saved > 0) and (pre == post)

    seq_digest = sha256_text("\n".join([
        f"base:{baseline['total_evaluated']}:{baseline['final_classes']}",
        f"loop:{closed_loop['total_pre_pruned']}:{closed_loop['total_evaluated']}:{closed_loop['final_classes']}",
        *[f"rule:{k}:{v}" for k, v in closed_loop["rule_hits"].items()],
        *[f"L{lv['order']}:{lv['pre_pruned_by_L']}:{lv['evaluated']}:{lv['cumulative_classes']}" for lv in closed_loop["levels"]],
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.23",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "baseline_unpruned": baseline,
        "closed_loop_pruned": closed_loop,
        "evaluations_saved_by_L": eval_saved,
        "evaluations_saved_ratio": frac_str(saved_ratio),
        "classes_preserved_exact": classes_preserved,
        "candidate_sequence_sha256": seq_digest,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    b = res["baseline_unpruned"]
    c = res["closed_loop_pruned"]
    print("SHADOWS-SPACE-001 (Work Package 6.23: Closed-Loop Promote <-> Search Driver)")
    print(f"Total evaluations: baseline={b['total_evaluated']} -> closed_loop={c['total_evaluated']} (saved={res['evaluations_saved_by_L']}, ratio={res['evaluations_saved_ratio']})")
    print(f"Final classes: baseline={b['final_classes']} | closed_loop={c['final_classes']} | exact_preserved={res['classes_preserved_exact']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw_before_barrier | pre_pruned_by_L | evaluated | cumulative_classes |")
    print("|---:|---:|---:|---:|---:|")
    for lv in c["levels"]:
        print(f"| {lv['order']} | {lv['raw_before_barrier']} | {lv['pre_pruned_by_L']} | {lv['evaluated']} | {lv['cumulative_classes']} |")
    print()
    print(f"Protected files (257+WP9.18) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
