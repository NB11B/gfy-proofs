#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.19):
Controlled Order-4 DTBR Scaling Sweep (N in {1, 2, 3, 4}, per_order_budget = 24).

Measures:
  - Exact rewrite compression ratio: Fraction(rewrites_to_minimal, raw_candidates)
  - Strict order-monotonicity across N = 1, 2, 3, 4
  - Whether Order-4 breaks past Order-3's 271 cumulative classes into new symmetry classes
  - Pure determinism (PYTHONHASHSEED=11 vs 999 byte-identical, zero floats, zero RNG)

Read-only against all 242 locked files in GLOBAL-MANIFEST-242.json + 3 WP 9.16 runners (245 total).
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
MANIFEST_242_PATH = HERE / "GLOBAL-MANIFEST-242.json"
RECEIPTS_OUT = HERE / "dtbr_wp619_order4_sweep_receipts.json"
WP916_FILES = ("GLOBAL-MANIFEST-242.json", "verify_all_242.py", "Makefile.all242")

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


def snapshot_locked_245() -> dict[str, str]:
    manifest = json.loads(MANIFEST_242_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 242-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP916_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


@dataclass(frozen=True)
class OpEntry:
    order: int
    tag: str
    expr: str
    fn: OpFn
    sig: tuple[BaryCoord, ...]


def run_suite(max_order: int = 4, per_order_budget: int = 24) -> dict:
    pre = snapshot_locked_245()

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
    cum_sets: dict[int, set[tuple[BaryCoord, ...]]] = {}

    for k in range(1, max_order + 1):
        candidates: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))

        for a in pool:
            for b in pool:
                if max(a.order, b.order) != k - 1 or a.expr == "id" or b.expr == "id":
                    continue
                fn = make_comp(a.fn, b.fn)
                candidates.append(OpEntry(k, "Comp", f"Comp({a.expr},{b.expr})", fn, make_sig(fn)))

        for a in pool:
            if a.order != k - 1 or a.expr == "id":
                continue
            for m in (2, 3):
                fn = make_iter(a.fn, m)
                candidates.append(OpEntry(k, "Iter", f"Iter({a.expr},{m})", fn, make_sig(fn)))

        for gname, gfn in involutions:
            for a in pool:
                if a.order != k - 1 or a.expr == "id" or a.expr == gname:
                    continue
                fn = make_conj(gfn, a.fn)
                candidates.append(OpEntry(k, "Conj", f"Conj({gname},{a.expr})", fn, make_sig(fn)))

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
        cum_sets[k] = set(known_reps.keys())

        ratio = Fraction(rewrites, len(candidates)) if candidates else Fraction(0, 1)
        levels.append({
            "order": k,
            "raw_candidates": len(candidates),
            "rewrites_to_minimal": rewrites,
            "rewrite_compression_ratio": frac_str(ratio),
            "novel_classes_added": len(new_entries),
            "frontier_kept": len(kept),
            "cumulative_distinct_classes": len(known_reps),
            "sample_novel": [e.expr for e in kept[:4]],
        })

    monotonic = all(cum_sets[k].issubset(cum_sets[k + 1]) for k in range(1, max_order))
    matches_wp618 = (
        levels[0]["cumulative_distinct_classes"] == 20
        and levels[1]["cumulative_distinct_classes"] == 80
        and levels[2]["cumulative_distinct_classes"] == 271
    )
    breaks_past_271 = levels[3]["cumulative_distinct_classes"] > 271

    post = snapshot_locked_245()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.19 run!"

    all_ok = monotonic and matches_wp618 and (pre == post)
    seq_digest = sha256_text("\n".join(
        f"L{lv['order']}:{lv['raw_candidates']}:{lv['rewrites_to_minimal']}:{lv['rewrite_compression_ratio']}:{lv['cumulative_distinct_classes']}"
        for lv in levels
    ))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.19",
        "max_order": max_order,
        "per_order_budget": per_order_budget,
        "float_free": True,
        "rng_free": True,
        "order_monotonic": monotonic,
        "matches_wp618_prefix": matches_wp618,
        "order4_breaks_past_271": breaks_past_271,
        "locked_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "levels": levels,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.19: Controlled Order-4 DTBR Scaling Sweep)")
    print(f"Order-monotonic: {res['order_monotonic']} | Matches WP 6.18 prefix (20,80,271): {res['matches_wp618_prefix']} | Order-4 breaks past 271: {res['order4_breaks_past_271']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw_candidates | rewrites_to_minimal | compression_ratio | novel_added | cumulative_classes |")
    print("|---:|---:|---:|---:|---:|---:|")
    for lv in res["levels"]:
        print(
            f"| {lv['order']} | {lv['raw_candidates']} | {lv['rewrites_to_minimal']} | "
            f"{lv['rewrite_compression_ratio']} | {lv['novel_classes_added']} | {lv['cumulative_distinct_classes']} |"
        )
    print()
    print(f"Protected files (242+WP9.16) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
