#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.24):
Deep Recursive Subtree Rewriter + Dynamic Barrier Rewrite Mining (N in {1..5}).

Upgrades WP 6.23's shallow top-level string matching into:
  1. Flat canonical word/sequence representation over base primitives
     (expanding Comp, Iter, Conj associatively into flat tuples).
  2. Fixpoint adjacent/subtree rewrite engine using Lean-verified laws:
       - swap* · swap* -> ε  (self-inverse cancellation)
       - doubleMid01 · doubleMid01 -> doubleMid01  (WP 6.14 idempotency)
       - tripleFace23 · tripleFace23 -> tripleFace23  (WP 6.15 idempotency)
       - swap23 · tripleFace23 -> tripleFace23  (WP 6.20 invariance)
       - swap01 · doubleMid01 -> doubleMid01 · swap01  (WP 6.18 commutation)
       - swap23 · swap01 -> swap01 · swap23  (WP 6.14 commutation)
       - swap01 · swap12 · swap01 · swap12 · swap01 · swap12 -> ε  (WP 6.14 order-3 cycle)
       - swap12 · swap01 · swap12 · swap01 · swap12 · swap01 -> ε  (symmetric order-3 cycle)
  3. Dynamic barrier memoization: any candidate whose normalized word was already
     seen is pruned BEFORE exact Fraction probe evaluation!

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Byte-identical across PYTHONHASHSEED=11 and 999
  - Read-only against all 264 locked files in GLOBAL-MANIFEST-264.json + 3 WP 9.19 runners (267 total)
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
MANIFEST_264_PATH = HERE / "GLOBAL-MANIFEST-264.json"
RECEIPTS_OUT = HERE / "dtbr_wp624_recursive_rewriter_receipts.json"
WP919_FILES = ("GLOBAL-MANIFEST-264.json", "verify_all_264.py", "Makefile.all264")

BaryCoord = tuple[Fraction, Fraction, Fraction, Fraction]
OpFn = Callable[[BaryCoord], BaryCoord]
Word = tuple[str, ...]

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


def normalize_word(word: Word) -> tuple[Word, int]:
    """Fixpoint recursive subtree rewrite engine over flat operation words.
    Convention: (op1, op2, ...) means apply op1 FIRST? No, matches Comp(a, b) => a(b(x)),
    so `word = (a, b)` applies `b` first then `a`.
    """
    w = list(word)
    rewrites = 0
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(w):
            # 6-token order-3 cycle rules: (swap01, swap12)^3 = ε and (swap12, swap01)^3 = ε
            if i + 6 <= len(w):
                seg6 = tuple(w[i : i + 6])
                if seg6 in (
                    ("swap01", "swap12", "swap01", "swap12", "swap01", "swap12"),
                    ("swap12", "swap01", "swap12", "swap01", "swap12", "swap01"),
                ):
                    del w[i : i + 6]
                    rewrites += 1
                    changed = True
                    break
            # 2-token rules
            if i + 2 <= len(w):
                a, b = w[i], w[i + 1]
                if a in SWAP_NAMES and a == b:
                    del w[i : i + 2]
                    rewrites += 1
                    changed = True
                    break
                if a == "doubleMid01" and b == "doubleMid01":
                    del w[i + 1]
                    rewrites += 1
                    changed = True
                    break
                if a == "tripleFace23" and b == "tripleFace23":
                    del w[i + 1]
                    rewrites += 1
                    changed = True
                    break
                if a == "swap23" and b == "tripleFace23":
                    del w[i]
                    rewrites += 1
                    changed = True
                    break
                if a == "swap01" and b == "doubleMid01":
                    w[i], w[i + 1] = b, a
                    rewrites += 1
                    changed = True
                    break
                if a == "swap23" and b == "swap01":
                    w[i], w[i + 1] = b, a
                    rewrites += 1
                    changed = True
                    break
            i += 1
    return tuple(w), rewrites


def snapshot_locked_267() -> dict[str, str]:
    manifest = json.loads(MANIFEST_264_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 264-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP919_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


@dataclass(frozen=True)
class OpEntry:
    order: int
    tag: str
    expr: str
    word: Word
    fn: OpFn
    sig: tuple[BaryCoord, ...]


def run_recursive_rewriter(max_order: int = 5, per_order_budget: int = 24) -> dict:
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
        id_sig: OpEntry(0, "Id", "id", (), op_id, id_sig),
    }
    seen_norm_words: set[Word] = {()}
    frontier: list[OpEntry] = []
    for name, fn in base_specs:
        sig = make_sig(fn)
        w = (name,)
        entry = OpEntry(0, "Base", name, w, fn, sig)
        known_reps[sig] = entry
        seen_norm_words.add(w)
        frontier.append(entry)

    levels: list[dict] = []
    total_raw = 0
    total_pre_pruned = 0
    total_evaluated = 0

    for k in range(1, max_order + 1):
        candidates: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))
        level_raw = 0
        level_pruned = 0
        level_rewrite_steps = 0

        def try_admit(tag: str, expr: str, raw_word: Word, mk_fn: Callable[[], OpFn]) -> None:
            nonlocal level_raw, level_pruned, level_rewrite_steps
            level_raw += 1
            norm_w, rsteps = normalize_word(raw_word)
            level_rewrite_steps += rsteps
            if norm_w in seen_norm_words:
                level_pruned += 1
                return
            seen_norm_words.add(norm_w)
            fn = mk_fn()
            candidates.append(OpEntry(k, tag, expr, norm_w, fn, make_sig(fn)))

        for a in pool:
            for b in pool:
                if max(a.order, b.order) != k - 1 or a.expr == "id" or b.expr == "id":
                    continue
                try_admit("Comp", f"Comp({a.expr},{b.expr})", a.word + b.word, lambda af=a.fn, bf=b.fn: make_comp(af, bf))

        for a in pool:
            if a.order != k - 1 or a.expr == "id":
                continue
            for m in (2, 3):
                try_admit("Iter", f"Iter({a.expr},{m})", a.word * m, lambda af=a.fn, mm=m: make_iter(af, mm))

        for gname, gfn in involutions:
            for a in pool:
                if a.order != k - 1 or a.expr == "id" or a.expr == gname:
                    continue
                try_admit("Conj", f"Conj({gname},{a.expr})", (gname,) + a.word + (gname,), lambda gf=gfn, af=a.fn: make_conj(gf, af))

        candidates.sort(key=lambda e: (e.order, e.tag, e.expr))
        new_entries: list[OpEntry] = []
        post_rewrites = 0
        for c in candidates:
            if c.sig in known_reps:
                post_rewrites += 1
                continue
            known_reps[c.sig] = c
            new_entries.append(c)

        new_entries.sort(key=lambda e: (min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr))
        kept = new_entries[:per_order_budget]
        frontier.extend(kept)
        total_raw += level_raw
        total_pre_pruned += level_pruned
        total_evaluated += len(candidates)

        ratio = Fraction(level_pruned, level_raw) if level_raw else Fraction(0, 1)
        levels.append({
            "order": k,
            "raw_candidates": level_raw,
            "pre_pruned_by_recursive_L": level_pruned,
            "pre_prune_ratio": frac_str(ratio),
            "rewrite_steps_fired": level_rewrite_steps,
            "evaluated": len(candidates),
            "post_rewrites": post_rewrites,
            "novel_added": len(new_entries),
            "cumulative_classes": len(known_reps),
        })

    total_saved_ratio = Fraction(total_pre_pruned, total_raw)
    return {
        "total_raw": total_raw,
        "total_pre_pruned": total_pre_pruned,
        "total_evaluated": total_evaluated,
        "total_pre_prune_ratio": frac_str(total_saved_ratio),
        "final_classes": len(known_reps),
        "levels": levels,
    }


def run_suite() -> dict:
    pre = snapshot_locked_267()
    rec = run_recursive_rewriter()
    post = snapshot_locked_267()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.24 run!"

    # Compare against WP 6.23 unpruned total_evaluated = 8733 and WP 6.23 shallow pre_pruned = 24
    wp623_shallow_pruned = 24
    improvement_over_wp623 = rec["total_pre_pruned"] - wp623_shallow_pruned
    all_ok = (rec["total_pre_pruned"] > wp623_shallow_pruned) and (rec["levels"][4]["pre_pruned_by_recursive_L"] > 0) and (pre == post)

    seq_digest = sha256_text("\n".join([
        f"tot:{rec['total_raw']}:{rec['total_pre_pruned']}:{rec['total_evaluated']}:{rec['final_classes']}",
        *[f"L{lv['order']}:{lv['raw_candidates']}:{lv['pre_pruned_by_recursive_L']}:{lv['evaluated']}:{lv['cumulative_classes']}" for lv in rec["levels"]],
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.24",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "wp623_shallow_pruned": wp623_shallow_pruned,
        "improvement_over_wp623": improvement_over_wp623,
        "candidate_sequence_sha256": seq_digest,
        **rec,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.24: Deep Recursive Subtree Rewriter)")
    print(f"Total pre-pruned: {res['total_pre_pruned']}/{res['total_raw']} (ratio={res['total_pre_prune_ratio']}) vs WP 6.23 shallow={res['wp623_shallow_pruned']} (+{res['improvement_over_wp623']})")
    print(f"Final cumulative classes: {res['final_classes']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw | pre_pruned | pre_prune_ratio | evaluated | cumulative_classes |")
    print("|---:|---:|---:|---:|---:|---:|")
    for lv in res["levels"]:
        print(
            f"| {lv['order']} | {lv['raw_candidates']} | {lv['pre_pruned_by_recursive_L']} | "
            f"{lv['pre_prune_ratio']} | {lv['evaluated']} | {lv['cumulative_classes']} |"
        )
    print()
    print(f"Protected files (264+WP9.19) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
