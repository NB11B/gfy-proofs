#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.31):
Controlled Order-7 Ladder (`N in {1..7}`) with:
  1. 3-lane Stratified Budget (8 dyadic-heavy, 8 ternary-heavy, 8 mixed `2^a * 3^b` = 24/order)
  2. Denominator-Envelope Tracking (`max_b2`, `max_b3`, `pure_dyadic`, `pure_ternary`, `mixed`)
  3. Online Rewrite Mining at the Round Barrier (colliding signatures queued with shorter LHS/RHS)

Reports all 5 metrics per order (exact Fractions, zero floats, zero RNG):
  1. `raw_candidates` vs `pre_pruned` (`pre_prune_ratio`)
  2. `cumulative_classes` and branching ratio `ΔC_k / ΔC_{k-1}`
  3. `(max_b2, max_b3)` under the stratified budget
  4. `pure_dyadic` vs `pure_ternary` vs `mixed` counts & shares
  5. Top 3 mined rewrite identities at the barrier (`k >= 5` / overall)

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 292 locked files in GLOBAL-MANIFEST-292.json + 3 WP 9.23 runners (295 total)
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
MANIFEST_292_PATH = HERE / "GLOBAL-MANIFEST-292.json"
RECEIPTS_OUT = HERE / "dtbr_wp631_order7_stratified_receipts.json"
WP923_FILES = ("GLOBAL-MANIFEST-292.json", "verify_all_292.py", "Makefile.all292")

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
TARGET_DYADIC: BaryCoord = (Fraction(1, 2), Fraction(1, 2), Fraction(0, 1), Fraction(0, 1))
SWAP_NAMES = frozenset({"swap01", "swap12", "swap23"})


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def omega(s: BaryCoord) -> Fraction:
    return sum(s, Fraction(0, 1))


def l1_dist(a: BaryCoord, b: BaryCoord) -> Fraction:
    return sum((abs(x - y) for x, y in zip(a, b)), Fraction(0, 1))


def factor_2_3(n: int) -> tuple[int, int, int]:
    a = 0
    b = 0
    rem = abs(n)
    while rem % 2 == 0:
        rem //= 2
        a += 1
    while rem % 3 == 0:
        rem //= 3
        b += 1
    return (a, b, rem)


def sig_exps(sig: tuple[BaryCoord, ...]) -> tuple[int, int]:
    max_a = 0
    max_b = 0
    for vec in sig:
        for q in vec:
            a, b, _ = factor_2_3(q.denominator)
            if a > max_a:
                max_a = a
            if b > max_b:
                max_b = b
    return (max_a, max_b)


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


def op_tripleMid01(s: BaryCoord) -> BaryCoord:
    n0 = (s[0] * 2 + s[1]) * Fraction(1, 3)
    n1 = (s[0] + s[1] * 2) * Fraction(1, 3)
    return (n0, n1, s[2], s[3])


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


def normalize_word_v5(word: Word) -> tuple[Word, int]:
    w = list(word)
    rewrites = 0
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(w):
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
            if i + 3 <= len(w):
                seg3 = tuple(w[i : i + 3])
                if seg3 == ("swap12", "swap01", "swap12"):
                    w[i : i + 3] = ["swap01", "swap12", "swap01"]
                    rewrites += 1
                    changed = True
                    break
                if seg3 == ("swap23", "swap12", "swap23"):
                    w[i : i + 3] = ["swap12", "swap23", "swap12"]
                    rewrites += 1
                    changed = True
                    break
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
                if a == "tripleFace23" and b in SWAP_NAMES:
                    del w[i + 1]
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
                if a == "tripleMid01" and b == "doubleMid01":
                    del w[i]
                    rewrites += 1
                    changed = True
                    break
                if a == "doubleMid01" and b == "tripleMid01":
                    del w[i + 1]
                    rewrites += 1
                    changed = True
                    break
            i += 1
    return tuple(w), rewrites


@dataclass(frozen=True)
class OpEntry:
    order: int
    tag: str
    expr: str
    word: Word
    fn: OpFn
    sig: tuple[BaryCoord, ...]
    b2: int
    b3: int


def select_3lane_budget(new_e: list[OpEntry], budget: int = 24) -> list[OpEntry]:
    """3-lane stratified budget: 8 dyadic-heavy, 8 ternary-heavy, 8 mixed `2^a * 3^b`."""
    per_lane = budget // 3
    dyadic_lane = sorted(
        [e for e in new_e if e.b3 == 0],
        key=lambda e: (-e.b2, min(l1_dist(p, TARGET_DYADIC) for p in e.sig), e.tag, e.expr),
    )
    ternary_lane = sorted(
        [e for e in new_e if e.b2 == 0 and e.b3 > 0],
        key=lambda e: (-e.b3, min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr),
    )
    mixed_lane = sorted(
        [e for e in new_e if e.b2 > 0 and e.b3 > 0],
        key=lambda e: (-(e.b2 + e.b3), abs(e.b2 - e.b3), e.tag, e.expr),
    )
    picked: list[OpEntry] = []
    seen: set[tuple[BaryCoord, ...]] = set()
    for lane in (dyadic_lane, ternary_lane, mixed_lane):
        cnt = 0
        for e in lane:
            if cnt >= per_lane:
                break
            if e.sig not in seen:
                picked.append(e)
                seen.add(e.sig)
                cnt += 1
    # Backfill remaining slots deterministically from full pool if any lane was short
    if len(picked) < budget:
        rest = sorted(
            new_e,
            key=lambda e: (-(e.b2 + e.b3), min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr),
        )
        for e in rest:
            if len(picked) >= budget:
                break
            if e.sig not in seen:
                picked.append(e)
                seen.add(e.sig)
    return picked


def run_order7_ladder(max_order: int = 7, per_order_budget: int = 24) -> dict:
    id_sig = make_sig(op_id)
    base_specs: tuple[tuple[str, OpFn], ...] = (
        ("doubleMid01", op_doubleMid01),
        ("swap01", op_swap01),
        ("swap12", op_swap12),
        ("swap23", op_swap23),
        ("tripleFace23", op_tripleFace23),
        ("tripleMid01", op_tripleMid01),
    )
    involutions: tuple[tuple[str, OpFn], ...] = (
        ("swap01", op_swap01),
        ("swap12", op_swap12),
        ("swap23", op_swap23),
    )
    known_reps: dict[tuple[BaryCoord, ...], OpEntry] = {id_sig: OpEntry(0, "Id", "id", (), op_id, id_sig, 0, 0)}
    seen_norm_words: set[Word] = {()}
    frontier: list[OpEntry] = []
    for name, fn in base_specs:
        sig = make_sig(fn)
        b2, b3 = sig_exps(sig)
        w = (name,)
        e = OpEntry(0, "Base", name, w, fn, sig, b2, b3)
        known_reps[sig] = e
        seen_norm_words.add(w)
        frontier.append(e)

    levels: list[dict] = []
    mined_rewrites: dict[tuple[Word, Word], int] = {}
    total_raw = total_pruned = total_eval = 0
    global_max_b2 = global_max_b3 = 0
    prev_novel: int | None = None

    for k in range(1, max_order + 1):
        cands: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))
        lr = lp = 0

        def try_admit(tag: str, expr: str, raw_word: Word, mk_fn: Callable[[], OpFn]) -> None:
            nonlocal lr, lp
            lr += 1
            nw, _ = normalize_word_v5(raw_word)
            if nw in seen_norm_words:
                lp += 1
                return
            seen_norm_words.add(nw)
            fn = mk_fn()
            sig = make_sig(fn)
            b2, b3 = sig_exps(sig)
            cands.append(OpEntry(k, tag, expr, nw, fn, sig, b2, b3))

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
        for gn, gf in involutions:
            for a in pool:
                if a.order != k - 1 or a.expr == "id" or a.expr == gn:
                    continue
                try_admit("Conj", f"Conj({gn},{a.expr})", (gn,) + a.word + (gn,), lambda g=gf, af=a.fn: make_conj(g, af))

        cands.sort(key=lambda e: (e.order, e.tag, e.expr))
        new_e: list[OpEntry] = []
        pure_dyadic = pure_ternary = mixed_2_3 = 0
        lm2 = lm3 = 0
        level_collisions = 0
        for c in cands:
            if c.sig in known_reps:
                level_collisions += 1
                rep = known_reps[c.sig]
                if len(rep.word) < len(c.word):
                    pair = (c.word, rep.word)
                    mined_rewrites[pair] = mined_rewrites.get(pair, 0) + (len(c.word) - len(rep.word))
                continue
            known_reps[c.sig] = c
            new_e.append(c)
            if c.b2 > lm2:
                lm2 = c.b2
            if c.b3 > lm3:
                lm3 = c.b3
            if c.b2 > global_max_b2:
                global_max_b2 = c.b2
            if c.b3 > global_max_b3:
                global_max_b3 = c.b3
            if c.b3 == 0:
                pure_dyadic += 1
            elif c.b2 == 0:
                pure_ternary += 1
            else:
                mixed_2_3 += 1

        frontier.extend(select_3lane_budget(new_e, per_order_budget))
        novel_n = len(new_e)
        branching = frac_str(Fraction(novel_n, prev_novel)) if (prev_novel and prev_novel > 0) else "N/A"
        prev_novel = novel_n

        total_raw += lr
        total_pruned += lp
        total_eval += len(cands)
        levels.append({
            "order": k,
            "raw_candidates": lr,
            "pre_pruned": lp,
            "pre_prune_ratio": frac_str(Fraction(lp, lr)) if lr else "0/1",
            "evaluated": len(cands),
            "collisions_mined": level_collisions,
            "novel_classes": novel_n,
            "branching_ratio": branching,
            "cumulative_classes": len(known_reps),
            "max_base2_exp": lm2,
            "max_base3_exp": lm3,
            "pure_dyadic_novel": pure_dyadic,
            "pure_ternary_novel": pure_ternary,
            "mixed_2_3_novel": mixed_2_3,
        })

    top_mined = sorted(
        mined_rewrites.items(),
        key=lambda kv: (-kv[1], len(kv[0][0]), kv[0][0], kv[0][1]),
    )[:10]
    return {
        "total_raw": total_raw,
        "total_pre_pruned": total_pruned,
        "total_evaluated": total_eval,
        "total_pre_prune_ratio": frac_str(Fraction(total_pruned, total_raw)),
        "final_classes": len(known_reps),
        "global_max_base2_exp": global_max_b2,
        "global_max_base3_exp": global_max_b3,
        "top_mined_rewrites": [
            {
                "lhs": list(lhs),
                "rhs": list(rhs),
                "token_savings_score": score,
            }
            for (lhs, rhs), score in top_mined
        ],
        "levels": levels,
    }


def snapshot_locked_295() -> dict[str, str]:
    manifest = json.loads(MANIFEST_292_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 292-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP923_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def run_suite() -> dict:
    pre = snapshot_locked_295()
    rec = run_order7_ladder(max_order=7, per_order_budget=24)
    post = snapshot_locked_295()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.31 run!"

    joint_growth = rec["global_max_base2_exp"] > 3 and rec["global_max_base3_exp"] > 3
    seq_digest = sha256_text("\n".join([
        f"tot:{rec['total_raw']}:{rec['total_pre_pruned']}:{rec['final_classes']}:{rec['global_max_base2_exp']}:{rec['global_max_base3_exp']}",
        *[f"L{lv['order']}:{lv['raw_candidates']}:{lv['pre_pruned']}:{lv['cumulative_classes']}:{lv['max_base2_exp']}:{lv['max_base3_exp']}:{lv['mixed_2_3_novel']}" for lv in rec["levels"]],
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.31",
        "float_free": True,
        "rng_free": True,
        "budget_mode": "3lane_stratified_8_dyadic_8_ternary_8_mixed",
        "locked_files_checked": len(pre),
        "joint_dyadic_ternary_growth": joint_growth,
        "candidate_sequence_sha256": seq_digest,
        **rec,
        "all_ok": (pre == post) and (rec["final_classes"] > 6307),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.31: Order-7 Stratified Ladder N=1..7)")
    print(f"Total pre-pruned: {res['total_pre_pruned']}/{res['total_raw']} (ratio={res['total_pre_prune_ratio']})")
    print(f"Final cumulative classes: {res['final_classes']}")
    print(f"Global max exponents: base2={res['global_max_base2_exp']}, base3={res['global_max_base3_exp']} | joint_growth={res['joint_dyadic_ternary_growth']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw | pre_pruned | prune_ratio | cum_classes | branch_ratio | max_b2 | max_b3 | dyadic | ternary | mixed |")
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for lv in res["levels"]:
        print(
            f"| {lv['order']} | {lv['raw_candidates']} | {lv['pre_pruned']} | {lv['pre_prune_ratio']} "
            f"| {lv['cumulative_classes']} | {lv['branching_ratio']} | {lv['max_base2_exp']} | {lv['max_base3_exp']} "
            f"| {lv['pure_dyadic_novel']} | {lv['pure_ternary_novel']} | {lv['mixed_2_3_novel']} |"
        )
    print()
    print("Top 3 mined rewrite candidates:")
    for item in res["top_mined_rewrites"][:3]:
        print(f"  {' ∘ '.join(item['lhs'])}  ==>  {' ∘ '.join(item['rhs']) or 'id'}  (savings={item['token_savings_score']})")
    print()
    print(f"Protected files (292+WP9.23) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
