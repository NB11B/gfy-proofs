#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.25):
Promoted Braid & Ternary Rewrite Laws (`dtbr_order_n_v3`) Fed Back into the
Deep Recursive Subtree Rewriter (`N in {1..5}`, `per_order_budget = 24`).

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 270 locked files in GLOBAL-MANIFEST-270.json + 3 WP 9.20 runners (273 total)
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess
from typing import Callable

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_270_PATH = HERE / "GLOBAL-MANIFEST-270.json"
RULES_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v3/order5_rewrite_laws.lean")
RECEIPTS_OUT = HERE / "dtbr_wp625_order5_rules_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP920_FILES = ("GLOBAL-MANIFEST-270.json", "verify_all_270.py", "Makefile.all270")
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")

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


def normalize_word_v3(word: Word) -> tuple[Word, int]:
    """Fixpoint recursive subtree rewrite engine with WP 6.25 braid & ternary absorption laws."""
    w = list(word)
    rewrites = 0
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(w):
            # 6-token order-3 cycle rules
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
            # 3-token Coxeter braid rules (WP 6.25)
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
                # WP 6.25: tripleFace23 absorbs any Omega-preserving swap on its RIGHT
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
            i += 1
    return tuple(w), rewrites


def snapshot_locked_273() -> dict[str, str]:
    manifest = json.loads(MANIFEST_270_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 270-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP920_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def verify_rules_lean() -> dict:
    src = RULES_LEAN.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(RULES_LEAN)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
    thms = [
        "DTBROrderNV3.braid_01_12",
        "DTBROrderNV3.braid_12_23",
        "DTBROrderNV3.tripleFace23_absorbs_swap01_w0",
        "DTBROrderNV3.swap01_swap12_swap23_order4",
    ]
    checks = {}
    for t in thms:
        ra = subprocess.run([lean_cmd, "--stdin"], input=src + f"\n#print axioms {t}\n", capture_output=True, text=True, timeout=30)
        out = (ra.stdout + "\n" + ra.stderr).strip()
        m = AXIOMS_RE.search(out)
        axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else ([] if NO_AXIOMS_RE.search(out) else ["PARSE_ERROR"])
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        checks[t] = {"lean_rc": rf.returncode, "axioms": axioms, "axioms_ok": ra.returncode == 0 and not bad}
    return {
        "lean_file": str(RULES_LEAN),
        "lean_sha256": sha256_text(src),
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


@dataclass(frozen=True)
class OpEntry:
    order: int
    tag: str
    expr: str
    word: Word
    fn: OpFn
    sig: tuple[BaryCoord, ...]


def run_rewriter_v3(max_order: int = 5, per_order_budget: int = 24) -> dict:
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
    known_reps: dict[tuple[BaryCoord, ...], OpEntry] = {id_sig: OpEntry(0, "Id", "id", (), op_id, id_sig)}
    seen_norm_words: set[Word] = {()}
    frontier: list[OpEntry] = []
    for name, fn in base_specs:
        sig = make_sig(fn)
        w = (name,)
        e = OpEntry(0, "Base", name, w, fn, sig)
        known_reps[sig] = e
        seen_norm_words.add(w)
        frontier.append(e)

    levels: list[dict] = []
    total_raw = total_pruned = total_eval = 0

    for k in range(1, max_order + 1):
        cands: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))
        lr = lp = lsteps = 0

        def try_admit(tag: str, expr: str, raw_word: Word, mk_fn: Callable[[], OpFn]) -> None:
            nonlocal lr, lp, lsteps
            lr += 1
            nw, rs = normalize_word_v3(raw_word)
            lsteps += rs
            if nw in seen_norm_words:
                lp += 1
                return
            seen_norm_words.add(nw)
            fn = mk_fn()
            cands.append(OpEntry(k, tag, expr, nw, fn, make_sig(fn)))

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
        for c in cands:
            if c.sig in known_reps:
                continue
            known_reps[c.sig] = c
            new_e.append(c)

        new_e.sort(key=lambda e: (min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr))
        frontier.extend(new_e[:per_order_budget])
        total_raw += lr
        total_pruned += lp
        total_eval += len(cands)
        levels.append({
            "order": k,
            "raw_candidates": lr,
            "pre_pruned": lp,
            "pre_prune_ratio": frac_str(Fraction(lp, lr)) if lr else "0/1",
            "rewrite_steps_fired": lsteps,
            "evaluated": len(cands),
            "cumulative_classes": len(known_reps),
        })

    return {
        "total_raw": total_raw,
        "total_pre_pruned": total_pruned,
        "total_evaluated": total_eval,
        "total_pre_prune_ratio": frac_str(Fraction(total_pruned, total_raw)),
        "final_classes": len(known_reps),
        "levels": levels,
    }


def run_suite() -> dict:
    pre = snapshot_locked_273()
    lean_res = verify_rules_lean()
    rec = run_rewriter_v3()
    post = snapshot_locked_273()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.25 run!"

    wp624_pruned = 1393
    all_ok = lean_res["all_ok"] and (rec["total_pre_pruned"] >= wp624_pruned) and (pre == post)
    seq_digest = sha256_text("\n".join([
        f"lean:{lean_res['lean_sha256']}:{lean_res['all_ok']}",
        f"tot:{rec['total_raw']}:{rec['total_pre_pruned']}:{rec['final_classes']}",
        *[f"L{lv['order']}:{lv['raw_candidates']}:{lv['pre_pruned']}:{lv['cumulative_classes']}" for lv in rec["levels"]],
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.25",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "wp624_pre_pruned": wp624_pruned,
        "delta_vs_wp624": rec["total_pre_pruned"] - wp624_pruned,
        "candidate_sequence_sha256": seq_digest,
        "lean_verification": lean_res,
        **rec,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.25: Braid & Ternary Absorption Laws)")
    print(f"Total pre-pruned: {res['total_pre_pruned']}/{res['total_raw']} (ratio={res['total_pre_prune_ratio']}) vs WP 6.24={res['wp624_pre_pruned']} ({res['delta_vs_wp624']:+d})")
    print(f"Final cumulative classes: {res['final_classes']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw | pre_pruned | pre_prune_ratio | evaluated | cumulative_classes |")
    print("|---:|---:|---:|---:|---:|---:|")
    for lv in res["levels"]:
        print(f"| {lv['order']} | {lv['raw_candidates']} | {lv['pre_pruned']} | {lv['pre_prune_ratio']} | {lv['evaluated']} | {lv['cumulative_classes']} |")
    print()
    print(f"Lean 4 braid/ternary laws all_ok: {res['lean_verification']['all_ok']}")
    print(f"Protected files (270+WP9.20) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
