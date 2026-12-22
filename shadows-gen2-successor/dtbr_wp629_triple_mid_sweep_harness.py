#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.29):
Order-N (N in {1..5}) Recursive-Rewriter Sweep with `tripleMid01` Added to Base Catalog.

Compares directly against WP 6.25 (`1,904` classes, `max_b3 = 1`) and WP 6.26 (`max_b2 = 3k`):
  - Adds `tripleMid01` to the base catalog alongside `doubleMid01`, `swap01`, `swap12`, `swap23`, `tripleFace23`.
  - Adds the Lean-verified (WP 6.28) absorption laws:
      * `tripleMid01 ∘ doubleMid01` -> `doubleMid01`
      * `doubleMid01 ∘ tripleMid01` -> `doubleMid01`
  - Tracks per-order `max_base2_exp`, `max_base3_exp`, mixed `2^a * 3^b` class counts,
    pre-evaluation pruning, and cumulative classes.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 285 locked files in GLOBAL-MANIFEST-285.json + 3 WP 9.22 runners (288 total)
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
MANIFEST_285_PATH = HERE / "GLOBAL-MANIFEST-285.json"
V5_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v5/triple_mid_omega_and_comm.lean")
RECEIPTS_OUT = HERE / "dtbr_wp629_triple_mid_sweep_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP922_FILES = ("GLOBAL-MANIFEST-285.json", "verify_all_285.py", "Makefile.all285")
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


def factor_2_3(n: int) -> tuple[int, int, int]:
    """Return (a, b, rem) such that n = 2^a * 3^b * rem with gcd(rem, 6) = 1."""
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
    """Fixpoint recursive subtree rewrite engine with WP 6.25 + WP 6.28 verified laws."""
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
                # WP 6.28 verified absorption laws: tripleMid01 & doubleMid01 on same pair (0,1)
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


def snapshot_locked_288() -> dict[str, str]:
    manifest = json.loads(MANIFEST_285_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 285-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP922_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def verify_v5_lean() -> dict:
    src = V5_LEAN.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(V5_LEAN)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
    thms = [
        "DTBROrderNV5.tripleMid01_omega_conserved",
        "DTBROrderNV5.tripleMid01_doubleMid01_absorb_commute",
        "DTBROrderNV5.tripleMid01_swap12_do_not_commute_at_e1",
        "DTBROrderNV5.double_after_swap12_after_triple_mixed_denom_6",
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
        "lean_file": str(V5_LEAN),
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


def run_sweep_with_triple_mid(max_order: int = 5, per_order_budget: int = 24) -> dict:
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
    global_max_b2 = 0
    global_max_b3 = 0

    for k in range(1, max_order + 1):
        cands: list[OpEntry] = []
        pool = sorted(frontier, key=lambda e: (e.order, e.tag, e.expr))
        lr = lp = lsteps = 0

        def try_admit(tag: str, expr: str, raw_word: Word, mk_fn: Callable[[], OpFn]) -> None:
            nonlocal lr, lp, lsteps
            lr += 1
            nw, rs = normalize_word_v5(raw_word)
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
        pure_dyadic = 0
        pure_ternary = 0
        mixed_2_3 = 0
        level_max_b2 = 0
        level_max_b3 = 0
        for c in cands:
            if c.sig in known_reps:
                continue
            known_reps[c.sig] = c
            new_e.append(c)
            a_exp, b_exp = sig_exps(c.sig)
            if a_exp > level_max_b2:
                level_max_b2 = a_exp
            if b_exp > level_max_b3:
                level_max_b3 = b_exp
            if a_exp > global_max_b2:
                global_max_b2 = a_exp
            if b_exp > global_max_b3:
                global_max_b3 = b_exp
            if b_exp == 0:
                pure_dyadic += 1
            elif a_exp == 0:
                pure_ternary += 1
            else:
                mixed_2_3 += 1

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
            "novel_classes": len(new_e),
            "cumulative_classes": len(known_reps),
            "max_base2_exp": level_max_b2,
            "max_base3_exp": level_max_b3,
            "pure_dyadic_novel": pure_dyadic,
            "pure_ternary_novel": pure_ternary,
            "mixed_2_3_novel": mixed_2_3,
        })

    return {
        "total_raw": total_raw,
        "total_pre_pruned": total_pruned,
        "total_evaluated": total_eval,
        "total_pre_prune_ratio": frac_str(Fraction(total_pruned, total_raw)),
        "final_classes": len(known_reps),
        "global_max_base2_exp": global_max_b2,
        "global_max_base3_exp": global_max_b3,
        "levels": levels,
    }


def run_suite() -> dict:
    pre = snapshot_locked_288()
    lean_res = verify_v5_lean()
    rec = run_sweep_with_triple_mid()
    post = snapshot_locked_288()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.29 run!"

    wp625_classes = 1904
    broke_3_ceiling = rec["global_max_base3_exp"] >= 2
    all_ok = lean_res["all_ok"] and broke_3_ceiling and (pre == post)
    seq_digest = sha256_text("\n".join([
        f"lean:{lean_res['lean_sha256']}:{lean_res['all_ok']}",
        f"tot:{rec['total_raw']}:{rec['total_pre_pruned']}:{rec['final_classes']}:{rec['global_max_base2_exp']}:{rec['global_max_base3_exp']}",
        *[f"L{lv['order']}:{lv['raw_candidates']}:{lv['pre_pruned']}:{lv['cumulative_classes']}:{lv['max_base2_exp']}:{lv['max_base3_exp']}:{lv['mixed_2_3_novel']}" for lv in rec["levels"]],
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.29",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "wp625_baseline_classes": wp625_classes,
        "delta_classes_vs_wp625": rec["final_classes"] - wp625_classes,
        "broke_3_power_1_ceiling_in_sweep": broke_3_ceiling,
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

    print("SHADOWS-SPACE-001 (Work Package 6.29: Order-N Sweep with tripleMid01)")
    print(f"Total pre-pruned: {res['total_pre_pruned']}/{res['total_raw']} (ratio={res['total_pre_prune_ratio']})")
    print(f"Final classes: {res['final_classes']} vs WP 6.25={res['wp625_baseline_classes']} ({res['delta_classes_vs_wp625']:+d})")
    print(f"Global max exponents: base2={res['global_max_base2_exp']}, base3={res['global_max_base3_exp']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| order | raw | pre_pruned | cum_classes | max_b2 | max_b3 | dyadic | ternary | mixed_2_3 |")
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for lv in res["levels"]:
        print(
            f"| {lv['order']} | {lv['raw_candidates']} | {lv['pre_pruned']} | {lv['cumulative_classes']} "
            f"| {lv['max_base2_exp']} | {lv['max_base3_exp']} | {lv['pure_dyadic_novel']} | {lv['pure_ternary_novel']} | {lv['mixed_2_3_novel']} |"
        )
    print()
    print(f"Lean 4 WP 6.28 all_ok: {res['lean_verification']['all_ok']}")
    print(f"Protected files (285+WP9.22) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
