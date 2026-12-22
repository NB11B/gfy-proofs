#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.30):
Falsification Check for `max_b2 = 3` (Target-Scoring Ablation) + Lean 4 `3^k` Bound (`dtbr_order_n_v6`).

Compares 3 deterministic budget-selection arms over the exact same WP 6.29 base catalog
(`doubleMid01`, `swap01`, `swap12`, `swap23`, `tripleFace23`, `tripleMid01`), `N in {1..5}`,
`per_order_budget = 24`:
  1. `arm_thirds`:     lowest `d1` to `TARGET_THIRDS_23 = (2/3, 1/3, 0, 0)` (reproduces WP 6.29)
  2. `arm_dyadic`:     lowest `d1` to `TARGET_DYADIC    = (1/2, 1/2, 0, 0)`
  3. `arm_stratified`: 12 lowest `d1` to `TARGET_DYADIC` + 12 lowest `d1` to `TARGET_THIRDS_23`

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
import re
import subprocess
from typing import Callable

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_292_PATH = HERE / "GLOBAL-MANIFEST-292.json"
V6_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v6/ternary_iter_bound.lean")
RECEIPTS_OUT = HERE / "dtbr_wp630_target_ablation_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP923_FILES = ("GLOBAL-MANIFEST-292.json", "verify_all_292.py", "Makefile.all292")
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


def select_budget(new_e: list[OpEntry], arm: str, budget: int) -> list[OpEntry]:
    if arm == "arm_thirds":
        ranked = sorted(new_e, key=lambda e: (min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr))
        return ranked[:budget]
    if arm == "arm_dyadic":
        ranked = sorted(new_e, key=lambda e: (min(l1_dist(p, TARGET_DYADIC) for p in e.sig), e.tag, e.expr))
        return ranked[:budget]
    if arm == "arm_stratified":
        half = budget // 2
        by_d = sorted(new_e, key=lambda e: (min(l1_dist(p, TARGET_DYADIC) for p in e.sig), e.tag, e.expr))
        by_t = sorted(new_e, key=lambda e: (min(l1_dist(p, TARGET_THIRDS_23) for p in e.sig), e.tag, e.expr))
        picked: list[OpEntry] = []
        seen: set[tuple[BaryCoord, ...]] = set()
        for e in by_d:
            if len(picked) >= half:
                break
            if e.sig not in seen:
                picked.append(e)
                seen.add(e.sig)
        for e in by_t:
            if len(picked) >= budget:
                break
            if e.sig not in seen:
                picked.append(e)
                seen.add(e.sig)
        for e in by_d:
            if len(picked) >= budget:
                break
            if e.sig not in seen:
                picked.append(e)
                seen.add(e.sig)
        return picked
    raise ValueError(f"Unknown arm: {arm}")


def run_arm(arm: str, max_order: int = 5, per_order_budget: int = 24) -> dict:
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
    total_raw = total_pruned = 0
    global_max_b2 = global_max_b3 = 0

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
        pure_dyadic = pure_ternary = mixed_2_3 = 0
        lm2 = lm3 = 0
        for c in cands:
            if c.sig in known_reps:
                continue
            known_reps[c.sig] = c
            new_e.append(c)
            a_exp, b_exp = sig_exps(c.sig)
            if a_exp > lm2:
                lm2 = a_exp
            if b_exp > lm3:
                lm3 = b_exp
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

        frontier.extend(select_budget(new_e, arm, per_order_budget))
        total_raw += lr
        total_pruned += lp
        levels.append({
            "order": k,
            "raw_candidates": lr,
            "pre_pruned": lp,
            "cumulative_classes": len(known_reps),
            "max_base2_exp": lm2,
            "max_base3_exp": lm3,
            "pure_dyadic_novel": pure_dyadic,
            "pure_ternary_novel": pure_ternary,
            "mixed_2_3_novel": mixed_2_3,
        })

    return {
        "arm": arm,
        "total_raw": total_raw,
        "total_pre_pruned": total_pruned,
        "total_pre_prune_ratio": frac_str(Fraction(total_pruned, total_raw)),
        "final_classes": len(known_reps),
        "global_max_base2_exp": global_max_b2,
        "global_max_base3_exp": global_max_b3,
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


def verify_v6_lean() -> dict:
    src = V6_LEAN.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(V6_LEAN)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=90)
    thms = [
        "DTBROrderNV6.tripleMid01_denom_exact",
        "DTBROrderNV6.ternary_iter_pow3_bound",
        "DTBROrderNV6.dyadic_iter_pow2_bound",
        "DTBROrderNV6.mixed_iter_2_3_bound",
    ]
    checks = {}
    for t in thms:
        ra = subprocess.run([lean_cmd, "--stdin"], input=src + f"\n#print axioms {t}\n", capture_output=True, text=True, timeout=90)
        out = (ra.stdout + "\n" + ra.stderr).strip()
        m = AXIOMS_RE.search(out)
        axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else ([] if NO_AXIOMS_RE.search(out) else ["PARSE_ERROR"])
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        checks[t] = {"lean_rc": rf.returncode, "axioms": axioms, "axioms_ok": ra.returncode == 0 and not bad}
    return {
        "lean_file": str(V6_LEAN),
        "lean_sha256": sha256_text(src),
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


def run_suite() -> dict:
    pre = snapshot_locked_295()
    lean_res = verify_v6_lean()
    arms = [run_arm(a) for a in ("arm_thirds", "arm_dyadic", "arm_stratified")]
    post = snapshot_locked_295()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.30 run!"

    repro_wp629 = (
        arms[0]["final_classes"] == 6307
        and arms[0]["global_max_base2_exp"] == 3
        and arms[0]["global_max_base3_exp"] == 15
    )
    joint_growth = any(
        a["global_max_base2_exp"] > 3 and a["global_max_base3_exp"] > 1
        for a in arms[1:]
    )
    all_ok = lean_res["all_ok"] and repro_wp629 and (pre == post)
    seq_digest = sha256_text("\n".join([
        f"lean:{lean_res['lean_sha256']}:{lean_res['all_ok']}",
        *[f"{a['arm']}:{a['final_classes']}:{a['global_max_base2_exp']}:{a['global_max_base3_exp']}:{a['total_pre_pruned']}" for a in arms],
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.30",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "reproduces_wp629_arm_thirds": repro_wp629,
        "max_b2_was_budget_artifact": joint_growth,
        "candidate_sequence_sha256": seq_digest,
        "lean_verification": lean_res,
        "arms": arms,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.30: Target-Scoring Ablation + 3^k Lean Bound)")
    print(f"Reproduces WP 6.29 (arm_thirds): {res['reproduces_wp629_arm_thirds']}")
    print(f"max_b2=3 was budget-selection artifact: {res['max_b2_was_budget_artifact']}")
    print(f"Lean 4 WP 6.30 all_ok: {res['lean_verification']['all_ok']}")
    print(f"Protected files (292+WP9.23) unchanged: {res['locked_files_checked']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| arm | pre_pruned/raw | final_classes | max_b2 | max_b3 | L5_dyadic | L5_ternary | L5_mixed |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for a in res["arms"]:
        l5 = a["levels"][-1]
        print(
            f"| {a['arm']} | {a['total_pre_pruned']}/{a['total_raw']} | {a['final_classes']} "
            f"| {a['global_max_base2_exp']} | {a['global_max_base3_exp']} "
            f"| {l5['pure_dyadic_novel']} | {l5['pure_ternary_novel']} | {l5['mixed_2_3_novel']} |"
        )
    print()
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
