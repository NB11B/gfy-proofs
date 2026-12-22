#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.39):
Constraints A, B, C Unified Verification Harness:
  - Constraint A: Lean 4 Cauchy contraction + `3 ∤ 2^k` + negative control (`∀ k, 3 ∣ 2^k` rejected!)
  - Constraint B: Validates explicit 3-way UNFINISHED taxonomy JSON
  - Constraint C: Two-way BLIND encoding of Dihedral group `D_4` (ONLY generators `r`, `s`, zero hints!)
      * Autonomously closes group under composition -> discovers exact cardinality `|D_4| = 8`
      * Autonomously discovers defining relations `r^4 = id`, `s^2 = id`, `r ∘ s ∘ r = s`
      * Verifies all 4 Lean 4 theorems in `dihedral_d4_verified.lean` (`timeout=None`)

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - `timeout=None` on all Lean 4 subprocess calls
  - Read-only against all 320 locked files in GLOBAL-MANIFEST-320.json + 3 WP 9.27 runners (323 total)
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_320_PATH = HERE / "GLOBAL-MANIFEST-320.json"
CAUCHY_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v12/cauchy_contraction_bracket.lean")
D4_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v12/dihedral_d4_verified.lean")
TAXONOMY_JSON = HERE / "dtbr_unfinished_taxonomy_wp638.json"
RECEIPTS_OUT = HERE / "dtbr_wp639_constraints_abc_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP927_FILES = ("GLOBAL-MANIFEST-320.json", "verify_all_320.py", "Makefile.all320")
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")

BaryCoord = tuple[Fraction, Fraction, Fraction, Fraction]
PROBES: tuple[BaryCoord, ...] = (
    (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
    (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)),
    (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)),
    (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)),
    (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)),
)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_lean_file(path: pathlib.Path, thms: list[str]) -> dict:
    src = path.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(path)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=None)
    checks = {}
    for t in thms:
        ra = subprocess.run([lean_cmd, "--stdin"], input=src + f"\n#print axioms {t}\n", capture_output=True, text=True, timeout=None)
        out = (ra.stdout + "\n" + ra.stderr).strip()
        m = AXIOMS_RE.search(out)
        axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else ([] if NO_AXIOMS_RE.search(out) else ["PARSE_ERROR"])
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        checks[t] = {"lean_rc": rf.returncode, "axioms": axioms, "axioms_ok": ra.returncode == 0 and not bad}
    return {
        "lean_file": str(path),
        "lean_sha256": sha256_text(src),
        "timeout": "None",
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


def verify_negative_control_3_dvd_pow2() -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    bad_src = "theorem bad_three_dvd_pow2 : ∀ k : Nat, 3 ∣ 2 ^ k := by intro k; decide\n"
    r = subprocess.run([lean_cmd, "--stdin"], input=bad_src, capture_output=True, text=True, timeout=None)
    return {"lean_rc": r.returncode, "rejected_as_expected": r.returncode != 0}


def blind_discover_d4() -> dict:
    """Blindly encode ONLY the 2 generators r (90° rotation) and s (reflection) on Δ³_ℚ."""
    def gen_r(v: BaryCoord) -> BaryCoord:
        return (v[3], v[0], v[1], v[2])

    def gen_s(v: BaryCoord) -> BaryCoord:
        return (v[0], v[3], v[2], v[1])

    def gen_id(v: BaryCoord) -> BaryCoord:
        return v

    def sig(fn) -> tuple[BaryCoord, ...]:
        return tuple(fn(p) for p in PROBES)

    gens = (("r", gen_r), ("s", gen_s))
    id_s = sig(gen_id)
    seen: dict[tuple[BaryCoord, ...], tuple[str, ...]] = {id_s: ()}
    fns = {id_s: gen_id}
    q: deque[tuple[BaryCoord, ...]] = deque([id_s])
    discovered_relations: list[dict] = []

    while q:
        cur_s = q.popleft()
        cur_w = seen[cur_s]
        cur_f = fns[cur_s]
        for gn, gf in gens:
            nf = lambda x, a=gf, b=cur_f: a(b(x))
            ns = sig(nf)
            nw = (gn,) + cur_w
            if ns not in seen:
                seen[ns] = nw
                fns[ns] = nf
                q.append(ns)
            elif len(nw) <= 4 and len(seen[ns]) < len(nw):
                discovered_relations.append({"lhs": list(nw), "rhs": list(seen[ns])})

    rel_set = {(tuple(r["lhs"]), tuple(r["rhs"])) for r in discovered_relations}
    found_r4 = (("r", "r", "r", "r"), ()) in rel_set
    found_s2 = (("s", "s"), ()) in rel_set
    found_rsr_s = (("r", "s", "r"), ("s",)) in rel_set
    return {
        "order_discovered": len(seen),
        "exact_d4_order_8": len(seen) == 8,
        "found_r4_eq_id": found_r4,
        "found_s2_eq_id": found_s2,
        "found_rsr_eq_s": found_rsr_s,
        "elements": [list(w) for w in sorted(seen.values(), key=lambda x: (len(x), x))],
        "relations": discovered_relations,
    }


def snapshot_locked_323() -> dict[str, str]:
    manifest = json.loads(MANIFEST_320_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 320-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP927_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def run_suite() -> dict:
    pre = snapshot_locked_323()
    cauchy_lean = verify_lean_file(CAUCHY_LEAN, [
        "DTBROrderNV12.bracketWidth_strict_mono",
        "DTBROrderNV12.three_not_dvd_pow2_all_k",
        "DTBROrderNV12.mixMid01_diff_contraction_factor",
        "DTBROrderNV12.double_diff_zero_in_1_step",
    ])
    neg_ctrl = verify_negative_control_3_dvd_pow2()
    tax = json.loads(TAXONOMY_JSON.read_text(encoding="utf-8"))
    tax_ok = set(tax.get("status_enum", [])) == {
        "ADMITTED", "REJECTED", "ARITHMETIC_OBSTRUCTION", "MATHLIB_BOUNDARY", "UNDECIDED_BUDGET"
    } and len(tax.get("classifications", [])) == 3
    d4_blind = blind_discover_d4()
    d4_lean = verify_lean_file(D4_LEAN, [
        "DTBROrderNV12D4.d4_r4_eq_id",
        "DTBROrderNV12D4.d4_s2_eq_id",
        "DTBROrderNV12D4.d4_rsr_eq_s",
        "DTBROrderNV12D4.d4_8_elements_pairwise_distinct",
    ])
    post = snapshot_locked_323()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.39 run!"

    all_ok = (
        cauchy_lean["all_ok"]
        and neg_ctrl["rejected_as_expected"]
        and tax_ok
        and d4_blind["exact_d4_order_8"]
        and d4_blind["found_r4_eq_id"]
        and d4_blind["found_s2_eq_id"]
        and d4_blind["found_rsr_eq_s"]
        and d4_lean["all_ok"]
        and (pre == post)
    )
    digest = sha256_text("\n".join([
        f"cauchy:{cauchy_lean['lean_sha256']}:{cauchy_lean['all_ok']}",
        f"neg:{neg_ctrl['rejected_as_expected']}",
        f"tax:{tax_ok}",
        f"d4:{d4_blind['order_discovered']}:{d4_blind['found_r4_eq_id']}:{d4_blind['found_s2_eq_id']}:{d4_blind['found_rsr_eq_s']}:{d4_lean['all_ok']}",
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.39",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "constraint_a_cauchy_lean": cauchy_lean,
        "constraint_a_negative_control": neg_ctrl,
        "constraint_b_taxonomy_ok": tax_ok,
        "constraint_c_d4_blind_discovery": d4_blind,
        "constraint_c_d4_lean": d4_lean,
        "candidate_sequence_sha256": digest,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (WP 6.38 + WP 6.39: Constraints A, B, C)")
    print(f"Constraint A (Cauchy bracket Lean, timeout=None): {res['constraint_a_cauchy_lean']['all_ok']} | neg_ctrl_rejected={res['constraint_a_negative_control']['rejected_as_expected']}")
    print(f"Constraint B (3-way UNFINISHED taxonomy): {res['constraint_b_taxonomy_ok']}")
    d4 = res["constraint_c_d4_blind_discovery"]
    print(f"Constraint C (Blind D_4): order={d4['order_discovered']} r^4=id:{d4['found_r4_eq_id']} s^2=id:{d4['found_s2_eq_id']} rsr=s:{d4['found_rsr_eq_s']} | Lean={res['constraint_c_d4_lean']['all_ok']}")
    print(f"Protected files (320+WP9.27) unchanged: {res['locked_files_checked']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
