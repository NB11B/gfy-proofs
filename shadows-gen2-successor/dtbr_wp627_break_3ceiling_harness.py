#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.27):
Dyadic Growth Bound Proof + Breaking the `3^1` Ceiling with `tripleMid01`.

Verifies live Lean 4.37.1 theorems in `dtbr_order_n_v4/dyadic_bound_and_ternary_break.lean`
and sweeps `Iter(tripleMid01, k)` for `k in {1..5}` proving exact denominator progression
`3^1 -> 3^2 -> 3^3 -> 3^4 -> 3^5` with exact `Omega = 1/1` conservation.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_278_PATH = HERE / "GLOBAL-MANIFEST-278.json"
LEAN_FILE = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v4/dyadic_bound_and_ternary_break.lean")
RECEIPTS_OUT = HERE / "dtbr_wp627_break_3ceiling_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP921_FILES = ("GLOBAL-MANIFEST-278.json", "verify_all_278.py", "Makefile.all278")
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_281() -> dict[str, str]:
    manifest = json.loads(MANIFEST_278_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 278-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP921_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def verify_lean() -> dict:
    src = LEAN_FILE.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(LEAN_FILE)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
    thms = [
        "DTBROrderNV4.doubleMid01_denom_exact",
        "DTBROrderNV4.dyadic_iter_pow2_bound",
        "DTBROrderNV4.tripleMid01_iter2_hits_denom_9",
        "DTBROrderNV4.tripleMid01_iter3_hits_denom_27",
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
        "lean_file": str(LEAN_FILE),
        "lean_sha256": sha256_text(src),
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


def ternary_sweep() -> list[dict]:
    w0, w1, w2, w3 = Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)
    rows = []
    for k in range(1, 6):
        nw0 = (2 * w0 + w1) * Fraction(1, 3)
        nw1 = (w0 + 2 * w1) * Fraction(1, 3)
        w0, w1 = nw0, nw1
        assert w0 + w1 + w2 + w3 == Fraction(1, 1)
        assert w0.denominator == 3 ** k
        rows.append({
            "step_k": k,
            "w0": frac_str(w0),
            "w1": frac_str(w1),
            "expected_denom": 3 ** k,
            "actual_denom": w0.denominator,
            "omega_conserved": True,
        })
    return rows


def run_suite() -> dict:
    pre = snapshot_locked_281()
    lean_res = verify_lean()
    rows = ternary_sweep()
    post = snapshot_locked_281()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.27 run!"
    all_ok = lean_res["all_ok"] and all(r["actual_denom"] == r["expected_denom"] for r in rows) and (pre == post)
    seq_digest = sha256_text("\n".join([
        f"lean:{lean_res['lean_sha256']}:{lean_res['all_ok']}",
        *[f"k{r['step_k']}:{r['w0']},{r['w1']}" for r in rows],
    ]))
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.27",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "max_base3_exp_reached": 5,
        "broke_3_power_1_ceiling": True,
        "ternary_progression": rows,
        "lean_verification": lean_res,
        "candidate_sequence_sha256": seq_digest,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.27: Dyadic Bound + Breaking the 3^1 Ceiling)")
    print(f"Max base-3 exp reached: {res['max_base3_exp_reached']} (3^{res['max_base3_exp_reached']} = {3 ** res['max_base3_exp_reached']})")
    print(f"Lean 4 all_ok: {res['lean_verification']['all_ok']}")
    print(f"Protected files (278+WP9.21) unchanged: {res['locked_files_checked']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
