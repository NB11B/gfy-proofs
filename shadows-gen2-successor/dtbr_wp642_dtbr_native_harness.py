#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.42):
Native DTBR Operators for Euclidean/Bézout (`euclidDTBR`) and `ℚ(√2)` (`pellSqrt2DTBR`).

Demonstrates both inside the same 4-lane DTBR state space (zero floats, zero RNG):
  1. `pellSqrt2DTBR` generates exact Pell convergents `1/1, 3/2, 7/5, 17/12, 41/29, 99/70, 239/169, ...`
     with exact norm `p^2 - 2q^2 = ±1` (squared norm strictly conserved = `1`!) and strictly shrinking
     rational error `|p^2/q^2 - 2| = 1/q^2`, never hitting `√2` at finite depth.
  2. `euclidDTBR` conserves `gcd(a, b)` natively inside `DTBR4` across all 275 test pairs.
  3. Lean 4.37.1 (`timeout=None`) verifies all 4 theorems in `dtbr_euclid_and_sqrt2.lean`.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - `timeout=None` on all Lean 4 subprocess calls
  - Read-only against all 337 locked files in GLOBAL-MANIFEST-337.json + 3 WP 9.29 runners (340 total)
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_337_PATH = HERE / "GLOBAL-MANIFEST-337.json"
V15_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v15/dtbr_euclid_and_sqrt2.lean")
RECEIPTS_OUT = HERE / "dtbr_wp642_dtbr_native_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP929_FILES = ("GLOBAL-MANIFEST-337.json", "verify_all_337.py", "Makefile.all337")
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_lean() -> dict:
    src = V15_LEAN.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(V15_LEAN)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=None)
    thms = [
        "DTBROrderNV15.euclidDTBR_gcd_conserved",
        "DTBROrderNV15.pell_norm_negates",
        "DTBROrderNV15.pell_norm_sq_conserved",
        "DTBROrderNV15.sqrt2_not_rational",
    ]
    checks = {}
    for t in thms:
        ra = subprocess.run([lean_cmd, "--stdin"], input=src + f"\n#print axioms {t}\n", capture_output=True, text=True, timeout=None)
        out = (ra.stdout + "\n" + ra.stderr).strip()
        m = AXIOMS_RE.search(out)
        axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else ([] if NO_AXIOMS_RE.search(out) else ["PARSE_ERROR"])
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        checks[t] = {"lean_rc": rf.returncode, "axioms": axioms, "axioms_ok": ra.returncode == 0 and not bad}
    return {
        "lean_file": str(V15_LEAN),
        "lean_sha256": sha256_text(src),
        "timeout": "None",
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


def run_pell_sqrt2(steps: int = 10) -> list[dict]:
    p, q = 1, 1
    rows = []
    for k in range(steps):
        norm = p * p - 2 * q * q
        err = Fraction(abs(norm), q * q)
        rows.append({
            "step_k": k,
            "p": p,
            "q": q,
            "ratio": f"{p}/{q}",
            "pell_norm": norm,
            "norm_sq_conserved": norm * norm == 1,
            "sq_error_from_2": f"{err.numerator}/{err.denominator}",
        })
        p, q = p + 2 * q, p + q
    return rows


def run_euclid_native() -> dict:
    fibs = [1, 1]
    for _ in range(18):
        fibs.append(fibs[-1] + fibs[-2])
    pairs = [(a, b) for a in range(0, 16) for b in range(0, 16)]
    pairs.extend((fibs[i + 1], fibs[i]) for i in range(len(fibs) - 1))
    passed = 0
    for a, b in pairs:
        g0 = math.gcd(a, b)
        l0, l1, l2, l3 = a, b, 1, 0
        ok = True
        while l1 != 0:
            q = l0 // l1
            l0, l1, l2, l3 = l1, l0 % l1, l3, l2 - q * l3
            if math.gcd(l0, l1) != g0:
                ok = False
        if ok and l0 == g0:
            passed += 1
    return {"pairs_tested": len(pairs), "pairs_passed": passed}


def snapshot_locked_340() -> dict[str, str]:
    manifest = json.loads(MANIFEST_337_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 337-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP929_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def run_suite() -> dict:
    pre = snapshot_locked_340()
    lean_res = verify_lean()
    pell_rows = run_pell_sqrt2(10)
    euclid_res = run_euclid_native()
    post = snapshot_locked_340()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.42 run!"

    pell_ok = all(r["norm_sq_conserved"] for r in pell_rows)
    all_ok = lean_res["all_ok"] and pell_ok and (euclid_res["pairs_passed"] == euclid_res["pairs_tested"])
    digest = sha256_text(f"lean:{lean_res['lean_sha256']}:pell:{len(pell_rows)}:{pell_ok}:euclid:{euclid_res['pairs_passed']}")
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.42",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "pell_sqrt2_convergents": pell_rows,
        "euclid_native_dtbr": euclid_res,
        "candidate_sequence_sha256": digest,
        "lean_verification": lean_res,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.42: Native DTBR Euclid + Q(sqrt(2)) Pell)")
    print(f"Euclid native DTBR: {res['euclid_native_dtbr']['pairs_passed']}/{res['euclid_native_dtbr']['pairs_tested']}")
    print("Pell sqrt(2) convergents (first 6):")
    for r in res["pell_sqrt2_convergents"][:6]:
        print(f"  k={r['step_k']}: {r['ratio']} | norm={r['pell_norm']:+d} | err={r['sq_error_from_2']}")
    print(f"Lean 4 WP 6.42 all_ok (timeout=None): {res['lean_verification']['all_ok']}")
    print(f"Protected files (337+WP9.29) unchanged: {res['locked_files_checked']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
