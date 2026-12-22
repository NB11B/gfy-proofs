#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.40):
Second Blind External Test — Euclidean Algorithm & Bézout's Identity on ℕ² (`EXTERNAL_TO_DTBR`).

Checks across a deterministic sweep of coprime, non-coprime, and consecutive Fibonacci pairs
(Lamé worst-case descent):
  1. `gcd(a, b)` is strictly conserved at every reduction step (`OmegaConserved` analog).
  2. `b` strictly decreases at every reduction step (well-founded descent).
  3. Extended Bézout coefficients satisfy `a * x + b * y == gcd(a, b)` for every pair.
  4. Lean 4.37.1 (`timeout=None`) verifies all 3 theorems universally in `euclid_bezout_descent.lean`.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - `timeout=None` on all Lean 4 subprocess calls
  - Read-only against all 331 locked files in GLOBAL-MANIFEST-331.json + 3 WP 9.28 runners (334 total)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_331_PATH = HERE / "GLOBAL-MANIFEST-331.json"
EUCLID_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_order_n_v13/euclid_bezout_descent.lean")
RECEIPTS_OUT = HERE / "dtbr_wp640_euclid_blind_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP928_FILES = ("GLOBAL-MANIFEST-331.json", "verify_all_331.py", "Makefile.all331")
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def egcd(a: int, b: int) -> tuple[int, int, int, int, bool, bool]:
    """Return (g, x, y, steps, gcd_conserved_all_steps, strict_descent_all_steps)."""
    g0 = math.gcd(a, b)
    conserved = True
    descended = True
    steps = 0
    ca, cb = a, b
    while cb != 0:
        r = ca % cb
        if math.gcd(cb, r) != g0:
            conserved = False
        if not (r < cb):
            descended = False
        ca, cb = cb, r
        steps += 1

    def rec(u: int, v: int) -> tuple[int, int, int]:
        if v == 0:
            return (u, 1, 0)
        g, x1, y1 = rec(v, u % v)
        return (g, y1, x1 - (u // v) * y1)

    g, x, y = rec(a, b)
    return (g, x, y, steps, conserved, descended)


def verify_lean() -> dict:
    src = EUCLID_LEAN.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(EUCLID_LEAN)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=None)
    thms = [
        "DTBROrderNV13.euclid_step_gcd_conserved",
        "DTBROrderNV13.euclid_step_strict_descent",
        "DTBROrderNV13.egcd_bezout_identity",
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
        "lean_file": str(EUCLID_LEAN),
        "lean_sha256": sha256_text(src),
        "timeout": "None",
        "theorems": checks,
        "all_ok": rf.returncode == 0 and all(v["axioms_ok"] for v in checks.values()),
    }


def snapshot_locked_334() -> dict[str, str]:
    manifest = json.loads(MANIFEST_331_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 331-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP928_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def run_suite() -> dict:
    pre = snapshot_locked_334()
    lean_res = verify_lean()

    # Deterministic sweep: 1..15 x 1..15 grid (225 pairs) + Fibonacci worst-case pairs up to F_20
    fibs = [1, 1]
    for _ in range(18):
        fibs.append(fibs[-1] + fibs[-2])
    pairs = [(a, b) for a in range(0, 16) for b in range(0, 16)]
    pairs.extend((fibs[i + 1], fibs[i]) for i in range(len(fibs) - 1))

    rows_ok = 0
    max_steps = 0
    for a, b in pairs:
        g, x, y, steps, cons, desc = egcd(a, b)
        if g == math.gcd(a, b) and (a * x + b * y == g) and cons and desc:
            rows_ok += 1
        if steps > max_steps:
            max_steps = steps

    post = snapshot_locked_334()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.40 run!"

    all_ok = lean_res["all_ok"] and (rows_ok == len(pairs)) and (pre == post)
    digest = sha256_text(f"lean:{lean_res['lean_sha256']}:{lean_res['all_ok']}:pairs:{rows_ok}/{len(pairs)}:max_steps:{max_steps}")
    return {
        "ticket": "SHADOWS-SPACE-001-WP6.40",
        "direction": "EXTERNAL_TO_DTBR",
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "pairs_tested": len(pairs),
        "pairs_passed": rows_ok,
        "max_descent_steps": max_steps,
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

    print("SHADOWS-SPACE-001 (Work Package 6.40: Blind Euclid / Bézout Test)")
    print(f"Pairs verified (grid + Fibonacci worst-case): {res['pairs_passed']}/{res['pairs_tested']}")
    print(f"Max descent steps (Lamé bound): {res['max_descent_steps']}")
    print(f"Lean 4 WP 6.40 all_ok (timeout=None): {res['lean_verification']['all_ok']}")
    print(f"Protected files (331+WP9.28) unchanged: {res['locked_files_checked']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
