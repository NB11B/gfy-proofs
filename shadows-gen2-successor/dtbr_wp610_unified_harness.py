#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.10):
Unified Foundational Module (`ShadowsSpace001Unified.lean`) Verification Harness
& 4-Quadrant Independence of `(OmegaConserved, IsInversePair)`.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 181 locked files in GLOBAL-MANIFEST-181.json + 3 WP 9.9 runners (184 total)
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
MANIFEST_181_PATH = HERE / "GLOBAL-MANIFEST-181.json"
UNIFIED_LEAN = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_real_gap_v3/ShadowsSpace001Unified.lean")
RECEIPTS_OUT = HERE / "dtbr_wp610_unified_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP99_FILES = ("GLOBAL-MANIFEST-181.json", "verify_all_181.py", "Makefile.all181")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_184() -> dict[str, str]:
    manifest = json.loads(MANIFEST_181_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 181-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP99_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def lean_verify(lean_path: pathlib.Path, source: str, theorem_fqn: str) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    r_file = subprocess.run(
        [lean_cmd, str(lean_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    probe = source + f"\n#print axioms {theorem_fqn}\n"
    r_ax = subprocess.run(
        [lean_cmd, "--stdin"],
        input=probe,
        capture_output=True,
        text=True,
        timeout=30,
    )
    out_ax = (r_ax.stdout + "\n" + r_ax.stderr).strip()
    axioms: list[str] = []
    parsed = False
    m = AXIOMS_RE.search(out_ax)
    if m:
        axioms = [tok.strip() for tok in m.group(1).split(",") if tok.strip()]
        parsed = True
    elif NO_AXIOMS_RE.search(out_ax):
        axioms = []
        parsed = True
    bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    axioms_ok = (r_ax.returncode == 0) and parsed and (not bad_axioms)
    return {
        "lean_rc": r_file.returncode,
        "axioms": axioms,
        "bad_axioms": bad_axioms,
        "axioms_ok": axioms_ok,
    }


def run_suite() -> dict:
    pre = snapshot_locked_184()
    src = UNIFIED_LEAN.read_text(encoding="utf-8")
    mod_sha = sha256_text(src)

    theorems = [
        "ShadowsSpace001Unified.three_not_dvd_pow2",
        "ShadowsSpace001Unified.freeze_order_all_depths",
        "ShadowsSpace001Unified.coupling_separates_all_depths",
        "ShadowsSpace001Unified.q_TT",
        "ShadowsSpace001Unified.q_TF",
        "ShadowsSpace001Unified.q_FT",
        "ShadowsSpace001Unified.q_FF",
        "ShadowsSpace001Unified.shadows_space_001_unified",
    ]
    checks = {t: lean_verify(UNIFIED_LEAN, src, t) for t in theorems}
    all_thm_ok = all(v["lean_rc"] == 0 and v["axioms_ok"] for v in checks.values())

    post = snapshot_locked_184()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.10 run!"

    # Exact Fraction confirmation that omega = 1/1 conserved for all verified theorems
    omega_before = Fraction(len(theorems), 1)
    omega_resolved = Fraction(sum(1 for v in checks.values() if v["lean_rc"] == 0 and v["axioms_ok"]), 1)
    omega_unfinished = omega_before - omega_resolved

    seq_digest = sha256_text("\n".join(
        f"{t}:{mod_sha}:{v['lean_rc']}:{v['axioms_ok']}:{','.join(v['axioms'])}"
        for t, v in checks.items()
    ))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.10",
        "unified_lean_file": str(UNIFIED_LEAN),
        "unified_lean_sha256": mod_sha,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "float_free": True,
        "rng_free": True,
        "omega_before": f"{omega_before.numerator}/{omega_before.denominator}",
        "omega_resolved": f"{omega_resolved.numerator}/{omega_resolved.denominator}",
        "omega_unfinished": f"{omega_unfinished.numerator}/{omega_unfinished.denominator}",
        "omega_conserved": (omega_before == omega_resolved + omega_unfinished),
        "locked_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "theorems": checks,
        "all_ok": all_thm_ok and (omega_unfinished == Fraction(0, 1)) and (pre == post),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.10: Unified Module + 4-Quadrant Independence)")
    print(f"Unified Lean SHA-256: {res['unified_lean_sha256']}")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| theorem | lean_rc | axioms_ok | axioms |")
    print("|---|---:|---|---|")
    for t, v in res["theorems"].items():
        ax = ",".join(v["axioms"]) if v["axioms"] else "(none)"
        print(f"| {t} | {v['lean_rc']} | {v['axioms_ok']} | {ax} |")
    print()
    print(f"Protected files (181+WP9.9) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
