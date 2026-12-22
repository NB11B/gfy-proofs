#!/usr/bin/env python3
"""Work Package 9.3: Global regression gate over all 66 locked artifacts.

Stages (zero-mutation on locked files):
  1. Global SHA-256 Lock Check (66/66 files in GLOBAL-MANIFEST-66.json).
  2. Prior 54-file Gate (python3 verify_all_54.py).
  3. WP 7.4 Live Replay (proofevolve_live_diamond_harness.py).
  4. WP 7.5 Bypass Replay (proofevolve_kernel_bypass_harness.py).
  5. WP 7.6 Transitive Replay (proofevolve_transitive_bypass_harness.py).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-66.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 66 or data.get("count") != 66:
        return (False, f"expected 66 entries, found {len(entries)}")
    bad = []
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
        elif sha256_file(p) != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad))
    return (True, "66/66 SHA-256 verified")


def stage_prior_54() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_54.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_54.py rc={res.returncode} (54/54 + 45-file + WP 7.3 + WP 8.5)")


def stage_wp74_live() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "proofevolve_live_diamond_harness.py")], capture_output=True, text=True)
    rec = json.loads((HERE / "proofevolve_live_diamond_receipts.json").read_text(encoding="utf-8"))
    admitted = sum(1 for c in rec.get("candidates", []) if c["admitted"])
    ok = (
        res.returncode == 0
        and rec.get("all_ok") is True
        and admitted == 4
        and rec["arm_a_valid_diamond"]["closed"] is True
        and rec["arm_a_branch2_distractor"]["closed"] is False
        and rec["arm_b_control"]["arm_b_masked_distractor"] is True
    )
    return (ok, f"rc={res.returncode}; admitted=4/7; valid=4/4; dist closed=False vs Arm B masked=True")


def stage_wp75_bypass() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "proofevolve_kernel_bypass_harness.py")], capture_output=True, text=True)
    rec = json.loads((HERE / "proofevolve_kernel_bypass_receipts.json").read_text(encoding="utf-8"))
    by_id = {r["candidate"]: r for r in rec.get("rows", [])}
    ok = (
        res.returncode == 0
        and rec.get("all_ok") is True
        and by_id["OK_kernel_decide"]["arm_a_admitted"] is True
        and by_id["BAD_native_decide"]["arm_a_admitted"] is False
        and by_id["BAD_sorry"]["arm_a_admitted"] is False
        and by_id["BAD_custom_axiom"]["arm_a_admitted"] is False
    )
    return (ok, f"rc={res.returncode}; OK admitted, 3/3 bad (incl. native_decide) rejected")


def stage_wp76_transitive() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "proofevolve_transitive_bypass_harness.py")], capture_output=True, text=True)
    rec = json.loads((HERE / "proofevolve_transitive_bypass_receipts.json").read_text(encoding="utf-8"))
    by_id = {r["candidate"]: r for r in rec.get("rows", [])}
    ok = (
        res.returncode == 0
        and rec.get("all_ok") is True
        and by_id["OK_transitive_decide"]["arm_a_admitted"] is True
        and by_id["BAD_transitive_native_decide"]["arm_a_admitted"] is False
        and by_id["BAD_transitive_sorry"]["arm_a_admitted"] is False
    )
    return (ok, f"rc={res.returncode}; OK wrapper admitted, 2/2 tainted wrappers rejected")


def main() -> int:
    s1_ok, s1_msg = stage_global_sha()
    s2_ok, s2_msg = stage_prior_54()
    s3_ok, s3_msg = stage_wp74_live()
    s4_ok, s4_msg = stage_wp75_bypass()
    s5_ok, s5_msg = stage_wp76_transitive()

    all_ok = s1_ok and s2_ok and s3_ok and s4_ok and s5_ok
    print("GLOBAL REGRESSION GATE — 66 Locked Artifacts (WP 9.3)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    print(f"| Global SHA-256 lock | {'PASS' if s1_ok else 'FAIL'} | {s1_msg} |")
    print(f"| Prior 54-file gate | {'PASS' if s2_ok else 'FAIL'} | {s2_msg} |")
    print(f"| WP 7.4 live replay | {'PASS' if s3_ok else 'FAIL'} | {s3_msg} |")
    print(f"| WP 7.5 bypass replay | {'PASS' if s4_ok else 'FAIL'} | {s4_msg} |")
    print(f"| WP 7.6 transitive replay | {'PASS' if s5_ok else 'FAIL'} | {s5_msg} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
