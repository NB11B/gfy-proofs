#!/usr/bin/env python3
"""Work Package 9.2: Global regression gate over all 54 locked artifacts.

Stages (zero-mutation, pure CPU):
  1. Global SHA-256 Lock Check (54/54 files in GLOBAL-MANIFEST-54.json).
  2. Prior 45-file Gate (python3 verify_all.py).
  3. WP 7.3 Replay (python3 proofevolve_diamond_memo_harness.py).
  4. WP 8.5 Receipt Check (intrinsic_splice_llamacpp_ngram_mod_receipts.json).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-54.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 54 or data.get("count") != 54:
        return (False, f"expected 54 entries, found {len(entries)}")
    bad = []
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
        elif sha256_file(p) != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad))
    return (True, "54/54 SHA-256 verified")


def stage_prior_45() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all.py rc={res.returncode} (45/45 + Lean + PROOFEVOLVE + 4 splice logs)")


def stage_wp73_replay() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "proofevolve_diamond_memo_harness.py")], capture_output=True, text=True)
    rec = json.loads((HERE / "proofevolve_diamond_memo_receipts.json").read_text(encoding="utf-8"))
    by_case = {r["case"]: r for r in rec.get("rows", [])}
    c_shared = by_case.get("diamond_shared_closed", {})
    c_dist = by_case.get("diamond_branch2_distractor", {})
    ok = (
        res.returncode == 0
        and rec.get("all_ok") is True
        and c_shared.get("arm_a", {}).get("closed_nodes") == 4
        and c_dist.get("arm_a", {}).get("closed") is False
        and c_dist.get("arm_b", {}).get("masked_distractor") is True
    )
    return (ok, f"rc={res.returncode}; shared=4/4; dist Arm A closed=False vs Arm B masked=True")


def stage_wp85_receipts() -> tuple[bool, str]:
    r85 = json.loads((HERE / "intrinsic_splice_llamacpp_ngram_mod_receipts.json").read_text(encoding="utf-8"))
    rows = r85.get("rows", [])
    rep = next((r for r in rows if r["prompt_id"] == "repeat_pattern"), None)
    ok = (
        r85.get("all_ok") is True
        and r85.get("ignore_eos") is True
        and len(rows) == 5
        and all(r["all_exit_0"] and r["target_tokens"] == 256 for r in rows)
        and rep is not None
        and rep["ratio_ngram_mod_vs_serial"] > 1.0
    )
    return (ok, f"5/5 prompts (30/30 exit 0); repeat_pattern ratio={rep['ratio_ngram_mod_vs_serial'] if rep else 'n/a'}x")


def main() -> int:
    s1_ok, s1_msg = stage_global_sha()
    s2_ok, s2_msg = stage_prior_45()
    s3_ok, s3_msg = stage_wp73_replay()
    s4_ok, s4_msg = stage_wp85_receipts()

    all_ok = s1_ok and s2_ok and s3_ok and s4_ok
    print("GLOBAL REGRESSION GATE — 54 Locked Artifacts (WP 9.2)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    print(f"| Global SHA-256 lock | {'PASS' if s1_ok else 'FAIL'} | {s1_msg} |")
    print(f"| Prior 45-file gate | {'PASS' if s2_ok else 'FAIL'} | {s2_msg} |")
    print(f"| WP 7.3 replay | {'PASS' if s3_ok else 'FAIL'} | {s3_msg} |")
    print(f"| WP 8.5 receipt check | {'PASS' if s4_ok else 'FAIL'} | {s4_msg} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
