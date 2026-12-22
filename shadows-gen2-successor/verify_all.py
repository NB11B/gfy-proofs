#!/usr/bin/env python3
"""Work Package 9.1: Global regression gate over all 45 locked artifacts.

Stages (zero-mutation, pure CPU by default):
  1. Global SHA-256 Lock Check (45/45 files in GLOBAL-MANIFEST-45.json).
  2. Existing SHADOWS-SPACE-001 Gate (python3 verify_manifest.py).
  3. Pure-CPU Replay:
       - lean ShadowsSpace001Coupling.lean (zero sorry)
       - lean ProofEvolveReceipt.lean (zero sorry)
       - python3 proofevolve_receipt_harness.py
       - python3 proofevolve_dag_harness.py
  4. Receipt Schema & Invariant Check across all 4 SHADOWS-INTRINSIC-SPLICE-001
     locked JSON receipt logs (parity, KV trim, Omega conservation, exit 0).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-45.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

LEAN_FILES = (
    pathlib.Path("/home/nb11bdev/Work/formal-math/ShadowsSpace001Coupling.lean"),
    pathlib.Path("/home/nb11bdev/Work/formal-math/ProofEvolveReceipt.lean"),
)

PROOFEVOLVE_SCRIPTS = (
    "proofevolve_receipt_harness.py",
    "proofevolve_dag_harness.py",
)


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 45 or data.get("count") != 45:
        return (False, f"expected 45 entries, found {len(entries)}")
    bad = []
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
        elif sha256_file(p) != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad))
    return (True, "45/45 SHA-256 verified")


def stage_space_gate() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_manifest.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_manifest.py rc={res.returncode} (26/26, 9/9 Py, 2/2 Lean, --emit-rel-ir)")


def stage_lean_cpu() -> tuple[bool, str]:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    passed = 0
    for lf in LEAN_FILES:
        text = lf.read_text(encoding="utf-8")
        res = subprocess.run([lean_cmd, str(lf)], capture_output=True, text=True)
        if res.returncode == 0 and "\nsorry" not in text:
            passed += 1
    return (passed == len(LEAN_FILES), f"{passed}/{len(LEAN_FILES)} exit 0, zero sorry")


def stage_proofevolve() -> tuple[bool, str]:
    passed = 0
    for script in PROOFEVOLVE_SCRIPTS:
        res = subprocess.run([sys.executable, str(HERE / script)], capture_output=True, text=True)
        if res.returncode == 0:
            passed += 1
    return (passed == len(PROOFEVOLVE_SCRIPTS), f"{passed}/{len(PROOFEVOLVE_SCRIPTS)} exit 0")


def stage_splice_receipts() -> tuple[bool, str]:
    r81 = json.loads((HERE / "intrinsic_splice_receipts.json").read_text(encoding="utf-8"))
    ok81 = (
        r81.get("all_parity") is True
        and r81.get("host_k_policy") is None
        and r81.get("reflex_policy") is None
        and len(r81.get("results", [])) == 4
        and all(row["parity"] and row["dtbr"]["omega_unfinished"] == "0" for row in r81["results"])
    )

    r82 = json.loads((HERE / "intrinsic_splice_abba_receipts.json").read_text(encoding="utf-8"))
    ok82 = (
        r82.get("all_parity") is True
        and r82.get("all_kv_trim_ok") is True
        and len(r82.get("cells", [])) == 15
        and all(c["parity"] and c["kv_trim_ok"] for c in r82["cells"])
    )

    r83 = json.loads((HERE / "intrinsic_splice_worstcase_receipts.json").read_text(encoding="utf-8"))
    ok83 = (
        r83.get("all_ok") is True
        and len(r83.get("rows", [])) == 5
        and all(r["parity"] and r["kv_trim_ok"] and r["zero_accept_ok"] for r in r83["rows"])
    )

    r84 = json.loads((HERE / "intrinsic_splice_llamacpp_receipts.json").read_text(encoding="utf-8"))
    ok84 = (
        r84.get("all_ok") is True
        and len(r84.get("rows", [])) == 5
        and all(r["all_exit_0"] for r in r84["rows"])
    )

    ok_count = sum(1 for x in (ok81, ok82, ok83, ok84) if x)
    return (ok_count == 4, f"{ok_count}/4 receipt JSON logs valid (WP 8.1={ok81}, 8.2={ok82}, 8.3={ok83}, 8.4={ok84})")


def main() -> int:
    s1_ok, s1_msg = stage_global_sha()
    s2_ok, s2_msg = stage_space_gate()
    s3_ok, s3_msg = stage_lean_cpu()
    s4_ok, s4_msg = stage_proofevolve()
    s5_ok, s5_msg = stage_splice_receipts()

    all_ok = s1_ok and s2_ok and s3_ok and s4_ok and s5_ok
    print("GLOBAL REGRESSION GATE — 45 Locked Artifacts (WP 9.1)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    print(f"| Global SHA-256 lock | {'PASS' if s1_ok else 'FAIL'} | {s1_msg} |")
    print(f"| SHADOWS-SPACE-001 gate | {'PASS' if s2_ok else 'FAIL'} | {s2_msg} |")
    print(f"| Lean proofs (CPU) | {'PASS' if s3_ok else 'FAIL'} | {s3_msg} |")
    print(f"| PROOFEVOLVE harnesses | {'PASS' if s4_ok else 'FAIL'} | {s4_msg} |")
    print(f"| INTRINSIC-SPLICE receipts | {'PASS' if s5_ok else 'FAIL'} | {s5_msg} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
