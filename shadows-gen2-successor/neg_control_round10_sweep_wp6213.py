#!/usr/bin/env python3
"""External negative-control sweep against Round 10 (MinedFam71–MinedFam80)."""

import os
import subprocess
import tempfile
from pathlib import Path

LEAN_BIN = os.environ.get("LEAN_BIN", "/home/nb11bdev/.elan/bin/lean")
LEAN_PATH = os.environ.get("LEAN_PATH", "/tmp/dtbr_spine_olean")

CONTROLS = [
    (
        "nc_01_octonion_assoc",
        """
import MinedFam71
open MinedFam71
theorem bad_oct_assoc : oMul (oMul e1 e2) e4 = oMul e1 (oMul e2 e4) := by decide
""",
    ),
    (
        "nc_02_bezout_noncoprime_one",
        """
import MinedFam72
theorem bad_bezout_6_9 : (6 : Int) * (-1) + 9 * 1 = 1 := by decide
""",
    ),
    (
        "nc_03_mat3_comm",
        """
import MinedFam73
open MinedFam73
theorem bad_mat3_comm :
    mul3 ⟨0,1,0, 0,0,0, 0,0,0⟩ ⟨0,0,0, 0,0,1, 0,0,0⟩ =
    mul3 ⟨0,0,0, 0,0,1, 0,0,0⟩ ⟨0,1,0, 0,0,0, 0,0,0⟩ := by decide
""",
    ),
    (
        "nc_04_quad_form_drop_det1",
        """
import MinedFam78
open MinedFam78
theorem bad_disc_nonunimod :
    disc (actQF ⟨2, 0, 0, 1⟩ ⟨1, 0, 1⟩) = disc ⟨1, 0, 1⟩ := by decide
""",
    ),
    (
        "nc_05_xor_eq_add",
        """
import MinedFam79
theorem bad_xor_add : Nat.xor 5 3 = 5 + 3 := by decide
""",
    ),
    (
        "nc_06_cf_drop_parity",
        """
import MinedFam77
open MinedFam7LinearAlgebra MinedFam77
theorem bad_cf_det_pos : det2 (cfProd [1, 2, 2]) = 1 := by decide
""",
    ),
]


def run_sweep() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    failed_to_reject = []

    with tempfile.TemporaryDirectory(prefix="neg_r10_sweep_") as tmp:
        tmp_path = Path(tmp)
        for name, code in CONTROLS:
            lean_file = tmp_path / f"{name}.lean"
            lean_file.write_text(code.strip() + "\n", encoding="utf-8")
            proc = subprocess.run(
                [LEAN_BIN, str(lean_file)],
                env=env,
                capture_output=True,
                text=True,
                timeout=None,
            )
            if proc.returncode == 0:
                print(f"[FAIL] {name}: unexpectedly compiled (rc=0)")
                failed_to_reject.append(name)
            else:
                print(f"[PASS] {name}: rejected (rc={proc.returncode})")

    if failed_to_reject:
        print(f"NEG_R10_SWEEP_FAIL: {len(failed_to_reject)} control(s) accepted")
        return 1
    print(f"NEG_R10_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_sweep())
