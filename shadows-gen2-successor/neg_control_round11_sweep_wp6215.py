#!/usr/bin/env python3
"""External negative-control sweep against Round 11 (MinedFam81–MinedFam90)."""

import os
import subprocess
import tempfile
from pathlib import Path

LEAN_BIN = os.environ.get("LEAN_BIN", "/home/nb11bdev/.elan/bin/lean")
LEAN_PATH = os.environ.get("LEAN_PATH", "/tmp/dtbr_spine_olean")

CONTROLS = [
    (
        "nc_01_sedenion_norm_mult",
        """
import MinedFam81
open MinedFam81
theorem bad_sed_norm : sNorm (sMul zdA zdB) = sNorm zdA * sNorm zdB := by decide
""",
    ),
    (
        "nc_02_laplacian_neg",
        """
import MinedFam82
open MinedFam82
theorem bad_lap_neg : lapK4 1 0 2 (-1) < 0 := by decide
""",
    ),
    (
        "nc_03_jensen_neg_weight",
        """
import MinedFam85
theorem bad_jensen_neg :
    (1 * 0 + (-1) * 2) * (1 * 0 + (-1) * 2) ≤ (1 + (-1)) * (1 * 0 * 0 + (-1) * 2 * 2) := by decide
""",
    ),
    (
        "nc_04_flt_composite_4",
        """
import MinedFam84
open MinedFam84
theorem bad_flt_4 : modPowF 2 4 4 = 2 := by decide
""",
    ),
    (
        "nc_05_l1_triangle_viol",
        """
import MinedFam87
open MinedFam87
theorem bad_l1_tri : l1 ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ > l1 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ + l1 ⟨0, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ := by decide
""",
    ),
    (
        "nc_06_crt_noncoprime_alias",
        """
import MinedFam88
theorem bad_crt_alias : (0 : Nat) = 12 := by decide
""",
    ),
]


def run_sweep() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    failed = []
    with tempfile.TemporaryDirectory(prefix="neg_r11_sweep_") as tmp:
        tmp_path = Path(tmp)
        for name, code in CONTROLS:
            lf = tmp_path / f"{name}.lean"
            lf.write_text(code.strip() + "\n", encoding="utf-8")
            p = subprocess.run([LEAN_BIN, str(lf)], env=env, capture_output=True, text=True, timeout=None)
            if p.returncode == 0:
                print(f"[FAIL] {name}: unexpectedly compiled (rc=0)")
                failed.append(name)
            else:
                print(f"[PASS] {name}: rejected (rc={p.returncode})")
    if failed:
        print(f"NEG_R11_SWEEP_FAIL: {len(failed)} accepted")
        return 1
    print(f"NEG_R11_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_sweep())
