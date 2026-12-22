#!/usr/bin/env python3
"""External negative-control sweep against Round 12 (MinedFam91–MinedFam100)."""
import os, subprocess, tempfile
from pathlib import Path

LEAN_BIN = "/home/nb11bdev/.elan/bin/lean"
LEAN_PATH = "/tmp/dtbr_spine_olean"
CONTROLS = [
    ("nc_01_det3_add", "import MinedFam91\nimport MinedFam73\ntheorem bad : MinedFam73.det3 ⟨2,0,0, 0,2,0, 0,0,2⟩ = 2 := by decide\n"),
    ("nc_02_adj3_no_t", "import MinedFam92\nimport MinedFam73\nopen MinedFam73 MinedFam92\ntheorem bad : mul3 ⟨1,2,0, 0,1,1, 1,0,2⟩ (transpose3 (adj3 ⟨1,2,0, 0,1,1, 1,0,2⟩)) = diagScalar (det3 ⟨1,2,0, 0,1,1, 1,0,2⟩) := by decide\n"),
    ("nc_03_pick_no_m1", "import MinedFam95\ntheorem bad : (2 * 0 + 4 : Int) = 2 := by decide\n"),
    ("nc_04_hadamard_rev", "import MinedFam98\ntheorem bad : (1*1 + 0*0) * (1*1 + 1*1) ≤ (1*1 - 1*0) * (1*1 - 1*0) := by decide\n"),
    ("nc_05_ntt_nonprim", "import MinedFam99\ntheorem bad : MinedFam99.nttSum4 1 1 = 0 := by decide\n"),
    ("nc_06_toeplitz_comm", "import MinedFam100\nimport MinedFam7LinearAlgebra\ntheorem bad : MinedFam7LinearAlgebra.mul2 ⟨1, 2, 0, 1⟩ ⟨1, 0, 3, 1⟩ = MinedFam7LinearAlgebra.mul2 ⟨1, 0, 3, 1⟩ ⟨1, 2, 0, 1⟩ := by decide\n"),
]
env = os.environ.copy()
env["LEAN_PATH"] = LEAN_PATH
with tempfile.TemporaryDirectory(prefix="neg_r12_") as td:
    for n, c in CONTROLS:
        p = Path(td) / f"{n}.lean"
        p.write_text(c, encoding="utf-8")
        r = subprocess.run([LEAN_BIN, str(p)], env=env, capture_output=True, text=True, timeout=None)
        assert r.returncode != 0, f"FAIL {n} accepted!"
        print(f"[PASS] {n}: rejected (rc={r.returncode})")
print(f"NEG_R12_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
