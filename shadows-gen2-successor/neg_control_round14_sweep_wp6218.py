#!/usr/bin/env python3
"""External negative-control sweep against Round 14 (MinedFam111–MinedFam120)."""
import os, subprocess, tempfile
from pathlib import Path

LEAN_BIN = "/home/nb11bdev/.elan/bin/lean"
LEAN_PATH = "/tmp/dtbr_spine_olean"
CONTROLS = [
    ("nc_01_nonmonic_int", "import MinedFam111\ntheorem bad : ∃ q : Int, 2 * q = 3 := ⟨1, by decide⟩\n"),
    ("nc_02_res_disjoint", "import MinedFam113\ntheorem bad : MinedFam113.res2Roots 0 1 2 3 = 0 := by decide\n"),
    ("nc_03_frac_unred", "import MinedFam115\ntheorem bad : (⟨1, 2⟩ : MinedFam115.Frac) = ⟨2, 4⟩ := by decide\n"),
    ("nc_04_horner_rev", "import MinedFam116\ntheorem bad : MinedFam116.hornerE [1, 2, 3] 2 = MinedFam116.hornerE [3, 2, 1] 2 := by decide\n"),
    ("nc_05_dm_noflip", "import MinedFam118\ntheorem bad : !(true && false) = (!true && !false) := by decide\n"),
    ("nc_06_tseitin_bad", "import MinedFam119\ntheorem bad : MinedFam119.tseitinAnd true true false = true := by decide\n"),
]
env = os.environ.copy(); env["LEAN_PATH"] = LEAN_PATH
with tempfile.TemporaryDirectory(prefix="neg_r14_") as td:
    for n, c in CONTROLS:
        p = Path(td) / f"{n}.lean"; p.write_text(c, encoding="utf-8")
        r = subprocess.run([LEAN_BIN, str(p)], env=env, capture_output=True, text=True, timeout=None)
        assert r.returncode != 0, f"FAIL {n} accepted!"
        print(f"[PASS] {n}: rejected (rc={r.returncode})")
print(f"NEG_R14_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
