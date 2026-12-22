#!/usr/bin/env python3
"""External negative-control sweep against Round 13 (MinedFam101–MinedFam110)."""
import os, subprocess, tempfile
from pathlib import Path

LEAN_BIN = "/home/nb11bdev/.elan/bin/lean"
LEAN_PATH = "/tmp/dtbr_spine_olean"
CONTROLS = [
    ("nc_01_vand_off", "import MinedFam101\nimport MinedFam57BinomialIdentities\ntheorem bad : (List.range 2).foldl (fun acc k => acc + MinedFam57BinomialIdentities.binom 2 k * MinedFam57BinomialIdentities.binom 2 (2 - k)) 0 = MinedFam57BinomialIdentities.binom 4 2 := by decide\n"),
    ("nc_02_cat3_even", "import MinedFam103\ntheorem bad : MinedFam103.cat 3 % 2 = 0 := by decide\n"),
    ("nc_03_stirling_nok", "import MinedFam104\ntheorem bad : MinedFam104.stirling2 3 2 + MinedFam104.stirling2 3 1 = MinedFam104.stirling2 4 2 := by decide\n"),
    ("nc_04_ham74_dbl", "import MinedFam106\ntheorem bad : MinedFam106.syn74 (1, 1, 0, 0, 0, 0, 0) ≠ MinedFam106.syn74 (0, 0, 1, 0, 0, 0, 0) := by decide\n"),
    ("nc_05_crc4_miss", "import MinedFam107\ntheorem bad : MinedFam107.crc4Rem 19 1 = 0 := by decide\n"),
    ("nc_06_derang_noalt", "import MinedFam110\ntheorem bad : (MinedFam110.derang 4 : Int) = 4 * (MinedFam110.derang 3 : Int) := by decide\n"),
]
env = os.environ.copy(); env["LEAN_PATH"] = LEAN_PATH
with tempfile.TemporaryDirectory(prefix="neg_r13_") as td:
    for n, c in CONTROLS:
        p = Path(td) / f"{n}.lean"; p.write_text(c, encoding="utf-8")
        r = subprocess.run([LEAN_BIN, str(p)], env=env, capture_output=True, text=True, timeout=None)
        assert r.returncode != 0, f"FAIL {n} accepted!"
        print(f"[PASS] {n}: rejected (rc={r.returncode})")
print(f"NEG_R13_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
