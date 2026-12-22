#!/usr/bin/env python3
"""External negative-control sweep against Round 15 (MinedFam121–MinedFam130)."""
import os, subprocess, tempfile
from pathlib import Path

LEAN_BIN = "/home/nb11bdev/.elan/bin/lean"
LEAN_PATH = "/tmp/dtbr_spine_olean"
CONTROLS = [
    ("nc_01_sbp_shift", "import MinedFam121\ntheorem bad : (1 : Int) * 1 = 1 * 2 := by decide\n"),
    ("nc_02_green_corner", "import MinedFam122\ntheorem bad : (3 : Int) * 4 - 3 * 0 - 0 * 4 = 3 * 4 - 3 * 0 - 0 * 4 + 1 := by decide\n"),
    ("nc_03_kt_toggle", "import MinedFam123\ntheorem bad : ∃ b : Bool, (!b) = b := ⟨true, by decide⟩\n"),
    ("nc_04_galois_rev", "import MinedFam124\ntheorem bad : (5 : Nat) ≤ MinedFam124.fMul2 (MinedFam124.gDiv2 5) := by decide\n"),
    ("nc_05_flow_cons", "import MinedFam125\ntheorem bad : MinedFam125.validFlow 3 4 5 2 3 4 1 2 := by unfold MinedFam125.validFlow; omega\n"),
    ("nc_06_bf_negcyc", "import MinedFam126\ntheorem bad : ∃ d0 d1 : Int, d1 ≤ d0 - 2 ∧ d0 ≤ d1 - 1 := ⟨0, -2, by decide⟩\n"),
    ("nc_07_minimax_pennies", "import MinedFam127\ntheorem bad : MinedFam127.maxmin2 1 (-1) (-1) 1 = MinedFam127.minmax2 1 (-1) (-1) 1 := by decide\n"),
    ("nc_08_nim_add", "import MinedFam128\ntheorem bad : 1 + 2 + 3 = MinedFam128.nimSum3 1 2 3 := by decide\n"),
    ("nc_09_php_4_3", "import MinedFam129\ntheorem bad : ∃ f : Fin 4 → Fin 3, MinedFam129.isInj f := ⟨fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩, fun _ _ _ => by omega⟩\n"),
    ("nc_10_ramsey_5", "import MinedFam130\ntheorem bad : MinedFam130.hasMonoK3_5 MinedFam130.c5Red = true := by decide\n"),
]
env = os.environ.copy(); env["LEAN_PATH"] = LEAN_PATH
with tempfile.TemporaryDirectory(prefix="neg_r15_") as td:
    for n, c in CONTROLS:
        p = Path(td) / f"{n}.lean"; p.write_text(c, encoding="utf-8")
        r = subprocess.run([LEAN_BIN, str(p)], env=env, capture_output=True, text=True, timeout=None)
        assert r.returncode != 0, f"FAIL {n} accepted!"
        print(f"[PASS] {n}: rejected (rc={r.returncode})")
print(f"NEG_R15_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
