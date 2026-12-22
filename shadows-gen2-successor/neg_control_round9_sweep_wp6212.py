#!/usr/bin/env python3
"""External negative-control sweep against Round 9 (MinedFam61–MinedFam70)."""

import os
import subprocess
import tempfile
from pathlib import Path

LEAN_BIN = os.environ.get("LEAN_BIN", "/home/nb11bdev/.elan/bin/lean")
LEAN_PATH = os.environ.get("LEAN_PATH", "/tmp/dtbr_spine_olean")

CONTROLS = [
    (
        "nc_01_quat_noncomm_swap",
        """
import DTBRCore
-- Intentionally assert i * j = j * i on DTBR4 Hamilton quaternions (must fail).
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def qmul (x y : Q4) : Q4 :=
  ⟨x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
   x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
   x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
   x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a⟩

def qi : Q4 := ⟨0, 1, 0, 0⟩
def qj : Q4 := ⟨0, 0, 1, 0⟩

theorem bad_quat_comm : qmul qi qj = qmul qj qi := rfl
""",
    ),
    (
        "nc_02_crt_drop_coprime",
        """
-- Intentionally drop coprimality (mod 4 and mod 6) in CRT uniqueness (must fail).
theorem bad_crt_noncoprime :
    ∀ x y : Nat, x % 4 = y % 4 → x % 6 = y % 6 → x % 24 = y % 24 := by
  intro x y h4 h6
  -- Counterexample: x = 0, y = 12
  have := h4
  rfl
""",
    ),
    (
        "nc_03_m2_det_swap_sign",
        """
-- Intentionally flip sign in 2x2 determinant (ad + bc instead of ad - bc).
theorem bad_det_mult (a b c d e f g h : Int) :
    ((a*e + b*g)*(c*f + d*h) + (a*f + b*h)*(c*e + d*g)) =
    (a*d + b*c) * (e*h + f*g) := by
  rfl
""",
    ),
    (
        "nc_04_dual_leibniz_drop_cross",
        """
-- Intentionally drop one cross term in dual-number derivative product rule.
theorem bad_dual_leibniz (f f' g g' : Int) :
    (f*g' + f'*g) = f*g' := by
  omega
""",
    ),
    (
        "nc_05_eisenstein_norm_sign",
        """
-- Intentionally flip the -ab term to +ab in Eisenstein norm.
def en (a b : Int) : Int := a*a + a*b + b*b
theorem bad_en_mult (a b c d : Int) :
    en (a*c - b*d) (a*d + b*c - b*d) = en a b * en c d := by
  rfl
""",
    ),
]


def run_sweep() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    failed_to_reject = []

    with tempfile.TemporaryDirectory(prefix="neg_r9_sweep_") as tmp:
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
        print(f"NEG_SWEEP_FAIL: {len(failed_to_reject)} control(s) accepted")
        return 1
    print(f"NEG_SWEEP_OK: {len(CONTROLS)}/{len(CONTROLS)} external controls rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_sweep())
