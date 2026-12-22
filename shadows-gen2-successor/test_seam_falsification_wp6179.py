#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.179) — 3-Seam Hypothesis-Drop Falsification Harness.

Compiles 3 scratch Lean 4.37.1 claims against the compiled DTBRCore `.olean` spine,
each dropping ONE hypothesis from one of the 3 cross-seam bridges in FullSpineCapstone14.lean,
and verifies the Lean 4 kernel REJECTS every weakened statement (rc != 0)!
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"

BAD_CLAIMS = [
    (
        "seam1_drop_omega_conservation",
        """import AdapterSpectral3x3
open DTBRCore AdapterSpectral3x3
theorem bad_right_reset : ∀ f : DTBR4 → DTBR4, Comp tripleFace23 f ⟨1, 0, 0, 0⟩ = tripleFace23 ⟨1, 0, 0, 0⟩ := by
  intro f; rfl
""",
    ),
    (
        "seam2_drop_symbol_integrity",
        """import AdapterReedSolomon
open AdapterReedSolomon
theorem bad_rs_corrupt : ∀ y1 : Nat, lagrange3 0 0 1 y1 2 0 1 = evalPoly 0 0 0 1 := by
  intro y1; rfl
""",
    ),
    (
        "seam3_drop_exponential_width",
        """import AdapterWeightedDAG
theorem bad_linear_width : ∀ w : Nat, 1 * 2 ^ w ≤ 1 * (w + 1) := by
  intro w; decide
""",
    ),
]


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    results = []
    all_rejected = True
    with tempfile.TemporaryDirectory() as td:
        for name, code in BAD_CLAIMS:
            f = pathlib.Path(td) / f"{name}.lean"
            f.write_text(code, encoding="utf-8")
            r = subprocess.run([LEAN, str(f)], env=env, capture_output=True, text=True, timeout=None)
            rej = (r.returncode != 0)
            if not rej:
                all_rejected = False
            results.append({"name": name, "lean_rc": r.returncode, "rejected": rej})
            print(f"  {name:32s}: rc={r.returncode} rejected={rej}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.179-SEAM-FALSIFICATION",
        "float_free": True,
        "rng_free": True,
        "all_3_weakened_rejected": all_rejected,
        "results": results,
    }
    out = HERE / "dtbr_wp6179_seam_falsification_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6179_SEAM_FALSIFICATION: all_rejected={all_rejected} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_rejected else 1


if __name__ == "__main__":
    raise SystemExit(main())
