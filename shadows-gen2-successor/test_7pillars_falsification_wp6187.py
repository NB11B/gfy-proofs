#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.187) — Tightened 7-Pillar Hypothesis-Drop Falsification Harness.

Compiles 7 scratch Lean 4.37.1 claims against the `.olean` spine—each directly referencing
the real spine module definitions (no standalone arithmetic proxies for Pillars 1 & 2) and
adding Pillar 7 (`AdapterChebyshev` negative-weight claim)—and verifies Lean 4 rejects 7/7!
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
        "pillar1_drop_closure_extensive",
        "import AdapterLattice\n"
        "open AdapterLattice\n"
        "def badDecClosure : ClosureOp Nat (fun a b => a ≤ b) where\n"
        "  cl := fun n => n - 1\n"
        "  extensive := by intro n; omega\n"
        "  monotone := by intro a b h; omega\n"
        "  idempotent := by intro n; omega\n",
    ),
    (
        "pillar2_drop_grouphom_map_one",
        "import AdapterGroupHom\n"
        "open AdapterGroupHom\n"
        "def badShiftHom : GroupHom Int Int (fun a b => a + b) (fun a b => (a + b) % 2) 0 0 where\n"
        "  f := fun a => (a + 1) % 2\n"
        "  map_one := by decide\n"
        "  map_mul := by intro a b; omega\n",
    ),
    (
        "pillar3_drop_php_gap",
        "import AdapterCombinatorics\n"
        "theorem bad : ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by decide\n",
    ),
    (
        "pillar4_drop_prob_nonneg",
        "import AdapterProbability\n"
        "open DTBRCore AdapterProbability\n"
        "theorem bad : 1 * tailMass 1 ⟨2,0,0,0⟩ ⟨-1,0,0,0⟩ ≤ expNum ⟨2,0,0,0⟩ ⟨-1,0,0,0⟩ := by decide\n",
    ),
    (
        "pillar5_drop_homology_signs",
        "import AdapterHomology\n"
        "open AdapterHomology\n"
        "theorem bad : d2 (badD3 1) = ⟨0,0,0,0,0,0⟩ := by decide\n",
    ),
    (
        "pillar6_drop_dfa_even_ones",
        "import AdapterCategoryDFA\n"
        "open AdapterCategoryDFA\n"
        "theorem bad : dfaAccepts [true] = true := by decide\n",
    ),
    (
        "pillar7_drop_chebyshev_nonneg",
        "import AdapterChebyshev\n"
        "open DTBRCore AdapterProbability AdapterChebyshev\n"
        "theorem bad :\n"
        "    let x : DTBR4 := ⟨0, 1, 0, 0⟩\n"
        "    let w : DTBR4 := ⟨-2, -2, 0, 0⟩\n"
        "    sq 1 * chebTail 1 (expNum x w) (AdapterProbability.omega w) x w ≤\n"
        "    chebRhs (expNum x w) (AdapterProbability.omega w) x w := by decide\n",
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
        "ticket": "SHADOWS-SPACE-001-WP6.187-7PILLAR-FALSIFICATION",
        "float_free": True,
        "rng_free": True,
        "all_7_rejected": all_rejected,
        "results": results,
    }
    out = HERE / "dtbr_wp6187_7pillar_falsification_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6187_7PILLARS_FALSIFICATION: all_rejected={all_rejected} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_rejected else 1


if __name__ == "__main__":
    raise SystemExit(main())
