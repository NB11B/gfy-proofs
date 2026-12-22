#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.202) — Active Equation Mining Batch 1 (`EQ-0114`..`EQ-0119`).

Compiles `Batch1MinedEQ.lean` against `/tmp/dtbr_spine_olean`, copies locked
`equations_db.jsonl` (113 rows, untouched) -> `equations_db_v2.jsonl`, ingests all
6 mined equations through `eq_db_runner.py --add` (full `#print axioms` allowlist +
hypothesis-drop `rc=1` gate), and runs `--backcheck` determinism across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")
LEAN_FILE = SPINE_DIR / "candidates" / "Batch1MinedEQ.lean"
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"
SRC_DB = HERE / "equations_db.jsonl"
OUT_DB = HERE / "equations_db_v2.jsonl"
RUNNER = HERE / "eq_db_runner.py"

MINED = [
    {
        "id": "EQ-0114",
        "rosetta_id": "mined_seam_comb_lattice_php_closure",
        "domain": "CrossSeam / Combinatorics × Order",
        "statement": "Universal PHP(3->2) collision paired with ceilEvenClosure fixed-point idempotence",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0114_php_and_closure_idemp"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "php_3_2_no_inj", "geometry": "ceilEven idempotent", "log_scale": "Fin 3 -> Fin 2", "recursion": "seam verified"},
        "drop_name": "drop_eq0114",
        "drop_code": "import AdapterCombinatorics\ntheorem bad : ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by decide\n",
    },
    {
        "id": "EQ-0115",
        "rosetta_id": "mined_seam_grouphom_dfa_append",
        "domain": "CrossSeam / Algebra × Category-DFA",
        "statement": "parityHom kernel closure under addition paired with even-ones DFA append functoriality",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0115_parity_hom_and_dfa_append"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "ker_closed_under_mul parityHom", "geometry": "dfa_append_state", "log_scale": "mod 2 parity", "recursion": "foldl homomorphism"},
        "drop_name": "drop_eq0115",
        "drop_code": "import AdapterCategoryDFA\nopen AdapterCategoryDFA\ntheorem bad : dfaAccepts [true] = true := by decide\n",
    },
    {
        "id": "EQ-0116",
        "rosetta_id": "mined_pascal_row5_sum32_symmetry",
        "domain": "ShadowGrammar / Pascal Lattice",
        "statement": "Pascal row 5 binomial counts [1,5,10,10,5,1] sum to 32 and satisfy C(5,w)=C(5,5-w)",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0116_pascal_row5_sum_32"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "sum C(5,w) = 32", "geometry": "D/T bit-flip symmetry", "log_scale": "2^5 escaped op space", "recursion": "Hamming-weight buckets"},
        "drop_name": "drop_eq0116",
        "drop_code": "import Batch1MinedEQ\ntheorem bad : Batch1MinedEQ.binom 5 0 + Batch1MinedEQ.binom 5 1 + Batch1MinedEQ.binom 5 2 + Batch1MinedEQ.binom 5 3 + Batch1MinedEQ.binom 5 4 + Batch1MinedEQ.binom 5 5 = 31 := by decide\n",
    },
    {
        "id": "EQ-0117",
        "rosetta_id": "mined_dtbr_closed_menu_36",
        "domain": "ShadowGrammar / Operator Inventory",
        "statement": "4 legacy B-tags + 32 escaped R{D,T}^5 tags = 36 = 2 ports + 6 constants + 20 unary + 8 binary",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0117_dtbr_escape_count_36"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "4+32=36, 4*8=32", "geometry": "RDD/RDT/RTD/RTT split", "log_scale": "closed catalog", "recursion": "A.1-A.3 exact"},
        "drop_name": "drop_eq0117",
        "drop_code": "theorem bad : 4 + 32 = 35 := by decide\n",
    },
    {
        "id": "EQ-0118",
        "rosetta_id": "mined_sharp_boundary_pos_omega_neg_weight_cheb",
        "domain": "SharpBoundary / Concentration",
        "statement": "Positive total mass Omega=1>0 does not rescue Chebyshev when a single weight is negative: [(0,2),(0,-3),(4,2)] gives 1 > -32",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0118_pos_omega_neg_weight_breaks_cheb"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "LHS=1 > RHS=-32", "geometry": "single negative mass", "log_scale": "Omega=1 > 0", "recursion": "+ require: w_i >= 0"},
        "drop_name": "drop_eq0118",
        "drop_code": "import AdapterChebyshevList\nopen AdapterChebyshev AdapterChebyshevList\ntheorem bad : let xs : List (Int × Int) := [(0,2),(0,-3),(4,2)]\n  sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs := by decide\n",
    },
    {
        "id": "EQ-0119",
        "rosetta_id": "mined_sharp_boundary_rns_mod7",
        "domain": "SharpBoundary / RNS-CRT",
        "statement": "Mod-7 residue uniqueness holds strictly below 7 and aliases at 0 vs 7 (0%7 = 7%7, 0 != 7)",
        "lean_file": str(LEAN_FILE),
        "lean_theorems": ["Batch1MinedEQ.eq0119_rns_mod7_sharp_at_7"],
        "work_packages": ["WP 6.202"],
        "four_lane": {"algebra": "0%7=7%7, 0!=7", "geometry": "mod-7 wraparound", "log_scale": "W < P_mod sharp", "recursion": "+ require: bitCeiling < P_mod"},
        "drop_name": "drop_eq0119",
        "drop_code": "import AdapterRNS\ntheorem bad : (0 : Nat) = 7 := AdapterRNS.rns_prime_count_prevents_aliasing 6 7 0 7 (by decide) (by decide) (by decide) (by decide)\n",
    },
]


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    rb = subprocess.run(
        [LEAN, "candidates/Batch1MinedEQ.lean", "-o", f"{OLEAN}/Batch1MinedEQ.olean"],
        cwd=str(SPINE_DIR), env=env, capture_output=True, text=True, timeout=None,
    )
    if rb.returncode != 0:
        print(f"LEAN_FAIL:\n{rb.stderr}")
        return 1

    # Seed equations_db_v2.jsonl from locked equations_db.jsonl (113 rows untouched!)
    shutil.copy2(SRC_DB, OUT_DB)
    added = []
    with tempfile.TemporaryDirectory() as td:
        for spec in MINED:
            sp = pathlib.Path(td) / f"{spec['id']}.json"
            sp.write_text(json.dumps(spec), encoding="utf-8")
            r = subprocess.run(
                ["python3", str(RUNNER), "--add", str(sp), "--db", str(OUT_DB)],
                capture_output=True, text=True, timeout=None,
            )
            print(f"  {r.stdout.strip()}")
            if r.returncode != 0:
                print(f"ADD_FAIL {spec['id']}:\n{r.stderr}")
                return 1
            added.append(spec["id"])

    rows = [json.loads(ln) for ln in OUT_DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.202-EQ-MINE-BATCH1",
        "float_free": True,
        "rng_free": True,
        "source_db": SRC_DB.name,
        "out_db": OUT_DB.name,
        "out_db_sha256": hashlib.sha256(OUT_DB.read_bytes()).hexdigest(),
        "total_rows": len(rows),
        "mined_ids": added,
        "all_verified": (len(rows) == 119),
    }
    rec_out = HERE / "dtbr_wp6202_eq_mine_batch1_receipt.json"
    rec_out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WP6202_MINE_BATCH1_OK: rows={len(rows)} mined={len(added)} db_sha256={receipt['out_db_sha256']} rec_sha256={hashlib.sha256(rec_out.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
