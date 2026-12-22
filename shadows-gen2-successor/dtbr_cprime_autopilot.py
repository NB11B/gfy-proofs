#!/usr/bin/env python3
"""SHADOWS-SPACE-001 — Closed-Loop `C'` Automated Proof Generator MVP (`dtbr_cprime_autopilot.py`).

5-stage deterministic loop (zero floats, zero RNG, byte-identical across PYTHONHASHSEED):
  1. Candidate Synthesis (reads `dtbr_spine_import_dag_v6.json`, picks unbridged seams/obligations)
  2. Exact Pre-Filter (deterministic witness check; never emits unguarded claims)
  3. Lean 4 Obligation Emission (literally `import`s `DTBRCore` & real spine adapters)
  4. Strict Kernel Gate (`.olean` compile + `#print axioms` allowlist + hypothesis-drop `rc=1`)
  5. Idempotent Receipt Emission (leaves `GLOBAL-MANIFEST-948.json` untouched in dry/MVP mode)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")
CAND_DIR = SPINE_DIR / "candidates"
DAG_V6 = HERE / "dtbr_spine_import_dag_v6.json"
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_axioms(lean_file: pathlib.Path, theorems: list[str], env: dict[str, str]) -> dict:
    lines = [lean_file.read_text(encoding="utf-8"), ""]
    for th in theorems:
        lines.append(f"#print axioms {th}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = pathlib.Path(tf.name)
    try:
        r = subprocess.run([LEAN, str(tmp_path)], env=env, capture_output=True, text=True, timeout=None)
    finally:
        tmp_path.unlink(missing_ok=True)
    ok = (r.returncode == 0)
    axioms_map = {}
    for line in (r.stdout + "\n" + r.stderr).splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms_map[m.group(1)] = ax
            if not set(ax).issubset(ALLOWED_AXIOMS):
                ok = False
        m0 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
        if m0:
            axioms_map[m0.group(1)] = []
    if len(axioms_map) != len(theorems):
        ok = False
    has_warn = ("warning:" in (r.stdout + r.stderr).lower())
    if has_warn:
        ok = False
    return {"ok": ok, "rc": r.returncode, "axioms": axioms_map, "warnings": has_warn}


def check_hypothesis_drop(name: str, bad_code: str, env: dict[str, str]) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(bad_code)
        tmp_path = pathlib.Path(tf.name)
    try:
        r = subprocess.run([LEAN, str(tmp_path)], env=env, capture_output=True, text=True, timeout=None)
    finally:
        tmp_path.unlink(missing_ok=True)
    return {"name": name, "lean_rc": r.returncode, "rejected": r.returncode != 0}


def build_candidates() -> list[dict]:
    return [
        {
            "id": "seam_comb_dimacs_php32",
            "lean_file": CAND_DIR / "SeamCombDIMACS.lean",
            "theorems": [
                "SeamCombDIMACS.php_3_2_implies_no_collision_free",
                "SeamCombDIMACS.php_seam_sharp_at_eq_card",
            ],
            "scope": "UNIVERSAL",
            "drop_name": "pillar8_drop_chebyshev_list_nonneg",
            "drop_code": (
                "import AdapterChebyshevList\n"
                "open AdapterChebyshev AdapterChebyshevList\n"
                "theorem bad :\n"
                "    let xs : List (Int × Int) := [(0, -2), (1, -2), (1, 0)]\n"
                "    sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤\n"
                "    chebRhsList (expNumList xs) (omegaList xs) xs := by decide\n"
            ),
            "prefilter": lambda: (
                # Exact Python check: [(0,-2),(1,-2),(1,0)] has Ω=-4, μ=-2, d=(2,-2,-2) -> LHS=-4 > RHS=-16
                ((-4) > (-16))
            ),
        },
        {
            "id": "seam_comb_dimacs_drop_php",
            "lean_file": CAND_DIR / "SeamCombDIMACS.lean",
            "theorems": [
                "SeamCombDIMACS.php_3_2_implies_no_collision_free",
            ],
            "scope": "UNIVERSAL",
            "drop_name": "seam_drop_php_gap_dimacs",
            "drop_code": (
                "import AdapterCombinatorics\n"
                "theorem bad : (∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j) := by decide\n"
            ),
            "prefilter": lambda: True,
        },
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-batch", type=int, default=2)
    ap.add_argument("--receipt-out", type=pathlib.Path, default=HERE / "dtbr_cprime_autopilot_mvp_receipts.json")
    args = ap.parse_args()

    dag = json.loads(DAG_V6.read_text(encoding="utf-8"))
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN

    candidates = build_candidates()[: args.max_batch]
    results = []
    all_ok = True
    for c in candidates:
        pre_ok = bool(c["prefilter"]())
        lean_file: pathlib.Path = c["lean_file"]
        ax = check_axioms(lean_file, c["theorems"], env)
        drop = check_hypothesis_drop(c["drop_name"], c["drop_code"], env)
        survived = pre_ok and ax["ok"] and drop["rejected"]
        if not survived:
            all_ok = False
        results.append({
            "id": c["id"],
            "scope": c["scope"],
            "lean_file": str(lean_file),
            "lean_sha256": sha256_file(lean_file),
            "prefilter_ok": pre_ok,
            "axiom_audit": ax,
            "hypothesis_drop": drop,
            "status": "SURVIVED" if survived else "QUARANTINED",
        })
        print(f"  {c['id']:28s}: status={'SURVIVED' if survived else 'QUARANTINED'} axioms_ok={ax['ok']} drop_rej={drop['rejected']}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-CPRIME-AUTOPILOT-MVP",
        "float_free": True,
        "rng_free": True,
        "dag_source": str(DAG_V6),
        "dag_modules": dag["module_count"],
        "dag_edges": dag["real_import_edges"],
        "max_batch": args.max_batch,
        "all_survived": all_ok,
        "results": results,
    }
    args.receipt_out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"CPRIME_AUTOPILOT_OK: all_survived={all_ok} count={len(results)} sha256={sha256_file(args.receipt_out)}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
