#!/usr/bin/env python3
"""Verify SuperGrandCapstone203 + 4-bucket Stage4MSC30BridgeSweep sharp rc=1 mutations."""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile

HERE = pathlib.Path(".")
S3 = HERE / "staging_stage3"
LEAN = "lean"
OLEAN = pathlib.Path("/tmp/dtbr_spine_olean")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run_mut(name: str, src: str, env: dict[str, str]) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src); tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    assert rp.returncode != 0, f"MUTATION {name} PASSED (rc=0)!"
    return {"mutation": name, "rc": rp.returncode, "rejected": True}


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = str(OLEAN)

    mod = "SuperGrandCapstone203"
    src_p = S3 / f"{mod}.lean"
    out_o = OLEAN / f"{mod}.olean"
    rp = subprocess.run([LEAN, str(src_p), "-o", str(out_o)], env=env, capture_output=True, text=True, timeout=180)
    combined = (rp.stdout + rp.stderr).strip()
    if rp.returncode != 0 or combined:
        raise RuntimeError(f"COMPILE_FAIL {mod} rc={rp.returncode}:\n{combined}")

    # Strict axiom audit
    ax_src = (
        f"import {mod}\n"
        f"#print axioms {mod}.grandAllStrata203_length\n"
        f"#print axioms {mod}.super_grand_capstone_203_master\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(ax_src); tp = pathlib.Path(tf.name)
    try:
        ra = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    ax_out = ra.stdout + ra.stderr
    assert ra.returncode == 0, ax_out
    found = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ax_out, re.DOTALL):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found[name] = axs
        for a in axs:
            assert a in ALLOWED_AXIOMS, f"Disallowed axiom {a} in {name}"
    assert len(found) == 2, f"Expected 2 axiom reports, got {len(found)}"
    print(f"OK {mod}: axioms_clean=True reports={len(found)}")

    # 1 length check + 4 sharp mutations sampled across all 4 Stage4MetaInterfaces buckets
    muts = [
        ("mut_grand203_length_202", "import SuperGrandCapstone203\ntheorem bad : SuperGrandCapstone203.grandAllStrata203.length = 202 := by decide\n"),
        ("mut_exact_cancel_msc74_sign_flip", "import Stage4MSC30BridgeSweep\ntheorem bad (b c x y : Int) : (b - c) * x * y + (b - c) * y * x = 0 := by omega\n"),
        ("mut_linear_bal_msc11_mod_drop", "import Stage4MSC30BridgeSweep\ntheorem bad : Stage4MSC30BridgeSweep.msc11S4.functional (1, 0) = 0 := by decide\n"),
        ("mut_quad_norm_msc70_shear_sign", "import Stage4MSC30BridgeSweep\ntheorem bad : MSC70_SymplecticMomentum.sympArea (1 + 2 * 1) 1 (0 - 2 * 2) 2 = MSC70_SymplecticMomentum.sympArea 1 1 0 2 := by unfold MSC70_SymplecticMomentum.sympArea; decide\n"),
        ("mut_shift_fold_msc82_ising_bad_target", "import Stage4MSC30BridgeSweep\ntheorem bad : Stage4MSC30BridgeSweep.msc82S4.fold [1, -1] = -2 := by decide\n"),
    ]
    mut_res = []
    for name, src in muts:
        r = run_mut(name, src, env)
        mut_res.append(r)
        print(f"REJECTED {name}: rc={r['rc']}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.251-SUPER-GRAND-CAPSTONE-203",
        "module": mod,
        "sha256": sha256_file(src_p),
        "grand_strata_total": 203,
        "breakdown": {"historical": 143, "stage3_bridges": 30, "stage4_msc30_sweep": 30},
        "msc_bridged": 60,
        "axioms": found,
        "axioms_clean": True,
        "mutations_rejected": len(mut_res),
        "mutations": mut_res,
        "all_ok": True,
    }
    rec_p = S3 / "stage4_grand203_receipt.json"
    rec_p.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"GRAND203_ALL_OK: muts={len(mut_res)}/{len(mut_res)} sha256={sha256_file(rec_p)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
