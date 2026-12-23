#!/usr/bin/env python3
"""Verify Stage4MetaInterfaces + Stage4ReceiptController with strict axiom & rc=1 controls."""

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


def compile_mod(mod: str, src_p: pathlib.Path, env: dict[str, str]) -> None:
    out = OLEAN / f"{mod}.olean"
    rp = subprocess.run([LEAN, str(src_p), "-o", str(out)], env=env, capture_output=True, text=True, timeout=120)
    combined = (rp.stdout + rp.stderr).strip()
    if rp.returncode != 0 or combined:
        raise RuntimeError(f"COMPILE_FAIL {mod} rc={rp.returncode}:\n{combined}")


def audit_axioms(mod: str, thms: list[str], env: dict[str, str]) -> dict:
    src = f"import {mod}\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src); tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    out = rp.stdout + rp.stderr
    if rp.returncode != 0:
        raise RuntimeError(f"AXIOM_AUDIT_FAIL {mod}:\n{out[:400]}")
    bad = []
    found = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.DOTALL):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found[name] = axs
        for a in axs:
            if a not in ALLOWED_AXIOMS:
                bad.append((name, a))
    if bad:
        raise RuntimeError(f"DISALLOWED_AXIOMS {mod}: {bad}")
    return {"checked": len(thms), "found": found, "clean": True}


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

    m1 = "Stage4MetaInterfaces"
    p1 = S3 / f"{m1}.lean"
    compile_mod(m1, p1, env)
    ax1 = audit_axioms(m1, [
        "Stage4MetaInterfaces.ExactCancelStratum.nilpotent2",
        "Stage4MetaInterfaces.ExactCancelStratum.iter_zero",
        "Stage4MetaInterfaces.QuadNormStratum.iter_preserves_qnorm",
        "Stage4MetaInterfaces.ShiftFoldStratum.iter_preserves_fold",
        "Stage4MetaInterfaces.stage4CompressedStrata_length",
        "Stage4MetaInterfaces.maxwell_iter_zero_free",
        "Stage4MetaInterfaces.fibMink_iter_preserves_free",
        "Stage4MetaInterfaces.baryEuler_iter_preserves_free",
    ], env)
    print(f"OK {m1}: thms={ax1['checked']} axioms_clean=True")

    m2 = "Stage4ReceiptController"
    p2 = S3 / f"{m2}.lean"
    compile_mod(m2, p2, env)
    ax2 = audit_axioms(m2, [
        "Stage4ReceiptController.promote_iff_all_gates_pass",
        "Stage4ReceiptController.hard_fail_never_promotes",
        "Stage4ReceiptController.clone_routes_to_refine",
        "Stage4ReceiptController.zero_budget_stops",
        "Stage4ReceiptController.stepLoop_decreases_budget",
        "Stage4ReceiptController.promoted_inc_only_on_all_gates",
    ], env)
    print(f"OK {m2}: thms={ax2['checked']} axioms_clean=True")

    muts = [
        ("mut_s4_compressed_len_7", "import Stage4MetaInterfaces\ntheorem bad : Stage4MetaInterfaces.stage4CompressedStrata.length = 7 := rfl\n"),
        ("mut_s4_bad_exact_cancel", "import Stage4MetaInterfaces\ndef bad : Stage4MetaInterfaces.ExactCancelStratum where name := \"x\"; α := Int; step := fun n => n + 1; zero := 0; cancel := fun n => by omega; negWitness := 1; negBreaks := by decide\n"),
        ("mut_s4_bad_quad_target", "import Stage4MetaInterfaces\ntheorem bad : Stage4MetaInterfaces.fibMinkowskiS4.qnorm (2, 1) = 4 := by decide\n"),
        ("mut_rc_promote_mut_failed", "import Stage4ReceiptController\ntheorem bad : Stage4ReceiptController.decideNext ⟨true, true, true, true, false⟩ 1 = .promote := by decide\n"),
        ("mut_rc_promote_clone", "import Stage4ReceiptController\ntheorem bad : Stage4ReceiptController.decideNext ⟨true, true, true, false, true⟩ 1 = .promote := by decide\n"),
        ("mut_rc_zero_budget_promote", "import Stage4ReceiptController\ntheorem bad : Stage4ReceiptController.decideNext ⟨true, true, true, true, true⟩ 0 = .promote := by decide\n"),
    ]
    mut_res = []
    for name, src in muts:
        r = run_mut(name, src, env)
        mut_res.append(r)
        print(f"REJECTED {name}: rc={r['rc']}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.248-STAGE4-META-AND-CONTROLLER",
        "modules": {
            m1: {"sha256": sha256_file(p1), "axioms": ax1},
            m2: {"sha256": sha256_file(p2), "axioms": ax2},
        },
        "compressed_stage3_strata": 8,
        "meta_interfaces": 4,
        "mutations_rejected": len(mut_res),
        "mutations": mut_res,
        "all_ok": True,
    }
    rec_p = S3 / "stage4_receipt.json"
    rec_p.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"STAGE4_ALL_OK: muts={len(mut_res)}/{len(mut_res)} sha256={sha256_file(rec_p)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
