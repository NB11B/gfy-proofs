#!/usr/bin/env python3
"""Verify Stage 3 WL #11-#15 bridges + Stage3SuperCapstone30 + SuperGrandCapstone173."""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(".")
STAGE = HERE / "staging_post5k_hunt"
S3 = HERE / "staging_stage3"
LEAN = "lean"
OLEAN = pathlib.Path("/tmp/dtbr_spine_olean")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(STAGE))
import post5k_hunt_runner as hr  # noqa: E402


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load_seen_hashes() -> tuple[set[str], set[str]]:
    seen_dbj: set[str] = set()
    hist_path = STAGE / "historical_debruijn_hashes.json"
    if hist_path.exists():
        data = json.loads(hist_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            seen_dbj.update(data.get("hashes", data.keys()))
        elif isinstance(data, list):
            seen_dbj.update(data)
    seen_skel: set[str] = set()
    for fn in (
        "staging_ledger.jsonl",
        "rr_staging_ledger.jsonl",
        "msc2020_3lane_ledger.jsonl",
        "msc2020_specific_ledger.jsonl",
        "msc2020_rem42_ledger.jsonl",
    ):
        p = STAGE / fn
        if not p.exists():
            continue
        for ln in p.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            seen_dbj.update(r.get("debruijn_hashes", []))
            seen_skel.update(r.get("skeleton_hashes", []))
    return seen_dbj, seen_skel


def compile_mod(mod: str, src_path: pathlib.Path, env: dict[str, str]) -> tuple[int, str]:
    out = OLEAN / f"{mod}.olean"
    rp = subprocess.run(
        [LEAN, str(src_path), "-o", str(out)],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    return rp.returncode, (rp.stdout + rp.stderr).strip()


def audit_axioms(mod: str, thms: list[str], env: dict[str, str]) -> dict:
    checks = "\n".join(f"#print axioms {t}" for t in thms)
    src = f"import {mod}\n{checks}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    out = rp.stdout + rp.stderr
    if rp.returncode != 0:
        raise RuntimeError(f"axiom audit failed for {mod}: {out[:400]}")
    found: dict[str, list[str]] = {}
    bad = []
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.DOTALL):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found[name] = axs
        for a in axs:
            if a not in ALLOWED_AXIOMS:
                bad.append((name, a))
    if bad:
        raise RuntimeError(f"disallowed axioms in {mod}: {bad}")
    return {"checked": len(thms), "found": found, "clean": True}


def run_mut_check(name: str, src: str, env: dict[str, str]) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    assert rp.returncode != 0, f"MUTATION {name} UNEXPECTEDLY PASSED (rc=0)!"
    return {"mutation": name, "rc": rp.returncode, "rejected": True}


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = str(OLEAN)
    seen_dbj, seen_skel = load_seen_hashes()

    bridges = [
        {
            "mod": "Stage3PascalColSumBridge",
            "id": "STAGE3-WL11-PASCALCOL",
            "thms": [
                "Stage3PascalColSumBridge.binom_eq_msc05",
                "Stage3PascalColSumBridge.msc05_col_sum_pascal_step",
                "Stage3PascalColSumBridge.pascal_diag_and_col_sum",
            ],
            "mut_name": "mut_wl11_pascal_off_by_one",
            "mut_src": "import Stage3PascalColSumBridge\ntheorem bad (n k : Nat) : MinedFam76.sumBinomCol (k + 1) (n + 1) = MSC05_PascalRule.binom (n + 2) (k + 1) := by decide\n",
        },
        {
            "mod": "Stage3VietaDirichletBridge",
            "id": "STAGE3-WL12-VIETADIR",
            "thms": [
                "Stage3VietaDirichletBridge.dirichlet_ge_vieta_disc",
                "Stage3VietaDirichletBridge.dirichlet_excess_eq_midpoint_sq",
                "Stage3VietaDirichletBridge.dirichlet_shift_invariant",
            ],
            "mut_name": "mut_wl12_dirichlet_strict_flip",
            "mut_src": "import Stage3VietaDirichletBridge\ntheorem bad : 2 * MSC49_DiscreteEulerLagrange.dirichlet 0 1 2 < (0 + 2) * (0 + 2) - 4 * (0 * 2) := by unfold MSC49_DiscreteEulerLagrange.dirichlet; decide\n",
        },
        {
            "mod": "Stage3ManhattanEulerBridge",
            "id": "STAGE3-WL13-MANHEUL",
            "thms": [
                "Stage3ManhattanEulerBridge.baryStep4_preserves_euler",
                "Stage3ManhattanEulerBridge.baryStep4_l1_eq_24",
                "Stage3ManhattanEulerBridge.baryStep4_isometry",
            ],
            "mut_name": "mut_wl13_bary_l1_wrong_dist",
            "mut_src": "import Stage3ManhattanEulerBridge\ntheorem bad : MinedFam87.l1 ⟨4, 6, 4, 0⟩ (Stage3ManhattanEulerBridge.baryStep4 ⟨4, 6, 4, 0⟩) = 12 := by decide\n",
        },
        {
            "mod": "Stage3CoriolisMonoidBridge",
            "id": "STAGE3-WL14-CORIOLIS",
            "thms": [
                "Stage3CoriolisMonoidBridge.coriolis_mat_zero_work",
                "Stage3CoriolisMonoidBridge.coriolis_mat_det_sq",
                "Stage3CoriolisMonoidBridge.rotation_preserves_coriolis_det",
            ],
            "mut_name": "mut_wl14_coriolis_sign_flip_nonzero",
            "mut_src": "import Stage3CoriolisMonoidBridge\ntheorem bad (f vx vy : Int) : vx * (f * vy) + vy * (f * vx) = 0 := by omega\n",
        },
        {
            "mod": "Stage3HadamardBalanceBridge",
            "id": "STAGE3-WL15-HADBAL",
            "thms": [
                "Stage3HadamardBalanceBridge.fluxMat_det_zero",
                "Stage3HadamardBalanceBridge.detailed_balance_hadamard",
                "Stage3HadamardBalanceBridge.detailed_balance_hadamard_exact",
            ],
            "mut_name": "mut_wl15_hadamard_drop_det_zero",
            "mut_src": "import Stage3HadamardBalanceBridge\ntheorem bad : MinedFam7LinearAlgebra.det2 (Stage3HadamardBalanceBridge.fluxMat 1 1 2 1) = 0 := by unfold MinedFam7LinearAlgebra.det2 Stage3HadamardBalanceBridge.fluxMat; decide\n",
        },
    ]

    bridge_results = []
    new_dbj: set[str] = set()
    new_skel: set[str] = set()

    for b in bridges:
        mod = b["mod"]
        src_p = S3 / f"{mod}.lean"
        rc, out = compile_mod(mod, src_p, env)
        if rc != 0 or out:
            print(f"COMPILE_FAIL {mod} rc={rc}:\n{out}")
            return 1
        ax = audit_axioms(mod, b["thms"], env)
        short_thms = [t.split(".", 1)[1] for t in b["thms"]]
        ok_d, dbj_map, err_d = hr.extract_debruijn_hashes(mod, short_thms, env)
        if not ok_d:
            raise RuntimeError(f"extract_debruijn_hashes failed for {mod}: {err_d}")
        ok_s, skel_map, err_s = hr.extract_skeleton_hashes(mod, short_thms, env)
        if not ok_s:
            raise RuntimeError(f"extract_skeleton_hashes failed for {mod}: {err_s}")
        dbj = list(dbj_map.values())
        skel = list(skel_map.values())
        dbj_overlap = [h for h in dbj if h in seen_dbj or h in new_dbj]
        assert not dbj_overlap, f"DBJ overlap in {mod}: {dbj_overlap}"
        new_dbj.update(dbj)
        new_skel.update(skel)
        mut = run_mut_check(b["mut_name"], b["mut_src"], env)
        bridge_results.append({
            "id": b["id"],
            "module": mod,
            "sha256": sha256_file(src_p),
            "theorems": len(b["thms"]),
            "axioms_clean": ax["clean"],
            "debruijn_hashes": dbj_map,
            "skeleton_hashes": skel_map,
            "debruijn_count": len(dbj),
            "skeleton_count": len(skel),
            "dbj_overlap_count": len(dbj_overlap),
            "mutation": mut,
        })
        print(f"OK {mod}: thms={len(b['thms'])} dbj={len(dbj)} skel={len(skel)} mut_rc={mut['rc']}")

    # Compile & audit Stage3SuperCapstone30 and SuperGrandCapstone173
    cap30_p = S3 / "Stage3SuperCapstone30.lean"
    rc, out = compile_mod("Stage3SuperCapstone30", cap30_p, env)
    if rc != 0 or out:
        print(f"COMPILE_FAIL Stage3SuperCapstone30 rc={rc}:\n{out}")
        return 1
    cap30_ax = audit_axioms("Stage3SuperCapstone30", ["Stage3SuperCapstone30.stage3AllStrata30_length"], env)
    cap30_mut = run_mut_check(
        "mut_cap30_length_29",
        "import Stage3SuperCapstone30\ntheorem bad : Stage3SuperCapstone30.stage3AllStrata30.length = 29 := rfl\n",
        env,
    )
    print(f"OK Stage3SuperCapstone30: strata=30 mut_rc={cap30_mut['rc']}")

    grand173_p = S3 / "SuperGrandCapstone173.lean"
    rc, out = compile_mod("SuperGrandCapstone173", grand173_p, env)
    if rc != 0 or out:
        print(f"COMPILE_FAIL SuperGrandCapstone173 rc={rc}:\n{out}")
        return 1
    grand173_ax = audit_axioms(
        "SuperGrandCapstone173",
        ["SuperGrandCapstone173.grandAllStrata173_length", "SuperGrandCapstone173.grandAllStrata173_split"],
        env,
    )
    grand173_mut = run_mut_check(
        "mut_grand173_length_172",
        "import SuperGrandCapstone173\ntheorem bad : SuperGrandCapstone173.grandAllStrata173.length = 172 := by decide\n",
        env,
    )
    print(f"OK SuperGrandCapstone173: strata=173 mut_rc={grand173_mut['rc']}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.247-STAGE3-CAP30-GRAND173",
        "bridges_added": 5,
        "total_stage3_bridges": 22,
        "total_stage3_strata": 30,
        "total_grand_strata": 173,
        "new_theorems_audited": sum(r["theorems"] for r in bridge_results),
        "mutations_rejected": len(bridge_results) + 2,
        "bridge_results": bridge_results,
        "cap30": {
            "sha256": sha256_file(cap30_p),
            "axioms_clean": cap30_ax["clean"],
            "mutation": cap30_mut,
        },
        "grand173": {
            "sha256": sha256_file(grand173_p),
            "axioms_clean": grand173_ax["clean"],
            "mutation": grand173_mut,
        },
        "all_ok": True,
    }
    rec_p = S3 / "stage3_cap30_receipt.json"
    rec_p.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"STAGE3_CAP30_GRAND173_OK: sha256={sha256_file(rec_p)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
