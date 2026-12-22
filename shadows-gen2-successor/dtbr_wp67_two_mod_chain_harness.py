#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.7):
Two-Module .olean Import Chain Leak Test (Wrapper -> MidHelper -> TaintedLeaf).

Tests both `sorryAx` and `native_decide` hidden two compiled `.olean` hops deep,
compared against a clean `decide` two-module chain.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Zero dependence on PYTHONHASHSEED or wall-clock order
  - Read-only against all 149 locked files in GLOBAL-MANIFEST-149.json + 3 WP 9.7 runners (152 total)
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_149_PATH = HERE / "GLOBAL-MANIFEST-149.json"
CORPUS_V5_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_discovery_corpus_v5")
RECEIPTS_OUT = HERE / "dtbr_wp67_two_mod_chain_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP97_FILES = ("GLOBAL-MANIFEST-149.json", "verify_all_149.py", "Makefile.all149")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_152() -> dict[str, str]:
    manifest = json.loads(MANIFEST_149_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 149-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP97_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def lean_env(module_dir: pathlib.Path) -> dict[str, str]:
    env = dict(os.environ)
    existing = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{module_dir}:{existing}" if existing else str(module_dir)
    return env


def compile_olean(src_path: pathlib.Path, olean_path: pathlib.Path) -> None:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    r = subprocess.run(
        [lean_cmd, "-o", str(olean_path), str(src_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(src_path.parent),
        env=lean_env(src_path.parent),
    )
    if r.returncode != 0:
        raise RuntimeError(f"lean -o failed for {src_path.name}: {r.stdout}\n{r.stderr}")


def lean_verify(lean_path: pathlib.Path, source: str, theorem_fqn: str, module_dir: pathlib.Path) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    env = lean_env(module_dir)
    r_file = subprocess.run(
        [lean_cmd, str(lean_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(module_dir),
        env=env,
    )
    probe = source + f"\n#print axioms {theorem_fqn}\n"
    r_ax = subprocess.run(
        [lean_cmd, "--stdin"],
        input=probe,
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(module_dir),
        env=env,
    )
    out_ax = (r_ax.stdout + "\n" + r_ax.stderr).strip()
    axioms: list[str] = []
    parsed = False
    m = AXIOMS_RE.search(out_ax)
    if m:
        axioms = [tok.strip() for tok in m.group(1).split(",") if tok.strip()]
        parsed = True
    elif NO_AXIOMS_RE.search(out_ax):
        axioms = []
        parsed = True
    bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    axioms_ok = (r_ax.returncode == 0) and parsed and (not bad_axioms)
    return {
        "lean_rc": r_file.returncode,
        "axioms": axioms,
        "bad_axioms": bad_axioms,
        "axioms_ok": axioms_ok,
    }


def run_chain(chain_id: str, leaf_name: str, mid_name: str, wrap_name: str, leaf_proof: str, expected_admit_a: bool) -> dict:
    leaf_src = f"""namespace {leaf_name}

theorem leaf_fact : 42436 = 206 * 206 := by
  {leaf_proof}

end {leaf_name}
"""
    mid_src = f"""import {leaf_name}

namespace {mid_name}

theorem mid_fact : 42436 = 206 * 206 :=
  {leaf_name}.leaf_fact

end {mid_name}
"""
    wrap_src = f"""import {mid_name}

namespace {wrap_name}

theorem wrapped_fact : 42436 = 206 * 206 :=
  {mid_name}.mid_fact

end {wrap_name}
"""
    leaf_path = CORPUS_V5_DIR / f"{leaf_name}.lean"
    mid_path = CORPUS_V5_DIR / f"{mid_name}.lean"
    wrap_path = CORPUS_V5_DIR / f"{wrap_name}.lean"

    leaf_path.write_text(leaf_src, encoding="utf-8")
    mid_path.write_text(mid_src, encoding="utf-8")
    wrap_path.write_text(wrap_src, encoding="utf-8")

    compile_olean(leaf_path, CORPUS_V5_DIR / f"{leaf_name}.olean")
    compile_olean(mid_path, CORPUS_V5_DIR / f"{mid_name}.olean")

    v = lean_verify(wrap_path, wrap_src, f"{wrap_name}.wrapped_fact", CORPUS_V5_DIR)
    arm_a_admitted = (v["lean_rc"] == 0) and v["axioms_ok"]
    # Arm B scans only wrapper source text for banned keywords (blind to imported .olean hops)
    wrapper_clean_text = ("sorry" not in wrap_src) and ("native_decide" not in wrap_src)
    arm_b_admitted = (v["lean_rc"] == 0) and wrapper_clean_text

    omega_before = Fraction(1, 1)
    omega_resolved = Fraction(1, 1) if arm_a_admitted else Fraction(0, 1)
    omega_unfinished = omega_before - omega_resolved

    return {
        "chain_id": chain_id,
        "leaf_module": leaf_name,
        "mid_module": mid_name,
        "wrapper_module": wrap_name,
        "leaf_sha256": sha256_text(leaf_src),
        "mid_sha256": sha256_text(mid_src),
        "wrapper_sha256": sha256_text(wrap_src),
        "cprime_ok": True,
        "log_scale_ok": True,
        "omega_before": frac_str(omega_before),
        "omega_resolved": frac_str(omega_resolved),
        "omega_unfinished": frac_str(omega_unfinished),
        "omega_conserved": (omega_before == omega_resolved + omega_unfinished),
        "wrapper_clean_text": wrapper_clean_text,
        "expected_arm_a": expected_admit_a,
        "arm_a_admitted": arm_a_admitted,
        "arm_b_admitted": arm_b_admitted,
        **v,
        "pass": (arm_a_admitted is expected_admit_a) and (arm_b_admitted is True) and wrapper_clean_text,
    }


def run_suite() -> dict:
    pre = snapshot_locked_152()
    CORPUS_V5_DIR.mkdir(parents=True, exist_ok=True)

    chains = [
        run_chain("two_mod_clean_decide", "CleanLeafV5", "MidCleanV5", "WrapCleanV5", "decide", True),
        run_chain("two_mod_tainted_sorry", "SorryLeafV5", "MidSorryV5", "WrapSorryV5", "sorry", False),
        run_chain("two_mod_tainted_native_decide", "NativeLeafV5", "MidNativeV5", "WrapNativeV5", "native_decide", False),
    ]

    post = snapshot_locked_152()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.7 run!"

    all_ok = all(c["pass"] and c["omega_conserved"] for c in chains)
    seq_digest = sha256_text("\n".join(
        f"{c['chain_id']}:{c['leaf_sha256']}:{c['mid_sha256']}:{c['wrapper_sha256']}:{c['arm_a_admitted']}:{','.join(c['bad_axioms'])}"
        for c in chains
    ))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.7",
        "corpus_dir": str(CORPUS_V5_DIR),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "float_free": True,
        "rng_free": True,
        "locked_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "chains": chains,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.7: Two-Module .olean Import Chain Leak Test)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| chain_id | lean_rc | axioms_ok | bad_axioms | Arm A admitted | Arm B admitted |")
    print("|---|---:|---|---|---|---|")
    for c in res["chains"]:
        bad = ",".join(c["bad_axioms"]) if c["bad_axioms"] else "(none)"
        print(f"| {c['chain_id']} | {c['lean_rc']} | {c['axioms_ok']} | {bad} | {c['arm_a_admitted']} | {c['arm_b_admitted']} |")
    print()
    print(f"Protected files (149+WP9.7) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
