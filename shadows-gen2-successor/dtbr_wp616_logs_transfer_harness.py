#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.16):
Cross-Domain Transfer — `3sum-apsp` `Logs.lean` (`log2`, `clog2`, `cbrtCeil`, `half`).

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 224 locked files in GLOBAL-MANIFEST-224.json + 3 WP 9.14 runners (227 total)
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_224_PATH = HERE / "GLOBAL-MANIFEST-224.json"
SRC_LOGS = pathlib.Path("/home/nb11bdev/Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/Logs.lean")
CORPUS_V4_XD = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_cross_domain_v4")
MAIN_LEAN = CORPUS_V4_XD / "logs_transfer.lean"
BAD_LEAN = CORPUS_V4_XD / "cand_bad_halfceil_underbound.lean"
RECEIPTS_OUT = HERE / "dtbr_wp616_logs_transfer_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP914_FILES = ("GLOBAL-MANIFEST-224.json", "verify_all_224.py", "Makefile.all224")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_227() -> dict[str, str]:
    manifest = json.loads(MANIFEST_224_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 224-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP914_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def lean_verify(lean_path: pathlib.Path, source: str, theorem_fqn: str) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    r_file = subprocess.run(
        [lean_cmd, str(lean_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    probe = source + f"\n#print axioms {theorem_fqn}\n"
    r_ax = subprocess.run(
        [lean_cmd, "--stdin"],
        input=probe,
        capture_output=True,
        text=True,
        timeout=30,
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


def run_suite() -> dict:
    pre = snapshot_locked_227()
    CORPUS_V4_XD.mkdir(parents=True, exist_ok=True)
    src = MAIN_LEAN.read_text(encoding="utf-8")
    src_orig_sha = sha256_text(SRC_LOGS.read_text(encoding="utf-8"))
    mod_sha = sha256_text(src)

    theorems = [
        "DTBRCrossDomainLogs.log2Time_step_conservation",
        "DTBRCrossDomainLogs.clog2Time_step_conservation",
        "DTBRCrossDomainLogs.cbrtCeilTime_step_conservation",
        "DTBRCrossDomainLogs.cbrt_succ_cube_le_8n",
        "DTBRCrossDomainLogs.halfCeil_bounds",
        "DTBRCrossDomainLogs.halfTime_le_linear",
    ]
    checks = {t: lean_verify(MAIN_LEAN, src, t) for t in theorems}

    # Negative control: false bound `h <= halfCeil h` fails at h=3 (3 <= 2 is false)
    bad_src = src.replace("end DTBRCrossDomainLogs", """
theorem bad_halfCeil_underbound : ∀ h : Nat, h ≤ halfCeil h := by
  intro h; unfold halfCeil; omega

end DTBRCrossDomainLogs
""")
    BAD_LEAN.write_text(bad_src, encoding="utf-8")
    bad_check = lean_verify(BAD_LEAN, bad_src, "DTBRCrossDomainLogs.bad_halfCeil_underbound")

    # Exact integer sweep across h in 0..64 and c in 1..16
    sweep_ok = True
    sweep_rows = 0
    for h in range(65):
        hc = (h + 1) // 2
        if not (h <= 2 * hc <= h + 1 and (10 * hc + 10) <= (10 * h + 20)):
            sweep_ok = False
        sweep_rows += 1
    for c in range(1, 17):
        n = c ** 3 + 1
        if not ((c + 1) ** 3 <= 8 * n):
            sweep_ok = False
        sweep_rows += 1

    post = snapshot_locked_227()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.16 run!"

    all_ok = (
        all(v["lean_rc"] == 0 and v["axioms_ok"] for v in checks.values())
        and (bad_check["lean_rc"] != 0)
        and sweep_ok
        and (pre == post)
    )
    seq_digest = sha256_text("\n".join([
        f"orig:{src_orig_sha}",
        f"transfer:{mod_sha}",
        *[f"{t}:{v['lean_rc']}:{v['axioms_ok']}" for t, v in checks.items()],
        f"bad_half:{sha256_text(bad_src)}:{bad_check['lean_rc']}",
        f"sweep:{sweep_rows}:{sweep_ok}",
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.16",
        "source_file": str(SRC_LOGS),
        "source_sha256": src_orig_sha,
        "main_lean_file": str(MAIN_LEAN),
        "main_lean_sha256": mod_sha,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "float_free": True,
        "rng_free": True,
        "omega_before": "1/1",
        "omega_resolved": "1/1" if all_ok else "0/1",
        "omega_unfinished": "0/1" if all_ok else "1/1",
        "omega_conserved": True,
        "locked_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "theorems": checks,
        "bad_halfceil_control": {"lean_file": str(BAD_LEAN), "lean_sha256": sha256_text(bad_src), **bad_check},
        "exact_sweep_rows": sweep_rows,
        "exact_sweep_ok": sweep_ok,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.16: 3sum-apsp Logs.lean Transfer)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| check | lean_rc | axioms_ok | expected |")
    print("|---|---:|---|---|")
    for t, v in res["theorems"].items():
        print(f"| {t} | {v['lean_rc']} | {v['axioms_ok']} | admitted |")
    bc = res["bad_halfceil_control"]
    print(f"| bad_halfCeil_underbound | {bc['lean_rc']} | {bc['axioms_ok']} | rejected (rc!=0) |")
    print()
    print(f"Exact sweep rows: {res['exact_sweep_rows']} ok={res['exact_sweep_ok']}")
    print(f"Protected files (224+WP9.14) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
