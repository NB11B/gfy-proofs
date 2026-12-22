#!/usr/bin/env python3
"""Work Package 9.5: Idempotent global regression gate over all 91 locked artifacts.

Stages (zero on-disk mutation on locked files):
  1. Global SHA-256 Lock Check (91/91 files in GLOBAL-MANIFEST-91.json).
  2. Prior 66-file Gate (python3 verify_all_66.py).
  3. Idempotent WP 7.7 Live Replay (proofevolve_corpus_scale_harness.py redirected to tmpdir).
  4. WP 8.6 Receipt Check (intrinsic_splice_native_receipts.json).
  5. WP 8.7 Receipt Check (intrinsic_splice_native_margin_receipts.json).
  6. WP 8.8 Receipt Check (intrinsic_splice_native_det_receipts.json).
  7. WP 8.9 Receipt Check (intrinsic_splice_native_fixedred_receipts.json).

Note: Gate logic uses Python stdlib integers/strings/booleans only (zero floats).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-91.json"
WP89_MAKEFILE = HERE / "intrinsic_splice_native_fixedred" / "Makefile"
WP77_RECEIPT = HERE / "proofevolve_corpus_scale_receipts.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_global_sha() -> tuple[bool, str, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 91 or data.get("count") != 91:
        return (False, f"expected 91 entries, found {len(entries)}", "")
    bad = []
    wp89_mk_sha = ""
    for entry in entries:
        p = pathlib.Path(entry["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
            continue
        h = sha256_file(p)
        if p == WP89_MAKEFILE:
            wp89_mk_sha = h
        if h != entry["sha256"]:
            bad.append(f"MISMATCH:{p.name}")
    if bad:
        return (False, ", ".join(bad), wp89_mk_sha)
    return (True, "91/91 SHA-256 verified", wp89_mk_sha)


def stage_prior_66() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_66.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_66.py rc={res.returncode} (66/66 + 54-file + WP 7.4-7.6)")


def stage_wp77_idempotent() -> tuple[bool, str]:
    pre_sha = sha256_file(WP77_RECEIPT)
    with tempfile.TemporaryDirectory() as td:
        tmp_receipt = pathlib.Path(td) / "proofevolve_corpus_scale_receipts.json"
        tmp_corpus = pathlib.Path(td) / "proofevolve_scale_corpus"
        wrapper = (
            "import importlib.util, pathlib, sys\n"
            f"spec = importlib.util.spec_from_file_location('wp77', {str(HERE / 'proofevolve_corpus_scale_harness.py')!r})\n"
            "mod = importlib.util.module_from_spec(spec)\n"
            "sys.modules['wp77'] = mod\n"
            "spec.loader.exec_module(mod)\n"
            f"mod.RECEIPTS_OUT = pathlib.Path({str(tmp_receipt)!r})\n"
            f"mod.CORPUS_DIR = pathlib.Path({str(tmp_corpus)!r})\n"
            "raise SystemExit(mod.main())\n"
        )
        res = subprocess.run([sys.executable, "-c", wrapper], capture_output=True, text=True)
        post_sha = sha256_file(WP77_RECEIPT)
        unchanged = pre_sha == post_sha
        if not tmp_receipt.is_file():
            err = res.stderr.strip().splitlines()[-1] if res.stderr.strip() else "no stderr"
            return (False, f"rc={res.returncode}; temp receipt missing; locked_unchanged={unchanged}; err={err}")
        rec = json.loads(tmp_receipt.read_text(encoding="utf-8"))
        ok = (
            res.returncode == 0
            and unchanged
            and rec.get("all_ok") is True
            and rec.get("arm_a_admitted") == 14
            and rec.get("arm_b_admitted") == 20
            and rec["diamond_valid"]["closed"] is True
            and rec["diamond_valid"]["closed_nodes"] == 4
            and rec["diamond_valid"]["distinct_total"] == 4
            and rec["diamond_valid"]["rho"] == "1"
            and rec["diamond_valid"]["unfinished"] == 0
            and rec["distractors"]["dist_l_closed"] is False
            and rec["distractors"]["dist_r_closed"] is False
        )
        return (
            ok,
            f"rc={res.returncode}; Arm A 14/10, Arm B 20/24, V_diam_j=4/4, dist=0 false; locked_unchanged={unchanged}",
        )


def stage_wp86_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_receipts.json").read_text(encoding="utf-8"))
    rows = d.get("rows", [])
    rep = next((r for r in rows if r["arm"] == "repeat_pattern"), None)
    fails = sum(1 for r in rows if not r["parity"])
    ok = (
        len(rows) == 7
        and all(r["kv_trim_ok"] and r["omega_ok"] for r in rows)
        and rep is not None
        and rep["parity"] is True
        and fails == 6
    )
    return (ok, f"7/7 kv_trim_ok & omega_ok; repeat_pattern={rep['dtbr_tps'] if rep else 'n/a'} t/s PASS; {fails}/7 ungated catch")


def stage_wp87_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_margin_receipts.json").read_text(encoding="utf-8"))
    diags = d.get("diagnostics", [])
    rows = d.get("gated_rows", [])
    f1 = next((r for r in rows if r["arm"] == "forced_mismatch_len1"), None)
    f8 = next((r for r in rows if r["arm"] == "forced_mismatch_len8"), None)
    ok = (
        d.get("all_ok") is True
        and len(rows) == 7
        and all(r["parity"] and r["kv_trim_ok"] and r["omega_ok"] for r in rows)
        and all(x["fa_off_fixed"] is False for x in diags)
        and f1 is not None and f1["accepted_draft"] == 0
        and f8 is not None and f8["accepted_draft"] == 0
    )
    return (ok, "7/7 parity/kv/omega PASS; forced 0-accept clean; fa_off_fixed=False (7/7)")


def stage_wp88_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_det_receipts.json").read_text(encoding="utf-8"))
    modes = {m["mode"]: m for m in d.get("modes", [])}
    cuda_modes = [modes["cuda_default"], modes["force_mmq"], modes["force_cublas"]]
    divs_ref = [r["first_div_step"] for r in cuda_modes[0]["rows"]]
    ok = (
        len(modes) == 4
        and all(r["width1_fallbacks"] == 0 for m in modes.values() for r in m["rows"])
        and all(m["parity_pass_count"] == 0 for m in cuda_modes)
        and all([r["first_div_step"] for r in m["rows"]] == divs_ref for m in cuda_modes)
        and modes["cpu_ref_64"]["parity_pass_count"] == 5
    )
    return (ok, f"4 modes; width1_fallbacks=0; CUDA 0/7 identical divs {divs_ref}; CPU 5/7")


def stage_wp89_receipt() -> tuple[bool, str]:
    d = json.loads((HERE / "intrinsic_splice_native_fixedred_receipts.json").read_text(encoding="utf-8"))
    rows = d.get("rows", [])
    bs = [r.get("B") for r in rows]
    expected_bs = [1, 2, 4, 8, 16]
    ok = (
        d.get("all_ok") is True
        and d.get("width1_fallbacks") == 0
        and bs == expected_bs
        and all(
            r.get("fixedred_max_abs_diff") == 0
            and r.get("ulp_mismatches") == 0
            and r.get("omega_ok") is True
            and r.get("pass") is True
            and r.get("control_ulp_mismatches", 0) > 0
            for r in rows
        )
    )
    max_ctrl_ulp = max((r.get("control_ulp_mismatches", 0) for r in rows), default=0)
    return (
        ok,
        f"B={bs}; 0 ULP / max_abs_diff=0; width1_fallbacks=0; omega_ok=True; cublas max_ulp={max_ctrl_ulp}",
    )


def main() -> int:
    s1_ok, s1_detail, wp89_mk_sha = stage_global_sha()
    stages = [
        ("Global SHA-256 lock", (s1_ok, s1_detail)),
        ("Prior 66-file gate", stage_prior_66()),
        ("WP 7.7 idempotent replay", stage_wp77_idempotent()),
        ("WP 8.6 receipt check", stage_wp86_receipt()),
        ("WP 8.7 receipt check", stage_wp87_receipt()),
        ("WP 8.8 receipt check", stage_wp88_receipt()),
        ("WP 8.9 receipt check", stage_wp89_receipt()),
    ]
    all_ok = all(ok for _, (ok, _) in stages)
    print("GLOBAL REGRESSION GATE — 91 Locked Artifacts (WP 9.5)")
    print(f"WP 8.9 Makefile SHA-256: {wp89_mk_sha}")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    for name, (ok, detail) in stages:
        print(f"| {name} | {'PASS' if ok else 'FAIL'} | {detail} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
