#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.13):
Deep `Odometer` Modular Carry Semantics (`val n (incDigits n l) = (val n l + 1) % n^|l|`)
& `n = 0` Base Boundary Counterexample.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 204 locked files in GLOBAL-MANIFEST-204.json + 3 WP 9.12 runners (207 total)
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
MANIFEST_204_PATH = HERE / "GLOBAL-MANIFEST-204.json"
CORPUS_V3_XD = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_cross_domain_v3")
MAIN_LEAN = CORPUS_V3_XD / "odometer_carry_semantics.lean"
RECEIPTS_OUT = HERE / "dtbr_wp613_odometer_mod_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP912_FILES = ("GLOBAL-MANIFEST-204.json", "verify_all_204.py", "Makefile.all204")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_207() -> dict[str, str]:
    manifest = json.loads(MANIFEST_204_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 204-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP912_FILES:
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


def inc_digits(n: int, digits: list[int]) -> list[int]:
    if not digits:
        return []
    d, *ds = digits
    if d + 1 < n:
        return [d + 1, *ds]
    return [0, *inc_digits(n, ds)]


def val_digits(n: int, digits: list[int]) -> int:
    total = 0
    for i, d in enumerate(digits):
        total += d * (n ** i)
    return total


def run_suite() -> dict:
    pre = snapshot_locked_207()
    CORPUS_V3_XD.mkdir(parents=True, exist_ok=True)
    src = MAIN_LEAN.read_text(encoding="utf-8")
    mod_sha = sha256_text(src)

    theorems = [
        "DTBRCrossDomainWP613.val_lt_pow",
        "DTBRCrossDomainWP613.val_incDigits_mod",
        "DTBRCrossDomainWP613.incDigits_zero_base_counterexample",
    ]
    checks = {t: lean_verify(MAIN_LEAN, src, t) for t in theorems}

    # Negative control: dropping `% n ^ l.length` must be rejected by Lean 4 (rc != 0)
    bad_src = src.replace("end DTBRCrossDomainWP613", """
theorem bad_val_incDigits_no_mod : val 2 (incDigits 2 [1]) = val 2 [1] + 1 := by
  decide

end DTBRCrossDomainWP613
""")
    bad_path = CORPUS_V3_XD / "cand_bad_odometer_no_mod.lean"
    bad_path.write_text(bad_src, encoding="utf-8")
    bad_check = lean_verify(bad_path, bad_src, "DTBRCrossDomainWP613.bad_val_incDigits_no_mod")

    # Exhaustive exact integer sweep over bases {2, 3, 4} and lengths {1, 2, 3}
    sweep_rows = 0
    sweep_ok = True
    for base in (2, 3, 4):
        for length in (1, 2, 3):
            mod = base ** length
            for v in range(mod):
                tmp = v
                digits = []
                for _ in range(length):
                    digits.append(tmp % base)
                    tmp //= base
                if val_digits(base, inc_digits(base, digits)) != (v + 1) % mod:
                    sweep_ok = False
                sweep_rows += 1

    post = snapshot_locked_207()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.13 run!"

    all_ok = (
        all(v["lean_rc"] == 0 and v["axioms_ok"] for v in checks.values())
        and (bad_check["lean_rc"] != 0)
        and sweep_ok
        and (pre == post)
    )
    seq_digest = sha256_text("\n".join([
        f"main:{mod_sha}",
        *[f"{t}:{v['lean_rc']}:{v['axioms_ok']}" for t, v in checks.items()],
        f"bad_no_mod:{sha256_text(bad_src)}:{bad_check['lean_rc']}",
        f"sweep:{sweep_rows}:{sweep_ok}",
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.13",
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
        "bad_no_mod_control": {"lean_file": str(bad_path), "lean_sha256": sha256_text(bad_src), **bad_check},
        "exhaustive_sweep_rows": sweep_rows,
        "exhaustive_sweep_ok": sweep_ok,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.13: Deep Odometer Modular Carry Semantics)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| check | lean_rc | axioms_ok | expected |")
    print("|---|---:|---|---|")
    for t, v in res["theorems"].items():
        print(f"| {t} | {v['lean_rc']} | {v['axioms_ok']} | admitted |")
    bc = res["bad_no_mod_control"]
    print(f"| bad_val_incDigits_no_mod | {bc['lean_rc']} | {bc['axioms_ok']} | rejected (rc!=0) |")
    print()
    print(f"Exhaustive exact sweep rows (b in {{2,3,4}}, len in {{1,2,3}}): {res['exhaustive_sweep_rows']} ok={res['exhaustive_sweep_ok']}")
    print(f"Protected files (204+WP9.12) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
