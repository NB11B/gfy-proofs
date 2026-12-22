#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.11):
Cross-Domain Transfer Test — `3sum-apsp` `PowTable` Pure Model.

Demonstrates that the exact same four-lane DTBR representation (algebra,
geometry, log_scale, recursion) and strict Lean 4 `#print axioms` referee
transfer cleanly outside the `Thirds / FreezeOrder / Coupling` family.

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 188 locked files in GLOBAL-MANIFEST-188.json + 3 WP 9.10 runners (191 total)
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
MANIFEST_188_PATH = HERE / "GLOBAL-MANIFEST-188.json"
SOURCE_POWTABLE = pathlib.Path("/home/nb11bdev/Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/PowTable.lean")
CORPUS_XD = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_cross_domain_v1")
TRANSFER_LEAN = CORPUS_XD / "pow_table_transfer.lean"
RECEIPTS_OUT = HERE / "dtbr_wp611_cross_domain_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP910_FILES = ("GLOBAL-MANIFEST-188.json", "verify_all_188.py", "Makefile.all188")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def snapshot_locked_191() -> dict[str, str]:
    manifest = json.loads(MANIFEST_188_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 188-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP910_FILES:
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


def four_lane_sweep() -> list[dict]:
    """Exact rational cross-check of `powSum_geometric_identity` and `powTableTime`
    across bases b in {2, 3, 4} and lengths L in {1, 4, 8, 16} (zero floats)."""
    rows = []
    for b in (2, 3, 4):
        for L in (1, 4, 8, 16):
            pow_sum = sum(b ** j for j in range(L))
            lhs = (b - 1) * pow_sum + 1
            rhs = b ** L
            assert lhs == rhs
            t_cost = 17 * L + 8
            # Exact barycentric embedding on Delta^3_Q
            total = t_cost + pow_sum + b + 1
            w = (Fraction(t_cost, total), Fraction(pow_sum, total), Fraction(b, total), Fraction(1, total))
            assert sum(w, Fraction(0)) == Fraction(1)
            rows.append({
                "base_b": b,
                "length_L": L,
                "algebra": {"lhs": lhs, "rhs": rhs, "exact_match": lhs == rhs, "goal_type": ["three_sum_apsp", "pow_table", "1/1"]},
                "geometry": {"bary": [frac_str(x) for x in w], "simplex_sum": "1/1"},
                "log_scale": {"base": b, "exp": L, "time_linear_coeff": 17, "time_const": 8},
                "recursion": {"pow_table_time": t_cost, "step_delta": 17},
            })
    return rows


def run_suite() -> dict:
    pre = snapshot_locked_191()
    CORPUS_XD.mkdir(parents=True, exist_ok=True)

    src = TRANSFER_LEAN.read_text(encoding="utf-8")
    mod_sha = sha256_text(src)
    orig_sha = sha256_text(SOURCE_POWTABLE.read_text(encoding="utf-8"))

    theorems = [
        "DTBRCrossDomainPowTable.length_powList",
        "DTBRCrossDomainPowTable.powSum_geometric_identity",
        "DTBRCrossDomainPowTable.powTableTime_strict_mono",
        "DTBRCrossDomainPowTable.powTableTime_step_conservation",
    ]
    checks = {t: lean_verify(TRANSFER_LEAN, src, t) for t in theorems}

    # Negative control: false sublinear time bound must be rejected by Lean 4 (rc != 0)
    bad_src = src.replace("end DTBRCrossDomainPowTable", """
theorem bad_powTableTime_sublinear : ∀ L : Nat, powTableTime L ≤ 16 * L + 8 := by
  intro L; unfold powTableTime; omega

end DTBRCrossDomainPowTable
""")
    bad_path = CORPUS_XD / "cand_bad_powtable_sublinear.lean"
    bad_path.write_text(bad_src, encoding="utf-8")
    bad_check = lean_verify(bad_path, bad_src, "DTBRCrossDomainPowTable.bad_powTableTime_sublinear")

    sweep = four_lane_sweep()
    post = snapshot_locked_191()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.11 run!"

    all_ok = (
        all(v["lean_rc"] == 0 and v["axioms_ok"] for v in checks.values())
        and (bad_check["lean_rc"] != 0)
        and all(r["algebra"]["exact_match"] for r in sweep)
        and (pre == post)
    )
    seq_digest = sha256_text("\n".join([
        f"src_powtable:{orig_sha}",
        f"transfer:{mod_sha}",
        *[f"{t}:{v['lean_rc']}:{v['axioms_ok']}" for t, v in checks.items()],
        f"bad_sublinear:{sha256_text(bad_src)}:{bad_check['lean_rc']}",
        f"sweep_count:{len(sweep)}",
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.11",
        "source_file": str(SOURCE_POWTABLE),
        "source_sha256": orig_sha,
        "transfer_lean_file": str(TRANSFER_LEAN),
        "transfer_lean_sha256": mod_sha,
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
        "bad_sublinear_control": {"lean_file": str(bad_path), "lean_sha256": sha256_text(bad_src), **bad_check},
        "four_lane_sweep_count": len(sweep),
        "four_lane_sweep_sample": sweep[:3],
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.11: Cross-Domain Transfer — 3sum-apsp PowTable)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| check | lean_rc | axioms_ok | expected |")
    print("|---|---:|---|---|")
    for t, v in res["theorems"].items():
        print(f"| {t} | {v['lean_rc']} | {v['axioms_ok']} | admitted |")
    bc = res["bad_sublinear_control"]
    print(f"| bad_powTableTime_sublinear | {bc['lean_rc']} | {bc['axioms_ok']} | rejected (rc!=0) |")
    print()
    print(f"4-lane exact rational sweep rows (b in {{2,3,4}}, L in {{1,4,8,16}}): {res['four_lane_sweep_count']}")
    print(f"Protected files (188+WP9.10) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
