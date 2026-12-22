#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Cross-Check: C' retained-fraction parity.

Cross-checks BOTH C' entrypoints read-only without modifying any prior artifact:
  1. Frozen standalone binary: /home/nb11bdev/Work/cprime-standalone/cprime
     (format cprime-language-0b2-draft-3, fraction_profile='retained')
  2. Live C' compiler: /home/nb11bdev/Work/cprime/cprime.py
     (exact fractional dialect, Phase 1 -> GNU C11)

Verifies:
  - Unreduced (num, den) preservation for RDBDB (2/2), B (1/1), and 2/6 vs 1/3
    (no premature GCD reduction or float fallback).
  - Exact rational parity against Python fractions.Fraction across all three
    Phase 5 upstream roots (sep_zero, series_tail, arctan_rem).
  - Pre == post SHA-256 integrity of all 13 prior locked files.
"""

from __future__ import annotations

import hashlib
import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
CPRIME_STANDALONE = pathlib.Path("/home/nb11bdev/Work/cprime-standalone/cprime")
CPRIME_LIVE_PY = pathlib.Path("/home/nb11bdev/Work/cprime/cprime.py")
CPRIME_TWO_SIXTHS = pathlib.Path("/home/nb11bdev/Work/cprime/corpus/two_sixths.cprime")

LOCKED_HASHES: dict[str, str] = {
    "SHADOWS-SPACE-001-index.md": "657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a",
    "SHADOWS-SPACE-001-phase1-rational.md": "5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5",
    "SHADOWS-SPACE-001-phase2-composition.md": "8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59",
    "SHADOWS-SPACE-001-phase3-analytic.md": "ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8",
    "SHADOWS-SPACE-001-phase4-regimes.md": "608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d",
    "SHADOWS-SPACE-001-phase5-sep-zero.md": "d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e",
    "ext_sep_zero_test.py": "ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009",
    "SHADOWS-SPACE-001-phase5-composition-ext.md": "4f25028858a4cf39888cea58f26db21276dba36c1213e253fe82d5e4d27be3e9",
    "ext_composition_test.py": "430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e",
    "SHADOWS-SPACE-001-phase5-series-tail.md": "c9d71ff724b9d9670b01e099853281137c7ffd4c8d11e132b0657acd9de33fbe",
    "ext_series_tail_test.py": "5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94",
    "SHADOWS-SPACE-001-phase5-arctan-rem.md": "6b31de2940d72528429815ff31774931df117ff72674b47bf434d0cbdab6c266",
    "ext_arctan_rem_test.py": "960a2ecb9b841a79a3e2bce8073c5a59f0b76e67b84e9d5f0f334e4c41ee4587",
}

STANDALONE_PROGRAM = """\
int main(void){
 // Unreduced retained pairs: 2/6 vs 1/3, and RDBDB (2/2) vs B (1/1)
 ratio a=2/6;
 ratio b=1/3;
 ratio rdbdb=2/2;
 ratio b1=1/1;
 print(numerator(a)); print(denominator(a));
 print(value_equal(a,b)); print(representation_equal(a,b)); print(construction_equal(a,b));
 print(numerator(rdbdb)); print(denominator(rdbdb));
 print(numerator(b1)); print(denominator(b1));
 print(value_equal(rdbdb,b1)); print(representation_equal(rdbdb,b1));
 // Phase 5 root 1 (sep_zero): E3.norm, E4.norm.cosine, E4.norm.cosh, non-axis norm.lo
 print(normalize(4/1));
 print(normalize(289/324));
 print(normalize(42436/40401));
 print(normalize(1/4));
 // Phase 5 root 2 (series_tail): exp(1) 2-term, 3-term width, diffs, ln(2)
 print(normalize(5/2 + 2/9));
 print(normalize(87/32 - 8/3));
 print(normalize(5/96 - 1/10));
 print(normalize(5/96 - 1/1000));
 print(normalize(25/36));
 // Phase 5 root 3 (arctan_rem): 1-term & 2-term pi_bound, widths, diffs
 print(normalize(505/162));
 print(normalize(10/3 - 505/162));
 print(normalize(35/162 - 1));
 print(normalize(35/162 - 1/10));
 print(normalize(6115/1944 - 505/162));
 return 0;
}
"""

LIVE_PARITY_PROGRAM = """\
// Live C' exact-rational parity probe (no floats, unreduced tick granularity preserved)
measure rdbdb = ticks(2, 1 / 2);
measure b1 = ticks(1, 1);
print(value(rdbdb));
print(value(b1));
print(value(rdbdb) == value(b1));
measure rdbdb_s = spend(rdbdb);
measure b1_s = spend(b1);
print(value(rdbdb_s));
print(value(b1_s));
print(value(rdbdb_s) == value(b1_s));
print(289 / 324);
print(42436 / 40401);
print(5 / 2 + 2 / 9);
print(5 / 96 - 1 / 10);
print(5 / 96 - 1 / 1000);
print(10 / 3 - 505 / 162);
print(35 / 162 - 1 / 10);
print(6115 / 1944 - 505 / 162);
"""


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_locked_hashes() -> dict[str, str]:
    actual: dict[str, str] = {}
    for name, expected in LOCKED_HASHES.items():
        digest = sha256_file(HERE / name)
        if digest != expected:
            raise AssertionError(f"READ-ONLY VIOLATION on {name}: expected {expected}, got {digest}")
        actual[name] = digest
    return actual


def _norm_bool(s: str) -> str:
    t = s.strip().lower()
    if t in ("1", "true"):
        return "true"
    if t in ("0", "false"):
        return "false"
    return t


def _norm_rat(s: str) -> str:
    return str(Q(s.strip()))


def run_standalone_parity(tmp: pathlib.Path) -> list[str]:
    src = tmp / "parity_standalone.cprime"
    exe = tmp / "parity_standalone"
    src.write_text(STANDALONE_PROGRAM, encoding="utf-8")
    subprocess.run([str(CPRIME_STANDALONE), str(src), "-o", str(exe)], check=True, capture_output=True, text=True)
    res = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    return [ln.strip() for ln in res.stdout.strip().splitlines() if ln.strip()]


def run_live_cprime(src_path: pathlib.Path, tmp: pathlib.Path, stem: str) -> list[str]:
    c_out = tmp / f"{stem}.c"
    exe = tmp / stem
    runtime_inc = "/home/nb11bdev/Work/cprime/src/cprime/runtime"
    subprocess.run([sys.executable, str(CPRIME_LIVE_PY), str(src_path), "-o", str(c_out)], check=True, capture_output=True, text=True)
    subprocess.run(["cc", "-O2", f"-I{runtime_inc}", str(c_out), "-o", str(exe), "-lgmp"], check=True, capture_output=True, text=True)
    res = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    return [ln.strip() for ln in res.stdout.strip().splitlines() if ln.strip()]


def run_all_checks() -> list[tuple[str, str, str, bool]]:
    rows: list[tuple[str, str, str, bool]] = []

    def record(case: str, expected: str, observed: str, ok: bool) -> None:
        rows.append((case, expected, observed, ok))

    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)

        # --- 1. Frozen standalone C' retained-fraction & root parity ---
        sa_out = run_standalone_parity(tmp)
        exp_sa = [
            "2", "6", "true", "false", "false",   # 2/6 vs 1/3
            "2", "2", "1", "1", "true", "false",  # RDBDB (2/2) vs B (1/1)
            "4", "289/324", "42436/40401", "1/4", # sep_zero
            "49/18", "5/96", "-23/480", "613/12000", "25/36", # series_tail
            "505/162", "35/162", "-127/162", "47/405", "55/1944", # arctan_rem
        ]
        assert len(sa_out) == len(exp_sa), f"standalone line count {len(sa_out)} != {len(exp_sa)}: {sa_out}"

        ok_26 = sa_out[0:2] == ["2", "6"] and _norm_bool(sa_out[2]) == "true" and _norm_bool(sa_out[3]) == "false" and _norm_bool(sa_out[4]) == "false"
        record("Standalone C': 2/6 vs 1/3 unreduced", "num=2,den=6,val=T,rep=F,ctor=F", ",".join(sa_out[0:5]), ok_26)

        ok_rb = sa_out[5:9] == ["2", "2", "1", "1"] and _norm_bool(sa_out[9]) == "true" and _norm_bool(sa_out[10]) == "false"
        record("Standalone C': RDBDB (2/2) vs B (1/1)", "2/2 vs 1/1,val=T,rep=F", ",".join(sa_out[5:11]), ok_rb)

        ok_sep = [_norm_rat(x) for x in sa_out[11:15]] == exp_sa[11:15]
        record("Standalone C': sep_zero parity (4 exact Q)", ",".join(exp_sa[11:15]), ",".join(sa_out[11:15]), ok_sep)

        ok_ser = [_norm_rat(x) for x in sa_out[15:20]] == exp_sa[15:20]
        record("Standalone C': series_tail parity (5 exact Q)", ",".join(exp_sa[15:20]), ",".join(sa_out[15:20]), ok_ser)

        ok_arc = [_norm_rat(x) for x in sa_out[20:25]] == exp_sa[20:25]
        record("Standalone C': arctan_rem parity (5 exact Q)", ",".join(exp_sa[20:25]), ",".join(sa_out[20:25]), ok_arc)

        # --- 2. Live C' corpus/two_sixths.cprime ---
        live_26 = run_live_cprime(CPRIME_TWO_SIXTHS, tmp, "two_sixths")
        ok_l26 = (
            len(live_26) == 6
            and _norm_rat(live_26[0]) == "1/3"
            and _norm_rat(live_26[1]) == "1/3"
            and _norm_bool(live_26[2]) == "true"
            and _norm_rat(live_26[3]) == "1/6"
            and _norm_rat(live_26[4]) == "0"
            and _norm_bool(live_26[5]) == "false"
        )
        record(
            "Live C': corpus/two_sixths.cprime",
            "1/3,1/3,T then spend -> 1/6,0,F",
            ",".join(live_26),
            ok_l26,
        )

        # --- 3. Live C' RDBDB (2/2) vs B (1/1) + Phase 5 root parity ---
        live_src = tmp / "parity_live.cprime"
        live_src.write_text(LIVE_PARITY_PROGRAM, encoding="utf-8")
        live_out = run_live_cprime(live_src, tmp, "parity_live")
        exp_live_q = ["289/324", "42436/40401", "49/18", "-23/480", "613/12000", "35/162", "47/405", "55/1944"]
        ok_lrb = (
            len(live_out) == 14
            and _norm_rat(live_out[0]) == "1"
            and _norm_rat(live_out[1]) == "1"
            and _norm_bool(live_out[2]) == "true"
            and _norm_rat(live_out[3]) == "1/2"
            and _norm_rat(live_out[4]) == "0"
            and _norm_bool(live_out[5]) == "false"
        )
        record(
            "Live C': RDBDB ticks(2,1/2) vs B ticks(1,1)",
            "1,1,T then spend -> 1/2,0,F",
            ",".join(live_out[0:6]),
            ok_lrb,
        )
        ok_lq = [_norm_rat(x) for x in live_out[6:14]] == exp_live_q
        record(
            "Live C': Phase 5 root parity (8 exact Q)",
            ",".join(exp_live_q),
            ",".join(live_out[6:14]),
            ok_lq,
        )

    return rows


def main() -> int:
    pre = verify_locked_hashes()
    rows = run_all_checks()
    post = verify_locked_hashes()
    assert pre == post, "Locked file hash changed during execution"

    all_ok = all(ok for _, _, _, ok in rows)
    print("Cross-check: C' retained-fraction parity (standalone + live)")
    print(f"Checks: {sum(1 for _, _, _, ok in rows if ok)}/{len(rows)} passed")
    print()
    print("| Test Case | Expected | Observed | Result |")
    print("|---|---|---|---|")
    for case, expected, observed, ok in rows:
        print(f"| {case} | {expected} | {observed} | {'PASS' if ok else 'FAIL'} |")
    print()
    print("Read-only SHA-256 verification (pre == post):")
    for name, digest in post.items():
        print(f"  {digest}  {name}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
