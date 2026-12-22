#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Extension (Work Package 5.4): branch bit.

External downstream extension outside the frozen D/T/B/R set. Satisfies the
six-condition Phase 4 extension gate with all three upstream roots explicitly
declared as named host inputs:
  - sep_zero (refuses y == 0 before magnitude proofs run)
  - series_tail (supplies exp(0)=[1,1] and ln(1)=[0,0])
  - arctan_rem (supplies PiProof(2, [505/162, 6115/1944]) when y < 0)
  - phase1_sign_fiber (supplies the signed branch bit y < 0)

Verifies:
  1. certify_axis_eml(0, 1, 4) vs certify_axis_eml(0, -1, 4) share identical
     magnitude proofs while flipping strictly on y < 0.
  2. Cross-branch verify_axis_eml mismatches raise CertificateError; y == 0
     delegates to sep_zero (DomainError).
  3. Both cprime-standalone and live cprime.py preserve the exact signed
     pi-slot endpoints (505/162, 6115/1944, -6115/1944, -505/162).
  4. Float rejection and pre == post SHA-256 integrity across all 15 prior
     locked files.
"""

from __future__ import annotations

import hashlib
import pathlib
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Any, Literal

HERE = pathlib.Path(__file__).resolve().parent
FROZEN_DIR = HERE.parent / "shadow_ontology_replay" / "frozen"
sys.path.insert(0, str(FROZEN_DIR))

import shadow_real_eml as rm  # noqa: E402

CPRIME_STANDALONE = pathlib.Path("/home/nb11bdev/Work/cprime-standalone/cprime")
CPRIME_LIVE_PY = pathlib.Path("/home/nb11bdev/Work/cprime/cprime.py")
CPRIME_RUNTIME_INC = "/home/nb11bdev/Work/cprime/src/cprime/runtime"

EXTENSION_TAG = "EXT-PHASE5-BRANCH-BIT-OUTSIDE-DTBR"
UPSTREAM_INPUTS = (
    "sep_zero (EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR)",
    "series_tail (EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR)",
    "arctan_rem (EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR)",
    "phase1_sign_fiber (supplied y < 0)",
)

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
    "SHADOWS-SPACE-001-phase5-cprime-parity.md": "f532b37ea58c13dcccbe04b610ac888d214c10a10333e1881eca23efcc595b40",
    "ext_cprime_parity_test.py": "9cd5a59cc883ba439b575b2ab1d057e7486fc891a9e89aad0a2cf1c51201bbf0",
}

BranchDecision = Literal["POS_BRANCH", "NEG_BRANCH", "DOMAIN_ERROR"]


@dataclass(frozen=True)
class BranchBitReceipt:
    """Stateless downstream receipt for the axis-EML branch bit.

    Contains no stage table, retained-receipt map, or owner-to-stage index.
    """

    extension_tag: str
    target_name: str
    y: Q
    branch_bit: bool | None
    decision: BranchDecision
    pi_present: bool
    imag_lo: Q | None
    imag_hi: Q | None
    host_inputs: tuple[str, ...]
    detail: str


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


def _require_rational(value: Any, label: str) -> Q:
    if isinstance(value, bool) or not isinstance(value, Q):
        raise TypeError(f"{label} must be exact Fraction (no floats), got {type(value).__name__}")
    return value


def eval_branch_bit(y: Q, pi_lo: Q, pi_hi: Q) -> BranchBitReceipt:
    _require_rational(y, "y")
    _require_rational(pi_lo, "pi_lo")
    _require_rational(pi_hi, "pi_hi")
    if y == 0:
        return BranchBitReceipt(
            extension_tag=EXTENSION_TAG,
            target_name="branch bit",
            y=y,
            branch_bit=None,
            decision="DOMAIN_ERROR",
            pi_present=False,
            imag_lo=None,
            imag_hi=None,
            host_inputs=UPSTREAM_INPUTS,
            detail="delegated to upstream sep_zero: y == 0 excluded",
        )
    if y < 0:
        return BranchBitReceipt(
            extension_tag=EXTENSION_TAG,
            target_name="branch bit",
            y=y,
            branch_bit=True,
            decision="NEG_BRANCH",
            pi_present=True,
            imag_lo=-pi_hi,
            imag_hi=-pi_lo,
            host_inputs=UPSTREAM_INPUTS,
            detail="negative branch: pi proof attached, imag = [-pi_hi, -pi_lo]",
        )
    return BranchBitReceipt(
        extension_tag=EXTENSION_TAG,
        target_name="branch bit",
        y=y,
        branch_bit=False,
        decision="POS_BRANCH",
        pi_present=False,
        imag_lo=Q(0),
        imag_hi=Q(0),
        host_inputs=UPSTREAM_INPUTS,
        detail="positive branch: pi = None, imag = [0, 0]",
    )


def _capture_exc(fn) -> tuple[bool, str]:
    try:
        res = fn()
        return (True, repr(res))
    except Exception as exc:  # noqa: BLE001
        return (False, f"{type(exc).__name__}: {exc}")


def run_cprime_pi_parity() -> tuple[bool, str]:
    standalone_src = """\
int main(void){
 print(normalize(505/162));
 print(normalize(6115/1944));
 print(normalize(-6115/1944));
 print(normalize(-505/162));
 print(value_equal(-6115/1944, 0 - 6115/1944));
 return 0;
}
"""
    live_src = """\
print(505 / 162);
print(6115 / 1944);
print(0 - 6115 / 1944);
print(0 - 505 / 162);
print((0 - 6115 / 1944) < (0 - 505 / 162));
"""
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        # Standalone
        sa_file = tmp / "branch_sa.cprime"
        sa_exe = tmp / "branch_sa"
        sa_file.write_text(standalone_src, encoding="utf-8")
        subprocess.run([str(CPRIME_STANDALONE), str(sa_file), "-o", str(sa_exe)], check=True, capture_output=True, text=True)
        sa_out = [ln.strip() for ln in subprocess.run([str(sa_exe)], check=True, capture_output=True, text=True).stdout.strip().splitlines()]
        sa_ok = (
            [str(Q(x)) for x in sa_out[:4]] == ["505/162", "6115/1944", "-6115/1944", "-505/162"]
            and sa_out[4].lower() in ("true", "1")
        )
        # Live
        lv_file = tmp / "branch_lv.cprime"
        lv_c = tmp / "branch_lv.c"
        lv_exe = tmp / "branch_lv"
        lv_file.write_text(live_src, encoding="utf-8")
        subprocess.run([sys.executable, str(CPRIME_LIVE_PY), str(lv_file), "-o", str(lv_c)], check=True, capture_output=True, text=True)
        subprocess.run(["cc", "-O2", f"-I{CPRIME_RUNTIME_INC}", str(lv_c), "-o", str(lv_exe), "-lgmp"], check=True, capture_output=True, text=True)
        lv_out = [ln.strip() for ln in subprocess.run([str(lv_exe)], check=True, capture_output=True, text=True).stdout.strip().splitlines()]
        lv_ok = (
            [str(Q(x)) for x in lv_out[:4]] == ["505/162", "6115/1944", "-6115/1944", "-505/162"]
            and lv_out[4].lower() in ("true", "1")
        )
    return (sa_ok and lv_ok, f"standalone={sa_ok} ({','.join(sa_out[:4])}); live={lv_ok} ({','.join(lv_out[:4])})")


def run_all_checks() -> list[tuple[str, str, str, bool]]:
    rows: list[tuple[str, str, str, bool]] = []

    def record(case: str, expected: str, observed: str, ok: bool) -> None:
        rows.append((case, expected, observed, ok))

    # --- 1. certify_axis_eml(0, 1, 4) vs certify_axis_eml(0, -1, 4) ---
    p_pos = rm.certify_axis_eml(Q(0), Q(1), 4)
    p_neg = rm.certify_axis_eml(Q(0), Q(-1), 4)
    shared_mag = (p_pos.exp == p_neg.exp) and (p_pos.log_modulus == p_neg.log_modulus)
    mag_vals_ok = (p_pos.exp.bound == rm.Interval(Q(1), Q(1))) and (p_pos.log_modulus.bound == rm.Interval(Q(0), Q(0)))
    pi_ok = (p_pos.pi is None) and (p_neg.pi is not None and p_neg.pi.terms == 2 and p_neg.pi.bound == rm.Interval(Q(505, 162), Q(6115, 1944)))

    r_pos = eval_branch_bit(Q(1), Q(505, 162), Q(6115, 1944))
    r_neg = eval_branch_bit(Q(-1), Q(505, 162), Q(6115, 1944))
    f_pos_ok, f_pos_val = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(1), p_pos))
    f_neg_ok, f_neg_val = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(-1), p_neg))

    record(
        "Shared magnitude proofs (y=1 vs y=-1, 4 bits)",
        "exp=[1,1], ln=[0,0] identical; pi flips None vs [505/162,6115/1944]",
        f"shared={shared_mag}; vals={mag_vals_ok}; pi_flip={pi_ok}",
        shared_mag and mag_vals_ok and pi_ok,
    )
    record(
        "Branch receipt H0 (y=1) & H1 (y=-1)",
        "H0=POS_BRANCH [0,0]; H1=NEG_BRANCH [-6115/1944,-505/162]",
        f"H0={r_pos.decision} ({r_pos.imag_lo},{r_pos.imag_hi}); H1={r_neg.decision} ({r_neg.imag_lo},{r_neg.imag_hi})",
        r_pos.decision == "POS_BRANCH" and f_pos_ok and r_neg.decision == "NEG_BRANCH" and f_neg_ok
        and r_neg.imag_lo == Q(-6115, 1944) and r_neg.imag_hi == Q(-505, 162),
    )

    # --- 2. Cross-branch mismatches & y=0 delegation to sep_zero ---
    x1_ok, x1_msg = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(-1), p_pos))
    x2_ok, x2_msg = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(1), p_neg))
    z_ok, z_msg = _capture_exc(lambda: rm.certify_axis_eml(Q(0), Q(0), 4))
    r_zero = eval_branch_bit(Q(0), Q(505, 162), Q(6115, 1944))
    record(
        "Cross-branch mismatches & y=0 refusal",
        "2x CertificateError (wrong side) + DomainError (y=0)",
        f"pos_on_neg={x1_msg.split(':')[0]}; neg_on_pos={x2_msg.split(':')[0]}; y0={z_msg.split(':')[0]}/{r_zero.decision}",
        (not x1_ok) and x1_msg.startswith("CertificateError:")
        and (not x2_ok) and x2_msg.startswith("CertificateError:")
        and (not z_ok) and z_msg.startswith("DomainError:")
        and r_zero.decision == "DOMAIN_ERROR",
    )

    # --- 3. C' exact parity for signed pi-slot endpoints ---
    cp_ok, cp_msg = run_cprime_pi_parity()
    record(
        "C' parity (standalone + live signed pi slot)",
        "505/162, 6115/1944, -6115/1944, -505/162 exact",
        cp_msg,
        cp_ok,
    )

    # --- 4. Float rejection ---
    float_errors = 0
    for fn in (
        lambda: eval_branch_bit(1.0, Q(505, 162), Q(6115, 1944)),  # type: ignore[arg-type]
        lambda: eval_branch_bit(Q(-1), 3.1, Q(6115, 1944)),  # type: ignore[arg-type]
        lambda: eval_branch_bit(Q(-1), Q(505, 162), 3.2),  # type: ignore[arg-type]
    ):
        try:
            fn()
        except TypeError:
            float_errors += 1
    record(
        "Float rejection (all 3 args)",
        "3/3 TypeError on float",
        f"{float_errors}/3 raised TypeError",
        float_errors == 3,
    )

    return rows


def main() -> int:
    pre = verify_locked_hashes()
    rows = run_all_checks()
    post = verify_locked_hashes()
    assert pre == post, "Locked file hash changed during execution"

    all_ok = all(ok for _, _, _, ok in rows)
    print(f"Extension: {EXTENSION_TAG}")
    print("Target: branch bit (downstream, outside D/T/B/R)")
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
