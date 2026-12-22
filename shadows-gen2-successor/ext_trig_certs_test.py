#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Extension (Work Package 5.5): trig certificates (E1-E4).

External downstream extension outside the frozen D/T/B/R set. Satisfies the
six-condition Phase 4 extension gate with all three upstream roots and all
three Phase 1 fibers declared as named host inputs:
  - sep_zero, series_tail, arctan_rem
  - phase1_sign_fiber, phase1_operand_order_fiber, phase1_denominator_guard

Verifies:
  1. Exact 3-channel partition of all 11 locked residual coordinates with no
     sign folding (6 Hausdorff, 2 Width tested-threshold, 3 Norm tested-threshold).
  2. Exact rational recomputation of every coordinate from the recorded Phase 3
     H0/H1 intervals, plus frozen verify_trig / over checks on E1 and E4.
  3. Exact C' parity across ALL 11 coordinates on both cprime-standalone/cprime
     and live cprime/cprime.py (zero float fallback, zero normalization collapse).
  4. Float rejection and pre == post SHA-256 integrity across all 17 prior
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

import shadow_complex_eml as cm  # noqa: E402

CPRIME_STANDALONE = pathlib.Path("/home/nb11bdev/Work/cprime-standalone/cprime")
CPRIME_LIVE_PY = pathlib.Path("/home/nb11bdev/Work/cprime/cprime.py")
CPRIME_RUNTIME_INC = "/home/nb11bdev/Work/cprime/src/cprime/runtime"

EXTENSION_TAG = "EXT-PHASE5-TRIG-CERTS-OUTSIDE-DTBR"
UPSTREAM_INPUTS = (
    "sep_zero (EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR)",
    "series_tail (EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR)",
    "arctan_rem (EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR)",
    "phase1_sign_fiber",
    "phase1_operand_order_fiber",
    "phase1_denominator_guard",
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
    "SHADOWS-SPACE-001-phase5-branch-bit.md": "3269b7f6702b6b793cb7f31bd1e6f545043d2a05dc3d074cd999a6fab464162f",
    "ext_branch_bit_test.py": "7e2171f671cb72b6fce0eae2dedcddf33672d633dfda7c6b10ca1db4e9ef20e7",
}

Channel = Literal["hausdorff", "width", "norm"]

LOCKED_VECTOR_ORDER: tuple[tuple[str, Channel, Q], ...] = (
    ("E1.sine", "hausdorff", Q(1, 162)),
    ("E1.cosine", "hausdorff", Q(1, 18)),
    ("E1.width.loose", "width", Q(-2, 45)),
    ("E1.width.strict", "width", Q(1, 180)),
    ("E2.order", "hausdorff", Q(4061, 6432)),
    ("E3.sign", "hausdorff", Q(667717159, 1020366720)),
    ("E3.norm", "norm", Q(4)),
    ("E4.cosine", "hausdorff", Q(17, 18)),
    ("E4.cosh", "hausdorff", Q(1303, 1206)),
    ("E4.norm.cosine", "norm", Q(289, 324)),
    ("E4.norm.cosh", "norm", Q(42436, 40401)),
)


@dataclass(frozen=True)
class TrigCertReceipt:
    """Stateless downstream receipt for one trig-certificate residual component.

    Contains no stage table, retained-receipt map, or owner-to-stage index.
    """

    extension_tag: str
    target_name: str
    name: str
    channel: Channel
    value: Q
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


def hausdorff(lo0: Q, hi0: Q, lo1: Q, hi1: Q) -> Q:
    for v, lbl in ((lo0, "lo0"), (hi0, "hi0"), (lo1, "lo1"), (hi1, "hi1")):
        _require_rational(v, lbl)
    return max(abs(lo0 - lo1), abs(hi0 - hi1))


def tested_minus_threshold(tested: Q, threshold: Q) -> Q:
    _require_rational(tested, "tested")
    _require_rational(threshold, "threshold")
    return tested - threshold


def _capture_exc(fn) -> tuple[bool, str]:
    try:
        res = fn()
        return (True, repr(res))
    except Exception as exc:  # noqa: BLE001
        return (False, f"{type(exc).__name__}: {exc}")


def run_cprime_11_parity() -> tuple[bool, str]:
    exprs = [f"{v.numerator}/{v.denominator}" for _, _, v in LOCKED_VECTOR_ORDER]
    expected_str = [str(v) for _, _, v in LOCKED_VECTOR_ORDER]

    standalone_lines = "\n".join(f" print(normalize({e}));" for e in exprs)
    standalone_src = f"int main(void){{\n{standalone_lines}\n return 0;\n}}\n"

    live_src = "\n".join(f"print({e});" for e in exprs) + "\n"

    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        # Standalone C'
        sa_file = tmp / "trig_sa.cprime"
        sa_exe = tmp / "trig_sa"
        sa_file.write_text(standalone_src, encoding="utf-8")
        subprocess.run([str(CPRIME_STANDALONE), str(sa_file), "-o", str(sa_exe)], check=True, capture_output=True, text=True)
        sa_out = [ln.strip() for ln in subprocess.run([str(sa_exe)], check=True, capture_output=True, text=True).stdout.strip().splitlines()]
        sa_ok = len(sa_out) == 11 and [str(Q(x)) for x in sa_out] == expected_str

        # Live C'
        lv_file = tmp / "trig_lv.cprime"
        lv_c = tmp / "trig_lv.c"
        lv_exe = tmp / "trig_lv"
        lv_file.write_text(live_src, encoding="utf-8")
        subprocess.run([sys.executable, str(CPRIME_LIVE_PY), str(lv_file), "-o", str(lv_c)], check=True, capture_output=True, text=True)
        subprocess.run(["cc", "-O2", f"-I{CPRIME_RUNTIME_INC}", str(lv_c), "-o", str(lv_exe), "-lgmp"], check=True, capture_output=True, text=True)
        lv_out = [ln.strip() for ln in subprocess.run([str(lv_exe)], check=True, capture_output=True, text=True).stdout.strip().splitlines()]
        lv_ok = len(lv_out) == 11 and [str(Q(x)) for x in lv_out] == expected_str

    return (sa_ok and lv_ok, f"standalone={sum(1 for a,b in zip(sa_out, expected_str) if str(Q(a))==b)}/11; live={sum(1 for a,b in zip(lv_out, expected_str) if str(Q(a))==b)}/11")


def run_all_checks() -> list[tuple[str, str, str, bool]]:
    rows: list[tuple[str, str, str, bool]] = []

    def record(case: str, expected: str, observed: str, ok: bool) -> None:
        rows.append((case, expected, observed, ok))

    # --- 1. Exact recomputation of all 11 locked residual coordinates ---
    computed = {
        "E1.sine": hausdorff(Q(53, 162), Q(1, 3), Q(26, 81), Q(1, 3)),
        "E1.cosine": hausdorff(Q(17, 18), Q(1), Q(8, 9), Q(1)),
        "E1.width.loose": tested_minus_threshold(Q(1, 18), Q(1, 10)),
        "E1.width.strict": tested_minus_threshold(Q(1, 18), Q(1, 20)),
        "E2.order": hausdorff(Q(7, 24), Q(2185, 6432), Q(-2185, 6432), Q(-7, 24)),
        "E3.sign": hausdorff(Q(3606497, 11022480), Q(2337010057, 7142567040), Q(-2337010057, 7142567040), Q(-3606497, 11022480)),
        "E3.norm": tested_minus_threshold(Q(4), Q(0)),
        "E4.cosine": hausdorff(Q(17, 18), Q(1), Q(0), Q(1)),
        "E4.cosh": hausdorff(Q(206, 201), Q(103, 96), Q(-1, 18), Q(103, 96)),
        "E4.norm.cosine": tested_minus_threshold(Q(17, 18) ** 2, Q(0)),
        "E4.norm.cosh": tested_minus_threshold(Q(206, 201) ** 2, Q(0)),
    }
    receipts = tuple(
        TrigCertReceipt(
            extension_tag=EXTENSION_TAG,
            target_name="trig certificates",
            name=name,
            channel=ch,
            value=computed[name],
            host_inputs=UPSTREAM_INPUTS,
            detail=f"exact {ch} coordinate matches locked vector",
        )
        for name, ch, _ in LOCKED_VECTOR_ORDER
    )
    vec_ok = all(r.value == exp for r, (_, _, exp) in zip(receipts, LOCKED_VECTOR_ORDER))
    h_count = sum(1 for r in receipts if r.channel == "hausdorff")
    w_count = sum(1 for r in receipts if r.channel == "width")
    n_count = sum(1 for r in receipts if r.channel == "norm")
    sign_ok = (computed["E1.width.loose"] < 0) and (computed["E1.width.strict"] > 0) and all(computed[k] > 0 for k in ("E3.norm", "E4.norm.cosine", "E4.norm.cosh"))

    record(
        "Locked 11-component vector recomputation",
        "11/11 exact Fraction matches",
        f"{sum(1 for r, (_,_,e) in zip(receipts, LOCKED_VECTOR_ORDER) if r.value==e)}/11 matched",
        vec_ok,
    )
    record(
        "3-channel partition (no sign folding)",
        "Hausdorff=6, Width=2 (-2/45, 1/180), Norm=3 (>0)",
        f"H={h_count}, W={w_count}, N={n_count}, signs_ok={sign_ok}",
        (h_count, w_count, n_count) == (6, 2, 3) and sign_ok,
    )

    # --- 2. Frozen E1 verify_trig & E4 over sanity checks ---
    t_good = cm.Trig(Q(1, 3), 0, 1, cm.Interval(Q(53, 162), Q(1, 3)), cm.Interval(Q(17, 18), Q(1)))
    t_bad = cm.Trig(Q(1, 3), 0, 1, cm.Interval(Q(26, 81), Q(1, 3)), cm.Interval(Q(8, 9), Q(1)))
    vg_ok, _ = _capture_exc(lambda: cm.verify_trig(t_good, Q(1, 3)))
    vb_ok, vb_msg = _capture_exc(lambda: cm.verify_trig(t_bad, Q(1, 3)))
    e4_ok, _ = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(53, 162), Q(1, 3)), cm.point(Q(0))), cm.Value(cm.Interval(Q(17, 18), Q(1)), cm.point(Q(0)))))
    e4_bad_ok, e4_bad_msg = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(53, 162), Q(1, 3)), cm.point(Q(0))), cm.Value(cm.Interval(Q(0), Q(1)), cm.point(Q(0)))))
    record(
        "Frozen E1 verify_trig & E4 over checks",
        "E1 good PASS / bad CertificateError; E4 good PASS / bad Unresolved",
        f"E1=({vg_ok},{vb_msg.split(':')[0]}); E4=({e4_ok},{e4_bad_msg.split(':')[0]})",
        vg_ok and (not vb_ok) and vb_msg.startswith("CertificateError:") and e4_ok and (not e4_bad_ok) and e4_bad_msg.startswith("Unresolved:"),
    )

    # --- 3. Exact C' parity across ALL 11 coordinates ---
    cp_ok, cp_msg = run_cprime_11_parity()
    record(
        "C' exact parity (all 11 locked coordinates)",
        "standalone=11/11; live=11/11",
        cp_msg,
        cp_ok,
    )

    # --- 4. Float rejection ---
    float_errors = 0
    for fn in (
        lambda: hausdorff(0.5, Q(1), Q(0), Q(1)),  # type: ignore[arg-type]
        lambda: tested_minus_threshold(0.1, Q(1, 10)),  # type: ignore[arg-type]
    ):
        try:
            fn()
        except TypeError:
            float_errors += 1
    record(
        "Float rejection (both guards)",
        "2/2 TypeError on float",
        f"{float_errors}/2 raised TypeError",
        float_errors == 2,
    )

    return rows


def main() -> int:
    pre = verify_locked_hashes()
    rows = run_all_checks()
    post = verify_locked_hashes()
    assert pre == post, "Locked file hash changed during execution"

    all_ok = all(ok for _, _, _, ok in rows)
    print(f"Extension: {EXTENSION_TAG}")
    print("Target: trig certificates E1-E4 (downstream, outside D/T/B/R)")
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
