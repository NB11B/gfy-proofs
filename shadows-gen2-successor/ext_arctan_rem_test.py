#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Extension (Work Package 5.3): alternating arctan remainder.

External single-root extension outside the frozen D/T/B/R set. Satisfies all
six conditions of the Phase 4 extension gate:
  1. Single root named: ``alternating arctan remainder`` (``atan_bound`` /
     ``pi_bound`` / ``verify_pi``) only.
  2. Upstream seeds (included partial sums, term counts, tolerances) are
     declared as named host inputs and never derived by this extension.
  3. Separates H0 from H1 on the retained distinctions:
       - exact alternating next-term bracket vs. doubled next terms
         (``CertificateError``),
       - fixed bracket width vs. tolerance (``tested - threshold`` on the
         width channel, kept off the Hausdorff channel).
  4. All 11 prior locked artifacts (index, Phases 1-4, Option B, Option A,
     Work Package 5.2) are strictly read-only (verified by SHA-256 pre == post).
  5. Phase 2 storage block respected: no stage table, retained-receipt map, or
     owner-to-stage index is introduced.
  6. Marked explicitly as an extension outside the frozen D/T/B/R set.
"""

from __future__ import annotations

import hashlib
import pathlib
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Any, Literal

HERE = pathlib.Path(__file__).resolve().parent
FROZEN_DIR = HERE.parent / "shadow_ontology_replay" / "frozen"
sys.path.insert(0, str(FROZEN_DIR))

import shadow_real_eml as rm  # noqa: E402

EXTENSION_TAG = "EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR"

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
}

RemDecision = Literal["PASS", "CERTIFICATE_ERROR", "UNRESOLVED"]


@dataclass(frozen=True)
class ArctanRemReceipt:
    """Stateless single-root receipt for alternating arctan remainder.

    Contains no stage table, retained-receipt map, or owner-to-stage index.
    """

    extension_tag: str
    root_name: str
    channel: str
    surface: str
    decision: RemDecision
    lo: Q
    hi: Q
    width: Q
    tolerance: Q | None
    width_minus_tol: Q | None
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


def atan_bracket_exact(z: Q, terms: int) -> tuple[Q, Q]:
    _require_rational(z, "z")
    if isinstance(terms, bool) or not isinstance(terms, int) or terms < 0:
        raise ValueError("terms must be a non-negative int")
    if not (Q(0) <= z < Q(1)):
        raise ValueError("z must satisfy 0 <= z < 1")
    total = Q(0)
    for k in range(terms):
        sign = Q(1) if k % 2 == 0 else Q(-1)
        total += sign * (z ** (2 * k + 1)) / (2 * k + 1)
    nxt_sign = Q(1) if terms % 2 == 0 else Q(-1)
    nxt = nxt_sign * (z ** (2 * terms + 1)) / (2 * terms + 1)
    other = total + nxt
    return (min(total, other), max(total, other))


def check_pi_bracket(
    *,
    surface: str,
    terms: int,
    observed_lo: Q,
    observed_hi: Q,
    host_inputs: tuple[str, ...],
) -> ArctanRemReceipt:
    _require_rational(observed_lo, "observed_lo")
    _require_rational(observed_hi, "observed_hi")
    a_lo, a_hi = atan_bracket_exact(Q(1, 2), terms)
    b_lo, b_hi = atan_bracket_exact(Q(1, 3), terms)
    exp_lo = 4 * (a_lo + b_lo)
    exp_hi = 4 * (a_hi + b_hi)
    width = observed_hi - observed_lo
    if (observed_lo, observed_hi) == (exp_lo, exp_hi):
        return ArctanRemReceipt(
            extension_tag=EXTENSION_TAG,
            root_name="alternating arctan remainder",
            channel="arctan-bracket",
            surface=surface,
            decision="PASS",
            lo=observed_lo,
            hi=observed_hi,
            width=width,
            tolerance=None,
            width_minus_tol=None,
            host_inputs=host_inputs,
            detail="matches exact Machin alternating bracket 4*(atan(1/2)+atan(1/3))",
        )
    return ArctanRemReceipt(
        extension_tag=EXTENSION_TAG,
        root_name="alternating arctan remainder",
        channel="arctan-bracket",
        surface=surface,
        decision="CERTIFICATE_ERROR",
        lo=observed_lo,
        hi=observed_hi,
        width=width,
        tolerance=None,
        width_minus_tol=None,
        host_inputs=host_inputs,
        detail=f"bracket mismatch: expected [{exp_lo}, {exp_hi}], got [{observed_lo}, {observed_hi}]",
    )


def check_width_tolerance(
    *,
    surface: str,
    lo: Q,
    hi: Q,
    tolerance: Q,
    host_inputs: tuple[str, ...],
) -> ArctanRemReceipt:
    _require_rational(lo, "lo")
    _require_rational(hi, "hi")
    _require_rational(tolerance, "tolerance")
    width = hi - lo
    diff = width - tolerance
    decision: RemDecision = "PASS" if diff <= 0 else "UNRESOLVED"
    detail = "width meets tolerance (width - tol <= 0)" if diff <= 0 else "width misses tolerance (width - tol > 0)"
    return ArctanRemReceipt(
        extension_tag=EXTENSION_TAG,
        root_name="alternating arctan remainder",
        channel="width",
        surface=surface,
        decision=decision,
        lo=lo,
        hi=hi,
        width=width,
        tolerance=tolerance,
        width_minus_tol=diff,
        host_inputs=host_inputs,
        detail=detail,
    )


def _capture_exc(fn) -> tuple[bool, str]:
    try:
        res = fn()
        return (True, repr(res))
    except Exception as exc:  # noqa: BLE001
        return (False, f"{type(exc).__name__}: {exc}")


def run_all_checks() -> list[tuple[str, str, str, bool]]:
    rows: list[tuple[str, str, str, bool]] = []

    def record(case: str, expected: str, observed: str, ok: bool) -> None:
        rows.append((case, expected, observed, ok))

    # --- 1. 1-term pi_bound (H0: [505/162, 10/3] vs H1: [235/81, 10/3]) ---
    p1_good = rm.PiProof(1, rm.Interval(Q(505, 162), Q(10, 3)))
    p1_bad = rm.PiProof(1, rm.Interval(Q(235, 81), Q(10, 3)))

    f1_good_ok, _ = _capture_exc(lambda: rm.verify_pi(p1_good))
    f1_bad_ok, f1_bad_msg = _capture_exc(lambda: rm.verify_pi(p1_bad))

    r1_good = check_pi_bracket(
        surface="pi_bound(1) H0",
        terms=1,
        observed_lo=p1_good.bound.lo,
        observed_hi=p1_good.bound.hi,
        host_inputs=("sums=(1/2,1/3)", "next=(-1/24,-1/81)", "terms=1"),
    )
    r1_bad = check_pi_bracket(
        surface="pi_bound(1) H1 doubled",
        terms=1,
        observed_lo=p1_bad.bound.lo,
        observed_hi=p1_bad.bound.hi,
        host_inputs=("sums=(1/2,1/3)", "next_doubled=(-1/12,-2/81)", "terms=1"),
    )
    record(
        "1-term pi_bound (H0: [505/162, 10/3])",
        "PASS (width 35/162)",
        f"{r1_good.decision}; width={r1_good.width}; frozen_ok={f1_good_ok}",
        r1_good.decision == "PASS" and r1_good.width == Q(35, 162) and f1_good_ok,
    )
    record(
        "1-term pi_bound (H1: [235/81, 10/3] doubled)",
        "CERTIFICATE_ERROR (frozen CertificateError)",
        f"{r1_bad.decision}; {f1_bad_msg.split(':')[0]}",
        r1_bad.decision == "CERTIFICATE_ERROR" and (not f1_bad_ok) and f1_bad_msg.startswith("CertificateError:"),
    )

    # --- 2. 1-term fixed proof vs tolerance (1 vs 1/10) ---
    rw_loose = check_width_tolerance(
        surface="pi_bound(1) vs tol=1",
        lo=Q(505, 162),
        hi=Q(10, 3),
        tolerance=Q(1),
        host_inputs=("PiProof(1,[505/162,10/3])",),
    )
    rw_strict = check_width_tolerance(
        surface="pi_bound(1) vs tol=1/10",
        lo=Q(505, 162),
        hi=Q(10, 3),
        tolerance=Q(1, 10),
        host_inputs=("PiProof(1,[505/162,10/3])",),
    )
    record(
        "1-term fixed width vs tol=1 (H0)",
        "PASS (diff = -127/162 <= 0)",
        f"{rw_loose.decision}; diff={rw_loose.width_minus_tol}",
        rw_loose.decision == "PASS" and rw_loose.width_minus_tol == Q(35, 162) - Q(1),
    )
    record(
        "1-term fixed width vs tol=1/10 (H1)",
        "UNRESOLVED (diff = 47/405 > 0)",
        f"{rw_strict.decision}; diff={rw_strict.width_minus_tol}",
        rw_strict.decision == "UNRESOLVED" and rw_strict.width_minus_tol == Q(35, 162) - Q(1, 10),
    )

    # --- 3. 2-term pi_bound (tol=1/10, exact pi slot [505/162, 6115/1944]) ---
    p2 = rm.certify_pi(Q(1, 10))
    f2_ok, _ = _capture_exc(lambda: rm.verify_pi(p2))
    r2 = check_pi_bracket(
        surface="pi_bound(2) tol=1/10",
        terms=p2.terms,
        observed_lo=p2.bound.lo,
        observed_hi=p2.bound.hi,
        host_inputs=("tol=1/10", "terms=2"),
    )
    r2_w = check_width_tolerance(
        surface="pi_bound(2) width vs 1/10",
        lo=p2.bound.lo,
        hi=p2.bound.hi,
        tolerance=Q(1, 10),
        host_inputs=("PiProof(2,[505/162,6115/1944])",),
    )
    record(
        "2-term pi_bound (tol=1/10)",
        "PASS ([505/162, 6115/1944], width=55/1944)",
        f"{r2.decision}; [{p2.bound.lo},{p2.bound.hi}]; w={r2.width}; frozen_ok={f2_ok}",
        r2.decision == "PASS" and r2_w.decision == "PASS" and f2_ok and p2.terms == 2 and p2.bound == rm.Interval(Q(505, 162), Q(6115, 1944)) and r2.width == Q(55, 1944),
    )

    # --- 4. Float rejection ---
    float_errors = 0
    for fn in (
        lambda: atan_bracket_exact(0.5, 1),  # type: ignore[arg-type]
        lambda: check_pi_bracket(surface="f", terms=1, observed_lo=3.1, observed_hi=Q(10, 3), host_inputs=()),  # type: ignore[arg-type]
        lambda: check_width_tolerance(surface="f", lo=Q(505, 162), hi=Q(10, 3), tolerance=0.1, host_inputs=()),  # type: ignore[arg-type]
    ):
        try:
            fn()
        except TypeError:
            float_errors += 1
    record(
        "Float rejection (all 3 guards)",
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
    print(f"Root: alternating arctan remainder (single-root, outside D/T/B/R)")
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
