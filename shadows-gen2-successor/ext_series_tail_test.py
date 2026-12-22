#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Extension (Work Package 5.2): series tail.

External single-root extension outside the frozen D/T/B/R set. Satisfies all
six conditions of the Phase 4 extension gate:
  1. Single root named: ``series tail`` (``exp_tail`` / ``ln_tail`` / width vs.
     tolerance) only.
  2. Upstream seeds (partial sums, shifts, term counts, tolerances) are
     declared as named host inputs and never derived by this extension.
  3. Separates H0 from H1 on the retained distinctions:
       - exact formula tail vs. tampered tail (``CertificateError``),
       - fixed width vs. tolerance (``tested - threshold`` on the width
         channel, kept off the Hausdorff channel).
  4. Phases 1-4, index, Option B, and Option A artifacts are strictly
     read-only (verified by SHA-256 pre == post).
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

EXTENSION_TAG = "EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR"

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
}

TailDecision = Literal["PASS", "CERTIFICATE_ERROR", "UNRESOLVED"]


@dataclass(frozen=True)
class SeriesTailReceipt:
    """Stateless single-root receipt for series tail and width comparison.

    Contains no stage table, retained-receipt map, or owner-to-stage index.
    """

    extension_tag: str
    root_name: str
    channel: str
    surface: str
    decision: TailDecision
    expected_tail: Q | None
    observed_tail: Q | None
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


def exp_tail_exact(y: Q, term: Q, n: int) -> Q:
    _require_rational(y, "y")
    _require_rational(term, "term")
    if isinstance(n, bool) or not isinstance(n, int) or n < 0:
        raise ValueError("n must be a non-negative int")
    return (term * y / (n + 1)) / (1 - y / (n + 2))


def check_tail_match(
    *,
    surface: str,
    partial_sum: Q,
    expected_tail: Q,
    observed_hi: Q,
    host_inputs: tuple[str, ...],
) -> SeriesTailReceipt:
    _require_rational(partial_sum, "partial_sum")
    _require_rational(expected_tail, "expected_tail")
    _require_rational(observed_hi, "observed_hi")
    observed_tail = observed_hi - partial_sum
    if observed_tail == expected_tail:
        return SeriesTailReceipt(
            extension_tag=EXTENSION_TAG,
            root_name="series tail",
            channel="tail-formula",
            surface=surface,
            decision="PASS",
            expected_tail=expected_tail,
            observed_tail=observed_tail,
            width=observed_tail,
            tolerance=None,
            width_minus_tol=None,
            host_inputs=host_inputs,
            detail="exact formula tail matches partial sum + tail",
        )
    return SeriesTailReceipt(
        extension_tag=EXTENSION_TAG,
        root_name="series tail",
        channel="tail-formula",
        surface=surface,
        decision="CERTIFICATE_ERROR",
        expected_tail=expected_tail,
        observed_tail=observed_tail,
        width=observed_tail,
        tolerance=None,
        width_minus_tol=None,
        host_inputs=host_inputs,
        detail=f"tail mismatch: expected {expected_tail}, got {observed_tail}",
    )


def check_width_tolerance(
    *,
    surface: str,
    width: Q,
    tolerance: Q,
    host_inputs: tuple[str, ...],
) -> SeriesTailReceipt:
    """Width-channel comparison (tested - threshold). Stays off Hausdorff."""
    _require_rational(width, "width")
    _require_rational(tolerance, "tolerance")
    diff = width - tolerance
    decision: TailDecision = "PASS" if diff <= 0 else "UNRESOLVED"
    detail = "width meets tolerance (width - tol <= 0)" if diff <= 0 else "width misses tolerance (width - tol > 0)"
    return SeriesTailReceipt(
        extension_tag=EXTENSION_TAG,
        root_name="series tail",
        channel="width",
        surface=surface,
        decision=decision,
        expected_tail=None,
        observed_tail=None,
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

    # --- 1. exp(1) 2-term formula tail (2/9 accepted vs 4/9 tampered) ---
    partial_2 = Q(1) + Q(1) + Q(1, 2)  # 5/2
    tail_2 = exp_tail_exact(Q(1), Q(1, 2), 2)
    assert partial_2 == Q(5, 2) and tail_2 == Q(2, 9)
    proof_good = rm.SeriesProof("exp", Q(1), 0, 2, rm.Interval(partial_2, partial_2 + tail_2))
    proof_bad = rm.SeriesProof("exp", Q(1), 0, 2, rm.Interval(partial_2, partial_2 + Q(4, 9)))

    f_good_ok, _ = _capture_exc(lambda: rm.verify_series(proof_good))
    f_bad_ok, f_bad_msg = _capture_exc(lambda: rm.verify_series(proof_bad))
    r_good = check_tail_match(
        surface="exp(1) 2-term good",
        partial_sum=partial_2,
        expected_tail=tail_2,
        observed_hi=proof_good.bound.hi,
        host_inputs=("partial_sum=5/2", "shift=0", "terms=2"),
    )
    r_bad = check_tail_match(
        surface="exp(1) 2-term tampered",
        partial_sum=partial_2,
        expected_tail=tail_2,
        observed_hi=proof_bad.bound.hi,
        host_inputs=("partial_sum=5/2", "shift=0", "terms=2"),
    )
    record(
        "exp(1) 2-term tail (H0: 2/9)",
        "PASS ([5/2, 49/18])",
        f"{r_good.decision}; frozen_ok={f_good_ok}; hi={proof_good.bound.hi}",
        r_good.decision == "PASS" and f_good_ok and proof_good.bound.hi == Q(49, 18),
    )
    record(
        "exp(1) 2-term tail (H1: 4/9 tampered)",
        "CERTIFICATE_ERROR (frozen CertificateError)",
        f"{r_bad.decision}; {f_bad_msg.split(':')[0]}",
        r_bad.decision == "CERTIFICATE_ERROR" and (not f_bad_ok) and f_bad_msg.startswith("CertificateError:"),
    )

    # --- 2. exp(1) 3-term fixed width vs tolerance (5/96 vs 1/10 and 1/1000) ---
    p3 = rm.certify_series("exp", Q(1), Q(1, 10))
    w3 = p3.bound.hi - p3.bound.lo
    assert p3.terms == 3 and p3.bound.lo == Q(8, 3) and p3.bound.hi == Q(87, 32) and w3 == Q(5, 96)
    r_w_loose = check_width_tolerance(surface="exp(1) 3-term vs 1/10", width=w3, tolerance=Q(1, 10), host_inputs=("SeriesProof(exp,1,shift=0,terms=3,lo=8/3)",))
    r_w_strict = check_width_tolerance(surface="exp(1) 3-term vs 1/1000", width=w3, tolerance=Q(1, 1000), host_inputs=("SeriesProof(exp,1,shift=0,terms=3,lo=8/3)",))
    record(
        "exp(1) 3-term width vs 1/10 (H0)",
        "PASS (width-tol = -23/480 <= 0)",
        f"{r_w_loose.decision}; diff={r_w_loose.width_minus_tol}",
        r_w_loose.decision == "PASS" and r_w_loose.width_minus_tol == Q(5, 96) - Q(1, 10),
    )
    record(
        "exp(1) 3-term width vs 1/1000 (H1)",
        "UNRESOLVED (width-tol = 613/12000 > 0)",
        f"{r_w_strict.decision}; diff={r_w_strict.width_minus_tol}",
        r_w_strict.decision == "UNRESOLVED" and r_w_strict.width_minus_tol == Q(5, 96) - Q(1, 1000),
    )

    # --- 3. exp(1) tolerance ladder (1, 1/10, 1/100) ---
    exp_ladder = [
        (Q(1), 1, Q(2), Q(11, 4), Q(3, 4)),
        (Q(1, 10), 3, Q(8, 3), Q(87, 32), Q(5, 96)),
        (Q(1, 100), 4, Q(65, 24), Q(1631, 600), Q(1, 100)),
    ]
    ladder_ok = True
    for tol, terms, lo, hi, width in exp_ladder:
        p = rm.certify_series("exp", Q(1), tol)
        v_ok, _ = _capture_exc(lambda p=p: rm.verify_series(p))
        rw = check_width_tolerance(surface=f"exp(1) tol={tol}", width=p.bound.hi - p.bound.lo, tolerance=tol, host_inputs=("exp(1)",))
        if not (p.terms == terms and p.bound.lo == lo and p.bound.hi == hi and (p.bound.hi - p.bound.lo) == width and v_ok and rw.decision == "PASS"):
            ladder_ok = False
    record(
        "exp(1) tolerance ladder (1, 1/10, 1/100)",
        "3/3 exact intervals & widths verified",
        "OK" if ladder_ok else "MISMATCH",
        ladder_ok,
    )

    # --- 4. ln(2) stopping split (tol=1 vs tol=1/10) ---
    ln1 = rm.certify_series("ln", Q(2), Q(1))
    ln10 = rm.certify_series("ln", Q(2), Q(1, 10))
    ln1_ok = ln1.terms == 0 and ln1.bound == rm.Interval(Q(0), Q(3, 4)) and _capture_exc(lambda: rm.verify_series(ln1))[0]
    ln10_ok = ln10.terms == 1 and ln10.bound == rm.Interval(Q(2, 3), Q(25, 36)) and _capture_exc(lambda: rm.verify_series(ln10))[0]
    record(
        "ln(2) stopping split (tol=1 vs tol=1/10)",
        "[0, 3/4] (0 terms) | [2/3, 25/36] (1 term)",
        f"tol=1:{ln1.bound.lo}..{ln1.bound.hi} ({ln1.terms}t); tol=1/10:{ln10.bound.lo}..{ln10.bound.hi} ({ln10.terms}t)",
        ln1_ok and ln10_ok,
    )

    # --- 5. Float rejection ---
    float_errors = 0
    for fn in (
        lambda: exp_tail_exact(1.0, Q(1, 2), 2),  # type: ignore[arg-type]
        lambda: check_tail_match(surface="f", partial_sum=2.5, expected_tail=Q(2, 9), observed_hi=Q(49, 18), host_inputs=()),  # type: ignore[arg-type]
        lambda: check_width_tolerance(surface="f", width=0.05, tolerance=Q(1, 10), host_inputs=()),  # type: ignore[arg-type]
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
    print(f"Root: series tail (single-root, outside D/T/B/R)")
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
