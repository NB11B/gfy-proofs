#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Extension (Option B): separation from zero.

External extension outside the frozen D/T/B/R set. Satisfies all six conditions
of the Phase 4 extension gate:
  1. Single root named: ``separation from zero`` only.
  2. Upstream seeds (magnitude proofs, LogProof, PiProof, endpoint series) are
     declared as named host inputs and never derived by this extension.
  3. Separates H0 (strictly positive lower endpoint: lo > 0) from H1 exact zero
     (lo == 0 and hi == 0 -> DomainError) and H1 zero-straddling / touching zero
     (lo <= 0 < hi -> Unresolved), plus strictly negative (hi < 0 -> DomainError).
  4. Phases 1-4, the index, the five seeds, the 11 H0/H1 pointers, and the
     locked vector are strictly read-only (verified by SHA-256 before/after).
  5. Phase 2 storage block respected: no stage table, retained-receipt map, or
     owner-to-stage index is introduced.
  6. Marked explicitly as an extension outside the frozen D/T/B/R set.
"""

from __future__ import annotations

import hashlib
import pathlib
import sys
from dataclasses import dataclass, replace as dc_replace
from fractions import Fraction as Q
from typing import Any, Literal

HERE = pathlib.Path(__file__).resolve().parent
FROZEN_DIR = HERE.parent / "shadow_ontology_replay" / "frozen"
sys.path.insert(0, str(FROZEN_DIR))

import shadow_complex_eml as cm  # noqa: E402
import shadow_real_eml as rm  # noqa: E402

EXTENSION_TAG = "EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR"

LOCKED_HASHES: dict[str, str] = {
    "SHADOWS-SPACE-001-index.md": "657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a",
    "SHADOWS-SPACE-001-phase1-rational.md": "5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5",
    "SHADOWS-SPACE-001-phase2-composition.md": "8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59",
    "SHADOWS-SPACE-001-phase3-analytic.md": "ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8",
    "SHADOWS-SPACE-001-phase4-regimes.md": "608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d",
}

Decision = Literal["PASS", "DOMAIN_ERROR", "UNRESOLVED"]


@dataclass(frozen=True)
class SepZeroReceipt:
    """Stateless single-root receipt for separation from zero.

    Contains no stage table, retained-receipt map, or owner-to-stage index.
    """

    extension_tag: str
    root_name: str
    channel: str
    surface: str
    lo: Q
    hi: Q
    decision: Decision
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


def interval_norm_sq_bounds(re_lo: Q, re_hi: Q, im_lo: Q = Q(0), im_hi: Q = Q(0)) -> tuple[Q, Q]:
    """Exact rational lower/upper bounds for |z|^2 = re^2 + im^2 on a box."""
    for v, lbl in ((re_lo, "re_lo"), (re_hi, "re_hi"), (im_lo, "im_lo"), (im_hi, "im_hi")):
        _require_rational(v, lbl)
    if re_lo > re_hi or im_lo > im_hi:
        raise ValueError("inverted interval bounds")

    def sq_range(lo: Q, hi: Q) -> tuple[Q, Q]:
        if lo <= 0 <= hi:
            return (Q(0), max(lo * lo, hi * hi))
        a, b = lo * lo, hi * hi
        return (min(a, b), max(a, b))

    rx_lo, rx_hi = sq_range(re_lo, re_hi)
    ry_lo, ry_hi = sq_range(im_lo, im_hi)
    return (rx_lo + ry_lo, rx_hi + ry_hi)


def sep_zero_guard(
    lo: Q,
    hi: Q,
    *,
    surface: str,
    host_inputs: tuple[str, ...],
    channel: str = "norm",
    detail_pass: str = "strictly positive lower endpoint (lo > 0)",
    detail_domain: str = "nonpositive upper endpoint excludes separation (hi <= 0)",
    detail_unresolved: str = "zero-straddling or zero-touching enclosure (lo <= 0 < hi)",
) -> SepZeroReceipt:
    """Single-root extension guard separating H0 from H1.

    - lo > 0            -> PASS
    - hi <= 0           -> DOMAIN_ERROR (exact zero or strictly negative)
    - lo <= 0 < hi      -> UNRESOLVED   (still touches or straddles zero)
    """
    _require_rational(lo, "lo")
    _require_rational(hi, "hi")
    if lo > hi:
        raise ValueError(f"inverted interval [{lo}, {hi}]")
    if lo > 0:
        decision: Decision = "PASS"
        detail = detail_pass
    elif hi <= 0:
        decision = "DOMAIN_ERROR"
        detail = detail_domain
    else:
        decision = "UNRESOLVED"
        detail = detail_unresolved
    return SepZeroReceipt(
        extension_tag=EXTENSION_TAG,
        root_name="separation from zero",
        channel=channel,
        surface=surface,
        lo=lo,
        hi=hi,
        decision=decision,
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

    # --- 1. verify_axis_eml (Phase 3: y=1 vs y=0, shared positive proof at 4 bits) ---
    axis_proof = rm.certify_axis_eml(Q(0), Q(1), 4)
    assert axis_proof.exp.bound == rm.Interval(Q(1), Q(1))
    assert axis_proof.log_modulus.bound == rm.Interval(Q(0), Q(0))
    assert axis_proof.pi is None

    axis_h0_ok, axis_h0_msg = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(1), axis_proof))
    axis_h1_ok, axis_h1_msg = _capture_exc(lambda: rm.verify_axis_eml(Q(0), Q(0), axis_proof))
    axis_cert0_ok, axis_cert0_msg = _capture_exc(lambda: rm.certify_axis_eml(Q(0), Q(0), 4))

    r_axis_h0 = sep_zero_guard(Q(1), Q(1), surface="verify_axis_eml(y=1)", host_inputs=("AxisProof(exp=[1,1],ln=[0,0],pi=None)",))
    r_axis_h1 = sep_zero_guard(Q(0), Q(0), surface="verify_axis_eml(y=0)", host_inputs=("AxisProof(exp=[1,1],ln=[0,0],pi=None)",))

    record(
        "verify_axis_eml (H0: y=1)",
        "PASS (frozen accepts)",
        f"{r_axis_h0.decision}; frozen_ok={axis_h0_ok}",
        r_axis_h0.decision == "PASS" and axis_h0_ok,
    )
    record(
        "verify_axis_eml (H1: y=0)",
        "DOMAIN_ERROR (frozen CertificateError excludes zero)",
        f"{r_axis_h1.decision}; {axis_h1_msg}",
        r_axis_h1.decision == "DOMAIN_ERROR" and (not axis_h1_ok) and "excludes zero" in axis_h1_msg,
    )
    record(
        "certify_axis_eml (H1: y=0)",
        "DOMAIN_ERROR (before any series runs)",
        f"{axis_cert0_msg}",
        (not axis_cert0_ok) and axis_cert0_msg.startswith("DomainError:"),
    )
    # Proof object untouched across H0/H1
    assert axis_proof.exp.bound == rm.Interval(Q(1), Q(1))
    assert axis_proof.log_modulus.bound == rm.Interval(Q(0), Q(0))
    assert axis_proof.pi is None

    # --- 2. make_log / check_log (Phase 3: 1+0i vs 0 vs [-1, 1], shared LogProof) ---
    z_one = cm.Value(cm.point(Q(1)), cm.point(Q(0)))
    z_zero = cm.Value(cm.point(Q(0)), cm.point(Q(0)))
    z_straddle = cm.Value(cm.Interval(Q(-1), Q(1)), cm.point(Q(0)))
    log_proof = cm.make_log(z_one, Q(1))
    assert log_proof.pi.bound == cm.Interval(Q(505, 162), Q(6115, 1944))
    assert log_proof.pi.terms == 2
    assert log_proof.low.bound == cm.Interval(Q(0), Q(0))
    assert log_proof.high.bound == cm.Interval(Q(0), Q(0))

    log_h0_ok, log_h0_msg = _capture_exc(lambda: cm.check_log(z_one, log_proof))
    log_h1z_ok, log_h1z_msg = _capture_exc(lambda: cm.check_log(z_zero, log_proof))
    log_h1s_ok, log_h1s_msg = _capture_exc(lambda: cm.check_log(z_straddle, log_proof))

    n_one = interval_norm_sq_bounds(Q(1), Q(1))
    n_zero = interval_norm_sq_bounds(Q(0), Q(0))
    n_straddle = interval_norm_sq_bounds(Q(-1), Q(1))
    r_log_h0 = sep_zero_guard(*n_one, surface="make_log(1+0i)", host_inputs=("LogProof(tol=1,ln=[0,0],PiProof(2,[505/162,6115/1944]))",))
    r_log_h1z = sep_zero_guard(*n_zero, surface="make_log(0+0i)", host_inputs=("LogProof(tol=1,ln=[0,0],PiProof(2,[505/162,6115/1944]))",))
    r_log_h1s = sep_zero_guard(*n_straddle, surface="make_log([-1,1])", host_inputs=("LogProof(tol=1,ln=[0,0],PiProof(2,[505/162,6115/1944]))",))

    record(
        "make_log / check_log (H0: 1+0i)",
        "PASS (norm=[1,1])",
        f"{r_log_h0.decision}; norm=[{n_one[0]},{n_one[1]}]; frozen_ok={log_h0_ok}",
        r_log_h0.decision == "PASS" and n_one == (Q(1), Q(1)) and log_h0_ok,
    )
    record(
        "make_log / check_log (H1: 0+0i)",
        "DOMAIN_ERROR (norm=[0,0])",
        f"{r_log_h1z.decision}; {log_h1z_msg}",
        r_log_h1z.decision == "DOMAIN_ERROR" and n_zero == (Q(0), Q(0)) and (not log_h1z_ok) and log_h1z_msg.startswith("DomainError:"),
    )
    record(
        "make_log / check_log (H1: [-1,1])",
        "UNRESOLVED (norm=[0,1])",
        f"{r_log_h1s.decision}; norm=[{n_straddle[0]},{n_straddle[1]}]; {log_h1s_msg}",
        r_log_h1s.decision == "UNRESOLVED" and n_straddle == (Q(0), Q(1)) and (not log_h1s_ok) and log_h1s_msg.startswith("Unresolved:"),
    )

    # --- 3. verify_tree (Phase 3: Gate(1,1) 4-bit endpoint series, right leaf 1 vs 0) ---
    gate_proof = rm.at_precision(rm.Gate(Q(1), Q(1)), 4)
    assert gate_proof.endpoints[0].bound == rm.Interval(Q(163, 60), Q(11743, 4320))
    assert gate_proof.endpoints[1].bound == rm.Interval(Q(163, 60), Q(11743, 4320))
    assert gate_proof.endpoints[2].bound == rm.Interval(Q(0), Q(0))
    assert gate_proof.endpoints[3].bound == rm.Interval(Q(0), Q(0))

    gate_proof_y0 = dc_replace(gate_proof, y=rm.Interval(Q(0), Q(0)))
    tree_h0_ok, tree_h0_msg = _capture_exc(lambda: rm.verify_tree(rm.Gate(Q(1), Q(1)), gate_proof))
    tree_h1_ok, tree_h1_msg = _capture_exc(lambda: rm.verify_tree(rm.Gate(Q(1), Q(0)), gate_proof_y0))
    tree_neg_ok, tree_neg_msg = _capture_exc(lambda: rm.at_precision(rm.Gate(Q(1), Q(-1)), 4))

    r_tree_h0 = sep_zero_guard(Q(1), Q(1), surface="verify_tree(Gate(1,1))", host_inputs=("GateProof(exp(1)=[163/60,11743/4320],ln(1)=[0,0])",))
    r_tree_h1 = sep_zero_guard(Q(0), Q(0), surface="verify_tree(Gate(1,0))", host_inputs=("GateProof(exp(1)=[163/60,11743/4320],ln(1)=[0,0])",))

    record(
        "verify_tree (H0: Gate(1,1))",
        "PASS (exp(1)=[163/60,11743/4320])",
        f"{r_tree_h0.decision}; frozen_ok={tree_h0_ok}",
        r_tree_h0.decision == "PASS" and tree_h0_ok,
    )
    record(
        "verify_tree (H1: Gate(1,0))",
        "DOMAIN_ERROR (frozen CertificateError: logarithm domain not certified)",
        f"{r_tree_h1.decision}; {tree_h1_msg}",
        r_tree_h1.decision == "DOMAIN_ERROR" and (not tree_h1_ok) and "logarithm domain not certified" in tree_h1_msg,
    )
    record(
        "at_precision (H1: Gate(1,-1))",
        "DOMAIN_ERROR (upper bound -1)",
        f"{tree_neg_msg}",
        (not tree_neg_ok) and tree_neg_msg.startswith("DomainError:") and "-1" in tree_neg_msg,
    )

    # --- 4. Locked norm residuals (E3.norm, E4.norm.cosine, E4.norm.cosh) ---
    # E3.norm: 2i (norm 4) vs 0 (norm 0)
    e3_num = cm.Value(cm.point(Q(1)), cm.point(Q(0)))
    e3_h0_norm = interval_norm_sq_bounds(Q(0), Q(0), Q(2), Q(2))
    e3_h1_norm = interval_norm_sq_bounds(Q(0), Q(0), Q(0), Q(0))
    assert e3_h0_norm == (Q(4), Q(4))
    assert e3_h1_norm == (Q(0), Q(0))
    e3_h0_ok, _ = _capture_exc(lambda: cm.over(e3_num, cm.Value(cm.point(Q(0)), cm.point(Q(2)))))
    e3_h1_ok, e3_h1_msg = _capture_exc(lambda: cm.over(e3_num, cm.Value(cm.point(Q(0)), cm.point(Q(0)))))
    r_e3_h0 = sep_zero_guard(*e3_h0_norm, surface="E3.norm (2i)", host_inputs=("divisor=2i",))
    r_e3_h1 = sep_zero_guard(*e3_h1_norm, surface="E3.norm (0)", host_inputs=("divisor=0",))
    record(
        "E3.norm (H0: 4 / H1: 0)",
        "H0 PASS (4) | H1 DOMAIN_ERROR (0)",
        f"H0={r_e3_h0.decision} ({e3_h0_norm[0]}); H1={r_e3_h1.decision} ({e3_h1_msg})",
        r_e3_h0.decision == "PASS" and e3_h0_ok and r_e3_h1.decision == "DOMAIN_ERROR" and (not e3_h1_ok) and e3_h1_msg.startswith("DomainError:"),
    )

    # E4.norm.cosine: [17/18, 1] (norm.lo=289/324) vs [0, 1] (norm=[0,1])
    e4c_h0_norm = interval_norm_sq_bounds(Q(17, 18), Q(1))
    e4c_h1_norm = interval_norm_sq_bounds(Q(0), Q(1))
    assert e4c_h0_norm == (Q(289, 324), Q(1))
    assert e4c_h1_norm == (Q(0), Q(1))
    e4c_h0_ok, _ = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(53, 162), Q(1, 3)), cm.Interval(Q(0), Q(0))), cm.Value(cm.Interval(Q(17, 18), Q(1)), cm.Interval(Q(0), Q(0)))))
    e4c_h1_ok, e4c_h1_msg = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(53, 162), Q(1, 3)), cm.Interval(Q(0), Q(0))), cm.Value(cm.Interval(Q(0), Q(1)), cm.Interval(Q(0), Q(0)))))
    r_e4c_h0 = sep_zero_guard(*e4c_h0_norm, surface="E4.norm.cosine ([17/18,1])", host_inputs=("cosine=[17/18,1]",))
    r_e4c_h1 = sep_zero_guard(*e4c_h1_norm, surface="E4.norm.cosine ([0,1])", host_inputs=("cosine=[0,1]",))
    record(
        "E4.norm.cosine (H0: 289/324 / H1: 0)",
        "H0 PASS (289/324) | H1 UNRESOLVED ([0,1])",
        f"H0={r_e4c_h0.decision} ({e4c_h0_norm[0]}); H1={r_e4c_h1.decision} ({e4c_h1_msg})",
        r_e4c_h0.decision == "PASS" and e4c_h0_ok and r_e4c_h1.decision == "UNRESOLVED" and (not e4c_h1_ok) and e4c_h1_msg.startswith("Unresolved:"),
    )

    # E4.norm.cosh: [206/201, 103/96] (norm.lo=42436/40401) vs [-1/18, 103/96] (norm.lo=0)
    e4h_h0_norm = interval_norm_sq_bounds(Q(206, 201), Q(103, 96))
    e4h_h1_norm = interval_norm_sq_bounds(Q(-1, 18), Q(103, 96))
    assert e4h_h0_norm[0] == Q(42436, 40401)
    assert e4h_h1_norm[0] == Q(0) and e4h_h1_norm[1] > 0
    e4h_h0_ok, _ = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(7, 24), Q(2185, 6432)), cm.Interval(Q(0), Q(0))), cm.Value(cm.Interval(Q(206, 201), Q(103, 96)), cm.Interval(Q(0), Q(0)))))
    e4h_h1_ok, e4h_h1_msg = _capture_exc(lambda: cm.over(cm.Value(cm.Interval(Q(7, 24), Q(2185, 6432)), cm.Interval(Q(0), Q(0))), cm.Value(cm.Interval(Q(-1, 18), Q(103, 96)), cm.Interval(Q(0), Q(0)))))
    r_e4h_h0 = sep_zero_guard(*e4h_h0_norm, surface="E4.norm.cosh ([206/201,103/96])", host_inputs=("cosh=[206/201,103/96]",))
    r_e4h_h1 = sep_zero_guard(*e4h_h1_norm, surface="E4.norm.cosh ([-1/18,103/96])", host_inputs=("cosh=[-1/18,103/96]",))
    record(
        "E4.norm.cosh (H0: 42436/40401 / H1: 0)",
        "H0 PASS (42436/40401) | H1 UNRESOLVED (norm.lo=0)",
        f"H0={r_e4h_h0.decision} ({e4h_h0_norm[0]}); H1={r_e4h_h1.decision} ({e4h_h1_msg})",
        r_e4h_h0.decision == "PASS" and e4h_h0_ok and r_e4h_h1.decision == "UNRESOLVED" and (not e4h_h1_ok) and e4h_h1_msg.startswith("Unresolved:"),
    )

    # --- 5. Layer 2 & 3 cumulative sweeps: real_guard, certify_series("ln"), and scale ladder ---
    rg_cases = [
        (Q(1), Q(1), "PASS"),
        (Q(1, 2), Q(1), "PASS"),
        (Q(0), Q(0), "DOMAIN_ERROR"),
        (Q(-1), Q(-1), "DOMAIN_ERROR"),
        (Q(-1), Q(1), "UNRESOLVED"),
        (Q(0), Q(1), "UNRESOLVED"),
    ]
    rg_ok = True
    for lo, hi, exp_dec in rg_cases:
        rec = sep_zero_guard(lo, hi, surface="real-positive", host_inputs=("none",), channel="positive-domain")
        f_ok, f_msg = _capture_exc(lambda lo=lo, hi=hi: cm.real_guard(cm.Value(cm.Interval(lo, hi), cm.point(Q(0))), "real-positive"))
        expected_frozen = (exp_dec == "PASS" and f_ok) or (exp_dec == "DOMAIN_ERROR" and f_msg.startswith("DomainError:")) or (exp_dec == "UNRESOLVED" and f_msg.startswith("Unresolved:"))
        if rec.decision != exp_dec or not expected_frozen:
            rg_ok = False
    record(
        "real-positive (6-case Phase 3 matrix)",
        "2 PASS / 2 DOMAIN_ERROR / 2 UNRESOLVED",
        "all 6 match frozen real_guard" if rg_ok else "MISMATCH",
        rg_ok,
    )

    # certify_series("ln", 0 / -1) refused before any term
    ln0_ok, ln0_msg = _capture_exc(lambda: rm.certify_series("ln", Q(0), Q(1)))
    lnn_ok, lnn_msg = _capture_exc(lambda: rm.certify_series("ln", Q(-1), Q(1)))
    record(
        "certify_series('ln', 0 / -1)",
        "DOMAIN_ERROR on both",
        f"ln(0)={ln0_msg.split(':')[0]}; ln(-1)={lnn_msg.split(':')[0]}",
        (not ln0_ok) and ln0_msg.startswith("DomainError:") and (not lnn_ok) and lnn_msg.startswith("DomainError:"),
    )

    # Parameterized exact-rational scale ladder: eps = 10^-k for k in {1, 2, 4, 8, 16, 32}
    sweep_ok = True
    exponents = (1, 2, 4, 8, 16, 32)
    for k in exponents:
        eps = Q(1, 10**k)
        # strictly positive [eps, 2*eps]
        if sep_zero_guard(eps, 2 * eps, surface=f"sweep_pos_1e-{k}", host_inputs=("none",)).decision != "PASS":
            sweep_ok = False
        # touching zero from right [0, eps]
        if sep_zero_guard(Q(0), eps, surface=f"sweep_touch_r_1e-{k}", host_inputs=("none",)).decision != "UNRESOLVED":
            sweep_ok = False
        # straddling zero [-eps, eps]
        if sep_zero_guard(-eps, eps, surface=f"sweep_straddle_1e-{k}", host_inputs=("none",)).decision != "UNRESOLVED":
            sweep_ok = False
        # touching zero from left [-eps, 0]
        if sep_zero_guard(-eps, Q(0), surface=f"sweep_touch_l_1e-{k}", host_inputs=("none",)).decision != "DOMAIN_ERROR":
            sweep_ok = False
        # strictly negative [-2*eps, -eps]
        if sep_zero_guard(-2 * eps, -eps, surface=f"sweep_neg_1e-{k}", host_inputs=("none",)).decision != "DOMAIN_ERROR":
            sweep_ok = False
        # norm^2 of complex point (eps, eps) -> 2*eps^2 > 0
        n_lo, n_hi = interval_norm_sq_bounds(eps, eps, eps, eps)
        if n_lo != 2 * eps * eps or n_hi != 2 * eps * eps:
            sweep_ok = False
    # Reject float inputs explicitly
    float_rejected = False
    try:
        sep_zero_guard(0.5, 1.0, surface="float_reject", host_inputs=("none",))  # type: ignore[arg-type]
    except TypeError:
        float_rejected = True
    sweep_ok = sweep_ok and float_rejected
    record(
        "Scale ladder (1e-1..1e-32 + float rejection)",
        "30/30 exact rational boundary checks + TypeError on float",
        "OK" if sweep_ok else "FAILED",
        sweep_ok,
    )

    # --- 6. Adversarial non-axis complex boxes (coordinate straddle vs norm.lo) ---
    non_axis_cases = [
        ("re=[-1,1], im=[1/2,1]", Q(-1), Q(1), Q(1, 2), Q(1), Q(1, 4), Q(2), "PASS"),
        ("re=[1/2,1], im=[-1,1]", Q(1, 2), Q(1), Q(-1), Q(1), Q(1, 4), Q(2), "PASS"),
        ("re=[-1,1], im=[-1,1]", Q(-1), Q(1), Q(-1), Q(1), Q(0), Q(2), "UNRESOLVED"),
    ]
    unit_num = cm.Value(cm.point(Q(1)), cm.point(Q(0)))
    for label, rlo, rhi, ilo, ihi, exp_nlo, exp_nhi, exp_dec in non_axis_cases:
        n_lo, n_hi = interval_norm_sq_bounds(rlo, rhi, ilo, ihi)
        rec = sep_zero_guard(n_lo, n_hi, surface=f"non_axis({label})", host_inputs=("box=exact_Q",))
        z = cm.Value(cm.Interval(rlo, rhi), cm.Interval(ilo, ihi))
        ov_ok, ov_msg = _capture_exc(lambda z=z: cm.over(unit_num, z))
        ml_ok, ml_msg = _capture_exc(lambda z=z: cm.make_log(z, Q(1)))
        if exp_dec == "PASS":
            frozen_match = ov_ok and ml_ok
            detail = f"{rec.decision}; norm=[{n_lo},{n_hi}]; over_ok={ov_ok}; make_log_ok={ml_ok}"
        else:
            frozen_match = (not ov_ok) and ov_msg.startswith("Unresolved:") and (not ml_ok) and ml_msg.startswith("Unresolved:")
            detail = f"{rec.decision}; norm=[{n_lo},{n_hi}]; over={ov_msg.split(':')[0]}; make_log={ml_msg.split(':')[0]}"
        record(
            f"Non-axis box ({label})",
            f"{exp_dec} (norm=[{exp_nlo},{exp_nhi}])",
            detail,
            rec.decision == exp_dec and (n_lo, n_hi) == (exp_nlo, exp_nhi) and frozen_match,
        )

    return rows


def main() -> int:
    pre = verify_locked_hashes()
    rows = run_all_checks()
    post = verify_locked_hashes()
    assert pre == post, "Phase 1-4 or index hash changed during execution"

    all_ok = all(ok for _, _, _, ok in rows)
    print(f"Extension: {EXTENSION_TAG}")
    print(f"Root: separation from zero (single-root, outside D/T/B/R)")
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
