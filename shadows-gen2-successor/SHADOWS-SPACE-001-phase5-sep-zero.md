# SHADOWS-SPACE-001 — Phase 5 Extension (Option B): `separation from zero`

> **Extension tag:** `EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR`
> **Companion script:** `Work/shadows-gen2-successor/ext_sep_zero_test.py`
> **Script SHA-256:** `ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009`
> **Run status:** `python3 ext_sep_zero_test.py` — exit code `0` (`18/18` checks passed)

This note specifies and logs a single-root external extension outside the frozen `D/T/B/R` rule set. It does not discharge any Phase 1–4 host seed inside the frozen grammar, and it does not modify Phases 1–4, the master index, the five retained seeds, the 11 `H0`/`H1` pointers, or the locked vector.

## 1. Phase 4 Extension Gate Compliance (All 6 Conditions)

- [x] **Condition 1 — Single root named:** `separation from zero` only. Series tail, alternating arctan remainder, branch bit, and trig certificate remain retained host seeds.
- [x] **Condition 2 — Upstream seeds declared as named host inputs:** Every magnitude proof (`SeriesProof`), `AxisProof`, `LogProof`, `PiProof`, `GateProof`, and endpoint series passed into the guard is declared in `SepZeroReceipt.host_inputs` as a supplied host input and is never derived by this extension.
- [x] **Condition 3 — Separates `H0` from `H1` on the retained distinction:** Uses exact `fractions.Fraction` endpoints (no floats) to produce a three-way stateless receipt:
  - `lo > 0` → `PASS` (strictly positive lower endpoint),
  - `hi <= 0` → `DOMAIN_ERROR` (exact zero or strictly negative upper endpoint),
  - `lo <= 0 < hi` → `UNRESOLVED` (touches or straddles zero).
  Width and norm stay off the Hausdorff channel.
- [x] **Condition 4 — Phases 1–4, index, and locked vector unmodified:** Verified by pre-run and post-run SHA-256 equality (see Section 3).
- [x] **Condition 5 — Phase 2 storage block respected:** No stage table, retained-receipt map, or owner-to-stage index is introduced. `SepZeroReceipt` is a frozen stateless dataclass.
- [x] **Condition 6 — Marked as an external extension:** Explicitly tagged `EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR` outside the frozen `D/T/B/R` set.

## 2. Cumulative Test Results (Read-Only Against Frozen Replay)

Executed against `Work/shadow_ontology_replay/frozen/shadow_real_eml.py` and `shadow_complex_eml.py` (read-only):

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `verify_axis_eml (H0: y=1)` | `PASS` (frozen accepts) | `PASS; frozen_ok=True` | PASS |
| `verify_axis_eml (H1: y=0)` | `DOMAIN_ERROR` (frozen `CertificateError` excludes zero) | `DOMAIN_ERROR; CertificateError: axis EML excludes zero` | PASS |
| `certify_axis_eml (H1: y=0)` | `DOMAIN_ERROR` (before any series runs) | `DomainError: axis EML does not assign a finite value at y=0` | PASS |
| `make_log / check_log (H0: 1+0i)` | `PASS` (`norm=[1,1]`) | `PASS; norm=[1,1]; frozen_ok=True` | PASS |
| `make_log / check_log (H1: 0+0i)` | `DOMAIN_ERROR` (`norm=[0,0]`) | `DOMAIN_ERROR; DomainError: principal logarithm excludes zero` | PASS |
| `make_log / check_log (H1: [-1,1])` | `UNRESOLVED` (`norm=[0,1]`) | `UNRESOLVED; norm=[0,1]; Unresolved: logarithm enclosure does not separate the input from zero` | PASS |
| `verify_tree (H0: Gate(1,1))` | `PASS` (`exp(1)=[163/60,11743/4320]`) | `PASS; frozen_ok=True` | PASS |
| `verify_tree (H1: Gate(1,0))` | `DOMAIN_ERROR` (frozen `CertificateError: logarithm domain not certified`) | `DOMAIN_ERROR; CertificateError: logarithm domain not certified` | PASS |
| `at_precision (H1: Gate(1,-1))` | `DOMAIN_ERROR` (upper bound `-1`) | `DomainError: real ln operand is nonpositive: upper bound -1` | PASS |
| `E3.norm (H0: 4 / H1: 0)` | `H0 PASS (4) \| H1 DOMAIN_ERROR (0)` | `H0=PASS (4); H1=DOMAIN_ERROR (DomainError: zero divisor)` | PASS |
| `E4.norm.cosine (H0: 289/324 / H1: 0)` | `H0 PASS (289/324) \| H1 UNRESOLVED ([0,1])` | `H0=PASS (289/324); H1=UNRESOLVED (Unresolved: division enclosure does not separate the divisor from zero)` | PASS |
| `E4.norm.cosh (H0: 42436/40401 / H1: 0)` | `H0 PASS (42436/40401) \| H1 UNRESOLVED (norm.lo=0)` | `H0=PASS (42436/40401); H1=UNRESOLVED (Unresolved: division enclosure does not separate the divisor from zero)` | PASS |
| `real-positive (6-case Phase 3 matrix)` | `2 PASS / 2 DOMAIN_ERROR / 2 UNRESOLVED` | all 6 match frozen `real_guard` | PASS |
| `certify_series('ln', 0 / -1)` | `DOMAIN_ERROR` on both | `ln(0)=DomainError; ln(-1)=DomainError` | PASS |
| `Scale ladder (1e-1..1e-32 + float rejection)` | `30/30` exact rational boundary checks + `TypeError` on `float` | `OK` | PASS |
| `Non-axis box (re=[-1,1], im=[1/2,1])` | `PASS (norm=[1/4,2])` | `PASS; norm=[1/4,2]; over_ok=True; make_log_ok=True` | PASS |
| `Non-axis box (re=[1/2,1], im=[-1,1])` | `PASS (norm=[1/4,2])` | `PASS; norm=[1/4,2]; over_ok=True; make_log_ok=True` | PASS |
| `Non-axis box (re=[-1,1], im=[-1,1])` | `UNRESOLVED (norm=[0,2])` | `UNRESOLVED; norm=[0,2]; over=Unresolved; make_log=Unresolved` | PASS |

Notes:
- On `verify_axis_eml`, `AxisProof(exp=[1,1], ln=[0,0], pi=None)` stayed identical across `H0` and `H1`.
- On `make_log / check_log`, `LogProof(tol=1, low=[0,0], high=[0,0], PiProof(2 terms, [505/162, 6115/1944]))` stayed identical across `H0` and both `H1` cases.
- On `verify_tree`, all four endpoint series (including `exp(1) = [163/60, 11743/4320]`) stayed identical while replacing the right leaf with `0` and its leaf interval with `[0, 0]`.
- Exact `fractions.Fraction` arithmetic only; floating-point inputs raise `TypeError`.

## 3. Read-Only SHA-256 Verification (Pre == Post)

| File | SHA-256 |
| --- | --- |
| `SHADOWS-SPACE-001-index.md` | `657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a` |
| `SHADOWS-SPACE-001-phase1-rational.md` | `5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5` |
| `SHADOWS-SPACE-001-phase2-composition.md` | `8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59` |
| `SHADOWS-SPACE-001-phase3-analytic.md` | `ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8` |
| `SHADOWS-SPACE-001-phase4-regimes.md` | `608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d` |

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test adversarial complex boxes whose individual real/imaginary intervals straddle zero while `norm.lo` is still strictly positive (e.g., `re ∈ [-1, 1]`, `im ∈ [1/2, 1]` → `norm.lo = 1/4 > 0`), and verify `over` / `make_log` handle non-axis enclosures consistently.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open **Option A** as a standalone Phase 5 protocol spec covering all four Phase 2 fiber failures (*handoff identity*, *owner isolation*, *atomic refusal*, and *retention after `return_fan`*), and proceed to the remaining Phase 4 analytic roots (`exp_tail` series tail and `atan_bound` / `pi_bound` alternating remainder).
