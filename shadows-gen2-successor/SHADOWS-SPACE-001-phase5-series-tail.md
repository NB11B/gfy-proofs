# SHADOWS-SPACE-001 — Phase 5 Extension (Work Package 5.2): `series tail`

> **Extension tag:** `EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR`
> **Companion script:** `Work/shadows-gen2-successor/ext_series_tail_test.py`
> **Script SHA-256:** `5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94`
> **Run status:** `python3 ext_series_tail_test.py` — exit code `0` (`7/7` checks passed)

This note specifies and logs the second single-root external extension outside the frozen `D/T/B/R` rule set. It does not discharge any Phase 1–4 host seed inside the frozen grammar and leaves `SHADOWS-SPACE-001-index.md`, Phases 1–4, Option B, and Option A strictly read-only.

## 1. Phase 4 Extension Gate Compliance (All 6 Conditions)

- [x] **Condition 1 — Single root named:** `series tail` (`exp_tail` / `ln_tail` / width vs. tolerance) only. Alternating arctan remainder, separation from zero, branch bit, and trig certificate remain separate.
- [x] **Condition 2 — Upstream seeds declared as named host inputs:** Partial sums, shifts, term counts, and tolerances are passed in via `SeriesTailReceipt.host_inputs` and never derived by this extension.
- [x] **Condition 3 — Separates `H0` from `H1` on the retained distinctions:**
  - Formula tail match (`tail-formula` channel): exact `exp_tail` (`2/9` → `PASS`) vs. tampered tail (`4/9` → `CERTIFICATE_ERROR`).
  - Fixed-width tolerance comparison (`width` channel, `tested - threshold`, kept off Hausdorff): `5/96 - 1/10 = -23/480 <= 0` (`PASS`) vs. `5/96 - 1/1000 = 613/12000 > 0` (`UNRESOLVED`).
  - Exact `fractions.Fraction` arithmetic only; floats raise `TypeError`.
- [x] **Condition 4 — Phases 1–4, index, Option B, and Option A unmodified:** Verified by pre-run and post-run SHA-256 equality (Section 3).
- [x] **Condition 5 — Phase 2 storage block respected:** No stage table, retained-receipt map, or owner-to-stage index is introduced. `SeriesTailReceipt` is a frozen stateless dataclass.
- [x] **Condition 6 — Marked as an external extension:** Explicitly tagged `EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR` outside the frozen `D/T/B/R` set.

## 2. Test Results (Read-Only Against Frozen `shadow_real_eml.py`)

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `exp(1) 2-term tail (H0: 2/9)` | `PASS ([5/2, 49/18])` | `PASS; frozen_ok=True; hi=49/18` | PASS |
| `exp(1) 2-term tail (H1: 4/9 tampered)` | `CERTIFICATE_ERROR (frozen CertificateError)` | `CERTIFICATE_ERROR; CertificateError` | PASS |
| `exp(1) 3-term width vs 1/10 (H0)` | `PASS (width-tol = -23/480 <= 0)` | `PASS; diff=-23/480` | PASS |
| `exp(1) 3-term width vs 1/1000 (H1)` | `UNRESOLVED (width-tol = 613/12000 > 0)` | `UNRESOLVED; diff=613/12000` | PASS |
| `exp(1) tolerance ladder (1, 1/10, 1/100)` | `3/3 exact intervals & widths verified` | `OK` | PASS |
| `ln(2) stopping split (tol=1 vs tol=1/10)` | `[0, 3/4] (0 terms) \| [2/3, 25/36] (1 term)` | `tol=1:0..3/4 (0t); tol=1/10:2/3..25/36 (1t)` | PASS |
| `Float rejection (all 3 guards)` | `3/3 TypeError on float` | `3/3 raised TypeError` | PASS |

## 3. Read-Only SHA-256 Verification (Pre == Post)

| File | SHA-256 |
| --- | --- |
| `SHADOWS-SPACE-001-index.md` | `657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a` |
| `SHADOWS-SPACE-001-phase1-rational.md` | `5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5` |
| `SHADOWS-SPACE-001-phase2-composition.md` | `8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59` |
| `SHADOWS-SPACE-001-phase3-analytic.md` | `ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8` |
| `SHADOWS-SPACE-001-phase4-regimes.md` | `608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d` |
| `SHADOWS-SPACE-001-phase5-sep-zero.md` | `d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e` |
| `ext_sep_zero_test.py` | `ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009` |
| `SHADOWS-SPACE-001-phase5-composition-ext.md` | `4f25028858a4cf39888cea58f26db21276dba36c1213e253fe82d5e4d27be3e9` |
| `ext_composition_test.py` | `430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e` |

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test the exact tolerance boundary `width == tolerance` (e.g., `exp(1)` 4-term proof with `width = 1/100` against `tol = 1/100` vs. `tol = 1/100 - 1/10^12`).
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open **Work Package 5.3 — `alternating arctan remainder` (`atan_bound` / `pi_bound`)** as the third and final single-root Phase 4 extension, completing all three upstream roots before opening downstream **branch bit** and **trig certificates** (`E1`–`E4`).
