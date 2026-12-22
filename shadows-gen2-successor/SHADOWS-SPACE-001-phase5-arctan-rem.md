# SHADOWS-SPACE-001 — Phase 5 Extension (Work Package 5.3): `alternating arctan remainder`

> **Extension tag:** `EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR`
> **Companion script:** `Work/shadows-gen2-successor/ext_arctan_rem_test.py`
> **Script SHA-256:** `960a2ecb9b841a79a3e2bce8073c5a59f0b76e67b84e9d5f0f334e4c41ee4587`
> **Run status:** `python3 ext_arctan_rem_test.py` — exit code `0` (`6/6` checks passed)

This note specifies and logs the third and final upstream single-root extension outside the frozen `D/T/B/R` rule set. With Work Packages 5.1 (`separation from zero`), 5.2 (`series tail`), and 5.3 (`alternating arctan remainder`) verified, all three upstream Phase 4 roots have standalone six-condition extensions while `SHADOWS-SPACE-001-index.md` and Phases 1–4 remain strictly read-only.

## 1. Phase 4 Extension Gate Compliance (All 6 Conditions)

- [x] **Condition 1 — Single root named:** `alternating arctan remainder` (`atan_bound` / `pi_bound` / `verify_pi`) only.
- [x] **Condition 2 — Upstream seeds declared as named host inputs:** Included partial sums, term counts, next terms, and tolerances are passed in via `ArctanRemReceipt.host_inputs` and never derived by this extension.
- [x] **Condition 3 — Separates `H0` from `H1` on the retained distinctions:**
  - Alternating bracket (`arctan-bracket` channel): exact 1-term Machin bracket `[505/162, 10/3]` (`PASS`, width `35/162`) vs. doubled next terms `[235/81, 10/3]` (`CERTIFICATE_ERROR`).
  - Fixed-proof width comparison (`width` channel, `tested - threshold`, kept off Hausdorff): `35/162 - 1 = -127/162 <= 0` (`PASS`) vs. `35/162 - 1/10 = 47/405 > 0` (`UNRESOLVED`).
  - Exact `fractions.Fraction` arithmetic only; floats raise `TypeError`.
- [x] **Condition 4 — All 11 prior locked files unmodified:** Verified by pre-run and post-run SHA-256 equality (Section 3).
- [x] **Condition 5 — Phase 2 storage block respected:** No stage table, retained-receipt map, or owner-to-stage index is introduced. `ArctanRemReceipt` is a frozen stateless dataclass.
- [x] **Condition 6 — Marked as an external extension:** Explicitly tagged `EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR` outside the frozen `D/T/B/R` set.

## 2. Test Results (Read-Only Against Frozen `shadow_real_eml.py`)

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `1-term pi_bound (H0: [505/162, 10/3])` | `PASS (width 35/162)` | `PASS; width=35/162; frozen_ok=True` | PASS |
| `1-term pi_bound (H1: [235/81, 10/3] doubled)` | `CERTIFICATE_ERROR (frozen CertificateError)` | `CERTIFICATE_ERROR; CertificateError` | PASS |
| `1-term fixed width vs tol=1 (H0)` | `PASS (diff = -127/162 <= 0)` | `PASS; diff=-127/162` | PASS |
| `1-term fixed width vs tol=1/10 (H1)` | `UNRESOLVED (diff = 47/405 > 0)` | `UNRESOLVED; diff=47/405` | PASS |
| `2-term pi_bound (tol=1/10)` | `PASS ([505/162, 6115/1944], width=55/1944)` | `PASS; [505/162,6115/1944]; w=55/1944; frozen_ok=True` | PASS |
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
| `SHADOWS-SPACE-001-phase5-series-tail.md` | `c9d71ff724b9d9670b01e099853281137c7ffd4c8d11e132b0657acd9de33fbe` |
| `ext_series_tail_test.py` | `5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94` |

## 4. Next Steps

All three upstream Phase 4 roots (`separation from zero`, `series tail`, `alternating arctan remainder`) and the standalone Phase 2 composition contracts are now verified outside `D/T/B/R`.

1. **Next Falsification Check (Depth):** Verify `atan_bound(z, terms)` error sign-alternation and endpoint monotonicity for $terms \in \{0, 1, 2, 4, 8\}$ on $z \in \{0, 1/3, 1/2, 9/10\}$ and reject $z \ge 1$ or $z < 0$.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open the downstream Phase 3 items with all three roots declared as named host inputs: **branch bit** (`certify_axis_eml`, `y < 0`) and **trig certificates** (`E1`–`E4` locked 11-component residual vector).
