# SHADOWS-SPACE-001 — Work Package 6.12 Spec: `PowTable` `b = 0` Boundary & `3sum-apsp` `Odometer` Transfer

## 1. Purpose

After locking **WP 6.11** behind **WP 9.11** (`GLOBAL-MANIFEST-196.json`), WP 6.12 pairs:
1. **Adversarial `PowTable` `b = 0` boundary check:** Proves `(0 - 1) * powSum 0 1 + 1 ≠ 0 ^ 1` (due to `Nat` subtraction truncating `0 - 1 = 0`), confirming the `hb : 1 ≤ b` guard is essential and Lean 4 rejects `bad_powSum_no_guard` (`rc = 1`).
2. **Second non-Shadows transfer (`3sum-apsp` `Odometer`):** Formalizes `incDigits n l` and `incTime len = 14 * len + 5` standalone without Mathlib, proving length preservation, strict digit bounds `< n`, and exact per-digit step conservation.

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRCrossDomainWP612.powSum_zero_counterexample` | `0` | `True` | admitted |
| `DTBRCrossDomainWP612.length_incDigits` | `0` | `True` | admitted |
| `DTBRCrossDomainWP612.incDigits_all_lt` | `0` | `True` | admitted |
| `DTBRCrossDomainWP612.incTime_step_conservation` | `0` | `True` | admitted |
| `bad_powSum_no_guard` | `1` | `False` | rejected (`rc != 0`) |

- **Odometer wrap-around sweep:** `9/9` rows across `b ∈ {2, 3, 4}` × `len ∈ {2, 3, 4}` passed exact carry wrap-around.
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`4477e87c0c9d556d9061b3359d18a220b08de6d779764724256735502806e396`) and candidate sequence SHA-256 (`9e15ed0b3d0a59964471c6168e5f2958c016fe16be40ea9af5b459e7a86fecd4`).
- **Immutability:** `make -f Makefile.all196 verify-all-196` exited `0` (`196/196 SHA-256 verified`); all `199` protected files (`196` locked + `3` WP 9.11 runners) verified unchanged.
