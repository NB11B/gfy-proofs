# SHADOWS-SPACE-001 — Phase 5 Extension (Work Package 5.4): `branch bit`

> **Extension tag:** `EXT-PHASE5-BRANCH-BIT-OUTSIDE-DTBR`
> **Companion script:** `Work/shadows-gen2-successor/ext_branch_bit_test.py`
> **Script SHA-256:** `7e2171f671cb72b6fce0eae2dedcddf33672d633dfda7c6b10ca1db4e9ef20e7`
> **Run status:** `python3 ext_branch_bit_test.py` — exit code `0` (`5/5` checks passed)

This note specifies and logs the first downstream Phase 3 extension outside the frozen `D/T/B/R` rule set: **`branch bit` (`certify_axis_eml`, `y < 0`)**. All three upstream Phase 5 roots and the Phase 1 sign fiber are declared as named host inputs.

## 1. Declared Host Inputs & Gate Compliance

- **Single downstream target:** `branch bit` only (kept separate from `trig certificates E1–E4`).
- **Named host inputs:**
  1. `sep_zero` (`EXT-PHASE5-SEP-ZERO-OUTSIDE-DTBR`) — refuses `y == 0` before any series runs.
  2. `series_tail` (`EXT-PHASE5-SERIES-TAIL-OUTSIDE-DTBR`) — supplies `exp(0) = [1, 1]` and `ln(1) = [0, 0]`.
  3. `arctan_rem` (`EXT-PHASE5-ARCTAN-REM-OUTSIDE-DTBR`) — supplies `PiProof(2 terms, [505/162, 6115/1944])` when `y < 0`.
  4. `phase1_sign_fiber` — supplies the branch sign test `y < 0`.
- **Phase 2 storage block respected:** No stage table, retained-receipt map, or owner-to-stage index is introduced. `BranchBitReceipt` is a frozen stateless dataclass.
- **Exact rationals only:** `fractions.Fraction`; float inputs raise `TypeError`.

## 2. Test Results (Read-Only Against Frozen `shadow_real_eml.py` + Both `C′` Entrypoints)

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `Shared magnitude proofs (y=1 vs y=-1, 4 bits)` | `exp=[1,1], ln=[0,0] identical; pi flips None vs [505/162,6115/1944]` | `shared=True; vals=True; pi_flip=True` | PASS |
| `Branch receipt H0 (y=1) & H1 (y=-1)` | `H0=POS_BRANCH [0,0]; H1=NEG_BRANCH [-6115/1944,-505/162]` | `H0=POS_BRANCH (0,0); H1=NEG_BRANCH (-6115/1944,-505/162)` | PASS |
| `Cross-branch mismatches & y=0 refusal` | `2x CertificateError (wrong side) + DomainError (y=0)` | `pos_on_neg=CertificateError; neg_on_pos=CertificateError; y0=DomainError/DOMAIN_ERROR` | PASS |
| `C' parity (standalone + live signed pi slot)` | `505/162, 6115/1944, -6115/1944, -505/162 exact` | `standalone=True (505/162,6115/1944,-6115/1944,-505/162); live=True (505/162,6115/1944,-6115/1944,-505/162)` | PASS |
| `Float rejection (all 3 args)` | `3/3 TypeError on float` | `3/3 raised TypeError` | PASS |

## 3. Read-Only SHA-256 Verification (Pre == Post)

All 15 prior locked files matched byte-for-byte (`SHADOWS-SPACE-001-index.md`, Phases 1–4, Option B, Option A, WP 5.2, WP 5.3, and `C′` parity cross-check).

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test arbitrary signed rational axis points (e.g., `y = -1/3`, `y = 1/3`, `y = -1/10^8`) confirming `branch_bit` tracks sign exclusively and never confuses small negative magnitude with `y == 0`.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open **Work Package 5.5 — `trig certificates (E1–E4)`** across the locked 11-component residual vector, including `C′` exact parity for all 11 coordinates (`1/162`, `1/18`, `-2/45`, `1/180`, `4061/6432`, `667717159/1020366720`, `4`, `17/18`, `1303/1206`, `289/324`, `42436/40401`).
