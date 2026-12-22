# SHADOWS-SPACE-001 — Work Package 6.27 Spec
## Dyadic Growth Bound & Breaking the `3^1` Ceiling (`dtbr_order_n_v4`)

### Goal
1. **Formalize the dyadic denominator-growth law** universally in standalone, Mathlib-free Lean 4.37.1 (`doubleMid01_denom_exact`, `dyadic_iter_pow2_bound`).
2. **Break the `max_base_3_exp = 1` ceiling** diagnosed in WP 6.22 / WP 6.26 by introducing the non-collapsing ternary mixer `tripleMid01(w0, w1, w2, w3) = ((2*w0 + w1)/3, (w0 + 2*w1)/3, w2, w3)` and verifying exact ternary denominator progression `3^1 → 3^2 → 3^3 → 3^4 → 3^5` (`3, 9, 27, 81, 243`) with exact `Ω = 1` conservation.

### Artifacts
- `/home/nb11bdev/Work/formal-math/dtbr_order_n_v4/dyadic_bound_and_ternary_break.lean`
- `/home/nb11bdev/Work/shadows-gen2-successor/dtbr_wp627_break_3ceiling_harness.py`
- `/home/nb11bdev/Work/shadows-gen2-successor/dtbr_wp627_break_3ceiling_receipts.json`
- `/home/nb11bdev/Work/shadows-gen2-successor/SHADOWS-SPACE-001-wp627-spec.md`

### Lean 4.37.1 Verification Summary
- Strict `#print axioms` allowlist: `{propext, Classical.choice, Quot.sound}` or empty (zero Mathlib, zero `sorry`, zero `native_decide`).
- `DTBROrderNV4.doubleMid01_denom_exact`: `lean_rc = 0`, `axioms = []`.
- `DTBROrderNV4.dyadic_iter_pow2_bound`: `lean_rc = 0`, `axioms = [propext]` (uses local recursive helper `iterMul2` to remain Mathlib-free).
- `DTBROrderNV4.tripleMid01_iter2_hits_denom_9`: `lean_rc = 0`, `axioms = [propext]` (`(5/9, 4/9, 0, 0)`).
- `DTBROrderNV4.tripleMid01_iter3_hits_denom_27`: `lean_rc = 0`, `axioms = [propext]` (`(14/27, 13/27, 0, 0)`).

### Exact-Rational Progression (`fractions.Fraction`, zero floats, zero RNG)
| Step `k` | `w0` | `w1` | Denominator | `Ω` Conserved |
| ---: | --- | --- | ---: | --- |
| 1 | `2/3` | `1/3` | `3` | `true` |
| 2 | `5/9` | `4/9` | `9` | `true` |
| 3 | `14/27` | `13/27` | `27` | `true` |
| 4 | `41/81` | `40/81` | `81` | `true` |
| 5 | `122/243` | `121/243` | `243` | `true` |

### Determinism & Read-Only Guarantees
- Byte-identical across `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` (`cmp` exit `0`).
- Candidate sequence SHA-256: `6b11d21a479a6902e6f5177e08aea3985e4bcf59fbe7ea0a0e56bab16dec91c9`.
- Static AST check confirmed `float_free = true`, `rng_free = true`.
- Protected files checked: `281` (`GLOBAL-MANIFEST-278.json` + 3 WP 9.21 runners), all unchanged.
