# SHADOWS-SPACE-001 — Work Packages 6.28 & 6.29 Spec
## `tripleMid01` Universal Laws + Competing Order-N Sweep (`dtbr_order_n_v5`)

### WP 6.28 — Lean 4.37.1 Proofs (`triple_mid_omega_and_comm.lean`)
Standalone, Mathlib-free Lean 4.37.1 module (zero `sorry`, zero `native_decide`, strict `#print axioms` allowlist):
1. `DTBROrderNV5.tripleMid01_omega_conserved`: Universal `OmegaConserved` for `tripleMid01` across all `BaryState`.
2. `DTBROrderNV5.tripleMid01_doubleMid01_absorb_commute`: **Key algebraic correction** — on the *same* coordinate pair `(w0, w1)`, `tripleMid01` and `doubleMid01` commute and both collapse directly to `doubleMid01` (exact `Q.eqv` on all four coordinates).
3. `DTBROrderNV5.tripleMid01_swap12_do_not_commute_at_e1`: On *overlapping* pairs, `tripleMid01` and `swap12` genuinely do NOT commute at `e1` (`(0,0,1,0)` vs `(1/3,0,2/3,0)`).
4. `DTBROrderNV5.double_after_swap12_after_triple_mixed_denom_6`: Explicit mixed `2^1 * 3^1 = 6` witness `(doubleMid01 ∘ swap12 ∘ tripleMid01)(e1) = (1/6, 1/6, 2/3, 0)`.

### WP 6.29 — Order-N (`N ∈ {1..5}`) Recursive-Rewriter Sweep with `tripleMid01`
Compared directly against WP 6.25 (`1,904` classes, `max_b3 = 1`) and WP 6.26 (`max_b2 = 3k = [2, 3, 9, 12, 15]`):
- **Total raw / pre-pruned:** `2,105 / 10,497` (`20.1%`).
- **Cumulative classes:** `6,307` (`+4,403` vs. WP 6.25's `1,904` inside the same `per_order_budget = 24`).
- **Wavefront flip:** `max_base2_exp = 3` (capped) while `max_base3_exp` surges to **`15`** (`3^15`). At Order 5, **3,430 / 3,473 (98.8%)** novel classes are mixed `2^a · 3^b`, `43` are pure ternary, and **`0`** are pure dyadic.

| Order | Raw | Pre-Pruned | Cumulative Classes | `max_b2` | `max_b3` | Pure Dyadic | Pure Ternary | Mixed `2^a·3^b` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 63 | 32 | 29 | 2 | 3 | 12 | 3 | 7 |
| 2 | 858 | 485 | 248 | 3 | 9 | 50 | 30 | 139 |
| 3 | 2040 | 692 | 960 | 3 | 6 | 2 | 27 | 683 |
| 4 | 3192 | 521 | 2834 | 3 | 9 | 2 | 33 | 1839 |
| 5 | 4344 | 375 | 6307 | 3 | 15 | 0 | 43 | 3430 |

### Determinism & Integrity
- `PYTHONHASHSEED=11` vs. `PYTHONHASHSEED=999`: byte-identical (`cmp` exit `0`).
- Candidate sequence SHA-256: `ce51f753645ab5712c6eb38dc647c2e2254203bc25965263fedbecf8c671cc00`.
- Static AST verified: `float_free = true`, `rng_free = true`.
- Protected files checked: `288` (`GLOBAL-MANIFEST-285.json` + 3 WP 9.22 runners), all unchanged.
