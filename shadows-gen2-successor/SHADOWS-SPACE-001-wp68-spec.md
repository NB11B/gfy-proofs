# SHADOWS-SPACE-001 — Work Package 6.8 Spec: First Real-Gap Target & Order-2 Higher-Order DTBR Operators

## 1. Real Gap Provenance

- **Source A:** `Work/formal-math/ShadowsSpace001Thirds.lean` (lines `36–166`) — proves invariants for all finite depths `state n` over `denom n = 4^n = 2^(2*n)`.
- **Source B:** `Work/formal-math/ShadowsSpace001FreezeOrder.lean` (lines `95–162`) — hardcodes only depth-1 snapshot `cUnfinishedD1 = ⟨2, 1, 1, 4⟩` and proves `same_ratio_diff_ternary` only for `n = 1`.
- **Secondary scan note:** `Work/formal-math/3sum-apsp/Challenge/PaperStatements.lean` contains Mathlib-dependent `by sorry` challenge stubs. WP 6.8 selects the self-contained Mathlib-free unbridged gap directly linking `ShadowsSpace001Thirds.lean` and `ShadowsSpace001FreezeOrder.lean`.

## 2. Stage 1b — Gap-Type & Operator-Order Classification

| target | gap_type | operator_order | status | lean_rc | axioms_ok |
| --- | --- | ---: | --- | ---: | --- |
| `real_gap_thirds_to_freeze_order_all_depths` | `BRIDGE_GAP` | `1` | `CLOSED_AND_FOLDED_BACK` | `0` | `True` |
| `higher_order_comp_iter_conj_freeze_swap` | `META_OPERATOR_GAP` | `2` | `CLOSED_AND_FOLDED_BACK` | `0` | `True` |
| `finite_dyadic_exact_third_collapse` | `MISSING_BASE_OPERATOR` | `1` | `UNFINISHED` | `1` | `False` |

### Verified Order-2 Proof Obligations (`higher_order_dtbr_ops.lean`)

All 6 theorems compiled cleanly in Lean 4.37.1 (`rc = 0`, zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib):
- `DTBRHigherOrder.Q.eqv_trans`
- `DTBRHigherOrder.omega_conserved_comp`
- `DTBRHigherOrder.omega_conserved_iter`
- `DTBRHigherOrder.omega_conserved_conj`
- `DTBRHigherOrder.swap01_is_inverse_pair`
- `DTBRHigherOrder.swap01_swap12_do_not_commute_at_e0`

## 3. Determinism & Immutability

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`466a7fe6a565e32aaa4af7ae3688bab16471c00520ef0e71f514a9c5589ab901`) and candidate sequence SHA-256 (`ca0fb02d7f93176767e6cb87377aea2cca78ed27ffce0eb927f5d80e8e7f5812`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** `make -f Makefile.all149 verify-all-149` exited `0` (`149/149 SHA-256 verified`); all `155` protected files (`149` locked + `3` WP 9.7 + `3` WP 6.7) verified unchanged.
