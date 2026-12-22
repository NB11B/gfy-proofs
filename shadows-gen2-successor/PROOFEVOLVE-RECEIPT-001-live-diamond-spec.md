# PROOFEVOLVE-RECEIPT-001 — Work Package 7.4: Live Lean 4 & `C′` Subprocess Wiring for `DiamondStore`

> **Harness:** `Work/shadows-gen2-successor/proofevolve_live_diamond_harness.py` (Python stdlib + `fractions.Fraction`; zero floats, zero simulated pass flags)
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_live_diamond_receipts.json`
> **Held-out Lean corpus:** `Work/formal-math/proofevolve_live_corpus/` (7 Mathlib-free `.lean` files)
> **Run status:** `python3 proofevolve_live_diamond_harness.py` — exit code `0`

## 1. Live Subprocess Admission Table

Every candidate was executed against both **`lean` 4.37.1 (`#print axioms`)** and **`cprime-standalone/cprime`** (compile + execute retained fraction):

| Candidate | `lean_rc` | `axioms_ok` | `cprime_ok` | Admitted | Axioms |
| --- | ---: | --- | --- | --- | --- |
| `P_shared` | 0 | `True` | `True` | **`True`** | `(none)` |
| `L_branch` | 0 | `True` | `True` | **`True`** | `(none)` |
| `R_branch` | 0 | `True` | `True` | **`True`** | `(none)` |
| `J_join` | 0 | `True` | `True` | **`True`** | `(none)` |
| `BAD_sorry` | 0 | **`False`** | `True` | **`False`** | `sorryAx` |
| `BAD_axiom` | 0 | **`False`** | `True` | **`False`** | `cheat_ax` |
| `BAD_cprime_distractor` | 0 | `True` | **`False`** | **`False`** | `(none)` |

## 2. Arm A vs. Arm B (Diamond Evaluation & Cross-Branch Masking)

| Arm | Valid Diamond | Branch-2 Distractor | False Closures | Masked |
| --- | --- | --- | --- | --- |
| `Arm A: Live-gated + exact GoalType memo` | `closed=True (4/4, rho=1)` | `closed=False (unfin=1)` | **`0`** | **`False`** |
| `Arm B: Unverified + (family,domain) memo` | `admitted=7/7` | **`closed=True`** | `>=3` | **`True`** |

## 3. Immutability Verification

- `make -f Makefile.all54 verify-all-54` exited `0` (`54/54` SHA-256 verified, `verify_all.py` `rc=0`, WP 7.3 replay `rc=0`, WP 8.5 receipt check passing `30/30` exit `0`).
- All `57/57` prior locked files (`54` manifest + `3` WP 9.2) matched pre == post SHA-256 byte-for-byte.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test a candidate that passes `lean` with a custom `IO.println` / `native_decide` axiom (`Lean.ofReduceBool`) to confirm the live axiom allowlist blocks kernel-bypass tactics as well.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand `proofevolve_live_corpus/` with 20+ multi-step Lean/`C′` theorems and promote the global manifest to include WP 7.4.
