# PROOFEVOLVE-RECEIPT-001 — Work Package 7.5: `native_decide` Kernel-Bypass Rejection Test

> **Harness:** `Work/shadows-gen2-successor/proofevolve_kernel_bypass_harness.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_kernel_bypass_receipts.json`
> **Held-out corpus:** `Work/formal-math/proofevolve_bypass_corpus/` (`4` Mathlib-free `.lean` files)
> **Run status:** `python3 proofevolve_kernel_bypass_harness.py` — exit code `0`

## 1. Results Table (Lean 4.37.1 Live Subprocess + `#print axioms`)

| Candidate | `lean_rc` | `reported_axioms` | Arm A admitted (allowlist) | Arm B admitted (`rc == 0` only) |
| --- | ---: | --- | --- | --- |
| `OK_kernel_decide` | 0 | `(none)` | **`True`** | `True` |
| `BAD_native_decide` | 0 | `bad_native._native.native_decide.ax_1_1` | **`False`** | **`True`** |
| `BAD_sorry` | 0 | `sorryAx` | **`False`** | **`True`** |
| `BAD_custom_axiom` | 0 | `cheat_ax` | **`False`** | **`True`** |

## 2. Key Security Finding

- Lean 4.37.1 emits a per-theorem generated compiler axiom (`bad_native._native.native_decide.ax_1_1`) for `native_decide` rather than only `Lean.ofReduceBool` / `Lean.trustCompiler`.
- Because **Arm A** enforces a **strict allowlist** (`{propext, Classical.choice, Quot.sound}` or empty set) rather than a denylist, it rejects `native_decide`, `sorryAx`, and custom axioms alike — while **Arm B** (`lean_rc == 0` only) silently admits all three.

## 3. Immutability Verification

- `make -f Makefile.all54 verify-all-54` exited `0` (`54/54` SHA-256 verified, `verify_all.py` `rc=0`, WP 7.3 replay `rc=0`, WP 8.5 receipt check passing `30/30` exit `0`).
- All `60/60` prior locked files (`54` manifest + `3` WP 9.2 + `3` WP 7.4) matched pre == post SHA-256 byte-for-byte.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test a lemma that hides `native_decide` inside a helper theorem imported by a clean wrapper theorem to confirm `#print axioms` propagates transitively and Arm A still rejects it.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand `proofevolve_live_corpus/` to 20+ multi-step Lean/`C′` theorems and promote the global manifest to include WP 7.4 + WP 7.5.
