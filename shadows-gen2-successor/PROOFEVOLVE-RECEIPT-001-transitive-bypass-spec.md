# PROOFEVOLVE-RECEIPT-001 — Work Package 7.6: Transitive Helper-Lemma `native_decide` Leak Test

> **Harness:** `Work/shadows-gen2-successor/proofevolve_transitive_bypass_harness.py` (SHA-256: `f803f82b5e883d42b2b7d837c7c26dedea3279aea2dd1f31d511819080ab5103`)
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_transitive_bypass_receipts.json` (SHA-256: `b442653c808fc5649c0b8f36abe2539aa867cea232c7f92601f6bcc128f0f5bb`)
> **Held-out corpus:** `Work/formal-math/proofevolve_transitive_corpus/` (`OK_transitive_decide.lean`, `BAD_transitive_native_decide.lean`, `BAD_transitive_sorry.lean`)
> **Run status:** `python3 proofevolve_transitive_bypass_harness.py` — exit code `0`

## 1. Results Table (Lean 4.37.1 Live Subprocess + `#print axioms` on Wrapper)

| Candidate | `lean_rc` | `reported_wrapper_axioms` | Arm A admitted (allowlist) | Arm B admitted (wrapper grep) |
| --- | ---: | --- | --- | --- |
| `OK_transitive_decide` | 0 | `(none)` | **`True`** | `True` |
| `BAD_transitive_native_decide` | 0 | `helper_nd._native.native_decide.ax_1_1` | **`False`** | **`True`** |
| `BAD_transitive_sorry` | 0 | `sorryAx` | **`False`** | **`True`** |

## 2. Key Finding

- Even when `private theorem helper_nd` hides `native_decide` and `wrapper_nd` contains zero banned keywords, Lean 4.37.1's `#print axioms wrapper_nd` propagates `helper_nd._native.native_decide.ax_1_1` transitively.
- **Arm A** (strict allowlist `{propext, Classical.choice, Quot.sound}` or empty set) rejects both tainted wrappers automatically, while **Arm B** (wrapper-body keyword grep) is fooled by both.

## 3. Immutability Verification

- All `63/63` prior locked files (`54` manifest + `3` WP 9.2 + `3` WP 7.4 + `3` WP 7.5) matched pre == post SHA-256 byte-for-byte.
- Disk-synced SHA-256 confirmation for WP 7.5 harness: `proofevolve_kernel_bypass_harness.py` = `ea3bf09708a428406723ba2c88e96e542efaca612e1c00e85ca8a3ac637e5c0a`.
