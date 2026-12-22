# PROOFEVOLVE-RECEIPT-001 — Work Package 7.1: Kernel-Checked Schema Recombination

> **Harness:** `Work/shadows-gen2-successor/proofevolve_receipt_harness.py` (SHA-256: `15438a2f1e24f1d613efebda340c18afa94b9d709cc9b7c6bcb33e05cf1cfeab`, exit code `0`)
> **Lean schema check:** `Work/formal-math/ProofEvolveReceipt.lean` (SHA-256: `98b297f5e32caa3663d76506fc75005e13eb3f38ec8abf3b207af9949df133da`, Lean 4.37.1 exit code `0`, zero `sorry`)
> **Reference (read-only):** `~/Documents/proofevolve-shadows-jepa-review.md`

## 1. Contract & Acceptance Checks

| Check | Result | Detail |
| --- | --- | --- |
| **Admission gate** | PASS | `10` admitted, `3` rejected (`S_bad_unverified`, `S_bad_sorry`, `S_bad_reduced`) |
| **Typed recombination** | PASS | Exact `GoalType(family, domain, exact_q)` equality only; name-only mismatches refused (`name_match_insufficient` proved in Lean with zero axioms) |
| **Unfinished-premise honesty** | PASS | `2/2` unprovable goals (`thirds/dyadic_2_2`, `intrinsic/splice_root`) stay explicitly `UNFINISHED` with exact `Fraction` closure `rho = 0` |
| **Negative control** | PASS | Typed kernel-checked schemas (`7/9`, `0` false closures) strictly outperform random similarity control (`73/180`, `46` / `23/90` false closures) |
| **Immutability** | PASS | `make verify` exited `0` (`26/26` SHA-256 unchanged); `ShadowsSpace001Coupling.lean` matched `a7228cb4ff2badd039e8e3d5254ecc5c0a7d4c42b6f238ba48a90f913f9913e6` |

## 2. Comparison Table (Exact `fractions.Fraction`, No Floats)

| Arm | Correct Closed | False Closures | Honest Unfinished | Accuracy (exact Q) |
| --- | --- | --- | --- | --- |
| `Typed kernel-checked schemas` | `7/9` | `0` | `2/2` | `7/9` |
| `Random similarity control (20t)` | `73/180` | `46 (23/90)` | n/a (no exact check) | `73/180` |

## 3. Lean 4 Theorems (`ProofEvolveReceipt`)

- `admitted_is_closed` — `[propext]`
- `unverified_rejected` — `[propext]`
- `sorry_rejected` — `[propext]`
- `apply_matches_goal` — `[propext]`
- `name_match_insufficient` — *(zero axioms)*
- `closed_iff_no_unfinished` — `[propext]`
- `library_monotone` — *(zero axioms)*

## 4. Next Steps

1. **Next Falsification Check (Depth):** Scale the benchmark suite to multi-step DAGs (depth 3–5 chained schemas with partial closure `0 < rho < 1`) and adversarial distractors sharing both `family` and `domain` while differing only in exact `Fraction` values.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open **`SHADOWS-INTRINSIC-SPLICE-001`** (serial SmolLM2 baseline on the 5070, then `DTBR` drafts with no host $K$ policy and token-ID parity vs. serial) or wire `ProofEvolveReceipt` directly to live Lean/`C′` subprocess checks over a held-out theorem corpus.
