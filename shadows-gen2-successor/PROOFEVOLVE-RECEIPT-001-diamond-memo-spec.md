# PROOFEVOLVE-RECEIPT-001 — Work Package 7.3: Diamond Shared-Premise Memoization & Distractor-Masking Falsification

> **Harness:** `Work/shadows-gen2-successor/proofevolve_diamond_memo_harness.py` (exact `fractions.Fraction` / stdlib only; zero floats)
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_diamond_memo_receipts.json`
> **Run status:** `python3 proofevolve_diamond_memo_harness.py` — exit code `0`

## 1. Results Table (Arm A Typed Memo vs. Arm B Naive `(family, domain)` Memo)

| Case | Arm A closed | Arm A nodes (closed/dist) | Arm A `rho` | Arm A `UNFINISHED` | Arm B closed | Arm B masked | Pass |
| --- | --- | --- | ---: | ---: | --- | --- | --- |
| `diamond_shared_closed` | `True` | `4/4` (`5` raw visits) | `1` | `0` | `True` | `False` | `PASS` |
| `diamond_shared_missing` | `False` | `1/5` | `1/5` | `1` | `False` | `False` | `PASS` |
| `diamond_branch2_distractor` | `False` | `2/5` | `2/5` | `1` | **`True`** | **`True`** | `PASS` |
| `diamond_deep_nested` | `False` | `4/9` | `4/9` | `1` | `False` | `False` | `PASS` |

## 2. Falsification Takeaways

- **Zero double-counting:** On `diamond_shared_closed`, raw DFS visits `5` edges/nodes while distinct-node accounting credits exactly `4/4` (`P` counted once).
- **Honest shared `UNFINISHED`:** On `diamond_shared_missing`, the missing shared premise appears exactly once in `UNFINISHED` (`rho = 1/5`).
- **Cross-branch distractor masking falsified:** On `diamond_branch2_distractor`, Arm A (memo keyed by exact `GoalType(family, domain, exact_q)`) catches Branch 2's near-miss `505/163` (`closed = False`, `rho = 2/5`, `1` `UNFINISHED`). Arm B (naive `(family, domain)` memo omitting `exact_q`) falsely closes the entire diamond (`closed = True`, `masked = True`).

## 3. Immutability Verification

- `make -f Makefile.all verify-all` exited `0` (`45/45` SHA-256 verified, `verify_manifest.py` `rc=0`, `2/2` Lean proofs exit `0`, `2/2` `PROOFEVOLVE` harnesses exit `0`, `4/4` `INTRINSIC-SPLICE` JSON receipt logs valid).
- All `3/3` WP 9.1 files (`GLOBAL-MANIFEST-45.json`, `verify_all.py`, `Makefile.all`) stayed byte-for-byte unchanged (`48/48` total).

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test `llama.cpp`'s `--spec-type ngram-mod` on raw non-chat completion prompts so `repeat_pattern` runs the full `256` tokens without hitting EOS early.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Wire `DiamondStore` directly to live Lean 4 / `C′` subprocess verification over a held-out theorem corpus, or promote the global manifest to include WP 7.3 (`GLOBAL-MANIFEST-51.json`).
