# PROOFEVOLVE-RECEIPT-001 — Work Package 7.2: Depth 3–5 DAGs & Adversarial `Fraction` Distractors

> **Harness:** `Work/shadows-gen2-successor/proofevolve_dag_harness.py` (exact `fractions.Fraction` / stdlib only; zero floats)
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_dag_receipts.json`
> **Run status:** `python3 proofevolve_dag_harness.py` — exit code `0`

## 1. Comparison Table (Arm A vs. Arm B)

| Arm | Exact Closed | Honest Partial (`0 < rho < 1`) | False Closures / Distractor Hits | Exact Accuracy (`Q`) |
| --- | --- | --- | --- | --- |
| `Arm A: Typed kernel DAG` | `4/4` | `4/4` | **`0`** | **`1`** (`8/8`) |
| `Arm B: (family,domain) similarity (25t)` | `40/100` | `38/100` | **`122/200 (61/100)`** | `39/100` |

## 2. Per-Task Arm A Results (Depth 3–5 Chains + Fork/Join Diamonds)

| Task | Depth | Kind | Closed | Closure `rho` | Unfinished | Distractor | Pass |
| --- | ---: | --- | --- | ---: | ---: | --- | --- |
| `dag_d3_closed_chain` | 3 | `closed` | `True` | `1` | 0 | `False` | `PASS` |
| `dag_d4_closed_chain` | 4 | `closed` | `True` | `1` | 0 | `False` | `PASS` |
| `dag_d5_closed_chain` | 5 | `closed` | `True` | `1` | 0 | `False` | `PASS` |
| `dag_d3_partial_chain` | 3 | `partial` | `False` | `1/4` | 1 | `False` | `PASS` |
| `dag_d4_partial_chain` | 4 | `partial` | `False` | `2/5` | 1 | `False` | `PASS` |
| `dag_d5_partial_chain` | 5 | `partial` | `False` | `1/2` | 1 | `False` | `PASS` |
| `dag_d4_diamond_closed` | 4 | `closed` | `True` | `1` | 0 | `False` | `PASS` |
| `dag_d5_diamond_partial` | 5 | `partial` | `False` | `5/9` | 1 | `False` | `PASS` |

Adversarial near-miss `Fraction` distractors sharing identical `(family, domain)` metadata:
- `thirds/exact_T`: `1/3` vs `1/4`
- `arctan_rem/pi_2t_lo`: `505/162` vs `505/163`
- `series_tail/e1_width_loose`: `-2/45` vs `+2/45`
- `sep_zero/e4_norm_cos`: `289/324` vs `289/325`
- `trig/e2_order`: `4061/6432` vs `4061/6433`
- `series_tail/exp1_2t`: `2/9` vs `4/9`

## 3. Immutability Verification

- `make verify` exited `0` (`26/26` SHA-256 unchanged, `9/9` Python scripts exit `0`, `2/2` Lean proofs exit `0`, `--emit-rel-ir` passed).
- All `16/16` extra locked files (`ShadowsSpace001Coupling.lean`, WP 7.1, WP 8.1, WP 8.2, WP 8.3, WP 8.4) matched pre == post SHA-256 byte-for-byte (`42/42` total).

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test diamond DAGs with shared premises across both branches to verify DAG-level memoization does not double-count `closed_nodes` or hide a distractor hit on a non-first branch.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Wire `DagSchemaStore.admit` to live Lean 4 / `C′` subprocess checks over a held-out corpus of multi-step theorems, or open the next `RESEARCH-PROGRAM.md` ticket.
