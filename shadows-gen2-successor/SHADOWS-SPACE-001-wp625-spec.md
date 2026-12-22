# SHADOWS-SPACE-001 — Work Package 6.25 Spec: Promoted Braid & Ternary Absorption Laws (`dtbr_order_n_v3`)

## 1. Promoted Lean 4 Laws (`order5_rewrite_laws.lean`)

All `4/4` theorems passed live Lean 4.37.1 (`rc = 0`, clean `#print axioms`, zero `sorry`, zero `native_decide`, zero Mathlib):
- `DTBROrderNV3.braid_01_12` (`swap12 · swap01 · swap12 = swap01 · swap12 · swap01`)
- `DTBROrderNV3.braid_12_23` (`swap23 · swap12 · swap23 = swap12 · swap23 · swap12`)
- `DTBROrderNV3.tripleFace23_absorbs_swap01_w0` (`tripleFace23 (swap01 s) ≈ tripleFace23 s` on `w0`)
- `DTBROrderNV3.swap01_swap12_swap23_order4` (`(swap01 · swap12 · swap23)^4 = id`)

## 2. Feedback Impact on Order-5 Sweep (`N ∈ {1..5}`, `per_order_budget = 24`)

- **Pre-pruned BEFORE evaluation:** **`2,115 / 8,733` (`705/2911 ≈ 24.2%`)** — up **`+722`** over WP 6.24 (`1,393`) and **`88×`** over WP 6.23 (`24`)!
- **Cumulative classes discovered:** **`1,904`** (`+16` over WP 6.24's `1,888`, **`+135`** over unpruned `1,769`) inside the exact same `per_order_budget = 24`.

| order | raw | pre_pruned | pre_prune_ratio | evaluated | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `29` | `29/47` | `18` | `20` |
| `2` | `406` | `290` | `5/7` | `116` | `80` |
| `3` | `1608` | `792` | `33/67` | `816` | `302` |
| `4` | `2760` | `568` | `71/345` | `2192` | `784` |
| `5` | `3912` | `436` | `109/978` | `3476` | `1904` |

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`84144f0ecda6cb1a0c183a80759db368837b292ec9e107aa7e3b7ce481a0a00c`).
- **Immutability:** All `273` protected files (`270` locked + `3` WP 9.20 runners) verified unchanged.
