# SHADOWS-SPACE-001 — Work Package 6.23 Spec: Closed-Loop Promote ↔ Search Driver

## 1. Results (`N ∈ {1, 2, 3, 4, 5}`, `per_order_budget = 24`)

- **Total evaluations:** `baseline = 8,733` → `closed_loop = 8,709` (`saved = 24`, ratio `8/2911`)
- **Exact class preservation:** `baseline = 1,769` | `closed_loop = 1,769` | **`exact_preserved = True`**
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`45c65178daf4ffc91af07a6293ebb34573d5ff36e2764ef47cac02142e7f85f4`).
- **Immutability:** All `260` protected files (`257` locked + `3` WP 9.18 runners) verified unchanged.

| order | raw_before_barrier | pre_pruned_by_L | evaluated | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `20` | `27` | `20` |
| `2` | `406` | `4` | `402` | `80` |
| `3` | `1608` | `0` | `1608` | `271` |
| `4` | `2760` | `0` | `2760` | `722` |
| `5` | `3912` | `0` | `3912` | `1769` |

## 2. Structural Takeaway (Paired with WP 6.22)

Top-level seed rules eliminate **`20/47` (`42.6%`)** of Order-1 work with zero lost symmetry classes, while deep Orders 3–5 show `0` top-level hits—matching WP 6.22's finding that `1,020 / 1,047` (`97.4%`) new Order-5 classes come from deep `Comp` interleavings of `doubleMid01` with swaps (`99.5%` pure dyadic `2^a`). Recursive subtree rewriting + dynamic rewrite mining at the barrier is the targeted next upgrade.
