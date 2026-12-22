# SHADOWS-SPACE-001 — Work Package 6.24 Spec: Deep Recursive Subtree Rewriter + Dynamic Barrier Memoization

## 1. Results (`N ∈ {1, 2, 3, 4, 5}`, `per_order_budget = 24`)

- **Total pre-pruned BEFORE evaluation:** **`1,393 / 8,733` (`≈ 16.0%`)** vs. WP 6.23 shallow top-level **`24`** (**`+1,369`**, **`58×` improvement**)
- **Final cumulative distinct classes:** **`1,888`** (vs. `1,769` unpruned — **`+119` additional classes** unlocked inside the same `per_order_budget = 24` because redundant trees no longer clog the frontier!)
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`49712e82f9d440cab9ee3580530008b3d040f0a6c4d4f55b9995db8ed6de8846`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** All `267` protected files (`264` locked + `3` WP 9.19 runners) verified unchanged.

| order | raw | pre_pruned | pre_prune_ratio | evaluated | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `22` | `22/47` | `25` | `20` |
| `2` | `406` | `199` | `199/406` | `207` | `80` |
| `3` | `1608` | `504` | `21/67` | `1104` | `305` |
| `4` | `2760` | `384` | `16/115` | `2376` | `767` |
| `5` | `3912` | `284` | `71/978` | `3628` | `1888` |
