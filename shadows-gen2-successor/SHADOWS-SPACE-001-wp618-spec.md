# SHADOWS-SPACE-001 — Work Package 6.18 Spec: Parametric Order-$N$ DTBR Engine (`N ∈ {1, 2, 3}`)

## 1. Stratified Order-$N$ Ladder (`per_order_budget = 24`)

Over base catalog `{doubleMid01, swap01, swap12, swap23, tripleFace23}` and exact `Fraction` probe basis `{e0, e1, e2, e3, centroid}`:

| order | raw_candidates | rewrites_to_minimal | novel_added | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `33` | `14` | `20` |
| `2` | `406` | `346` | `60` | `80` |
| `3` | `1608` | `1417` | `191` | `271` |

- **Order-monotonicity:** `True` (`sigs(1) ⊂ sigs(2) ⊂ sigs(3)`, `20 < 80 < 271`)
- **Conjugated thirds discovery:** `Conj(swap01, tripleFace23)` discovers `(1/3, 2/3, 0, 0)` cleanly (`True`)

## 2. Live Lean 4 Verification (`order_n_discoveries.lean`)

| lean_check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBROrderNV1.conj_swap01_tripleFace23_reaches_13_23` | `0` | `True` | admitted |
| `DTBROrderNV1.order3_iter_conj_3cycle_eq_id` | `0` | `True` | admitted |
| `DTBROrderNV1.order3_4cycle_eq_id` | `0` | `True` | admitted |
| `DTBROrderNV1.doubleMid01_commutes_with_swap01_w0` | `0` | `True` | admitted |
| `bad_order3_probe_evade_eq_id` | `1` | `False` | rejected (`rc != 0`) |

## 3. Determinism & Immutability

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`b252a4d48b0c24b813765040364b733156a5822c57f1aa9f590013c2215e8514`) and candidate sequence SHA-256 (`1a56783d856ee057fd6a009e7ae2312306c3e19480c8e0b8034dc3b1bc62c457`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** All `237` protected files (`234` locked + `3` WP 9.15 runners) verified unchanged.
