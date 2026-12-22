# SHADOWS-SPACE-001 — Work Package 6.19 Spec: Controlled Order-4 DTBR Scaling Sweep (`N ∈ {1, 2, 3, 4}`)

## 1. Scaling Results (`per_order_budget = 24`, Exact `Fraction` Probes)

| order | raw_candidates | rewrites_to_minimal | compression_ratio | novel_added | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `33` | `33/47` | `14` | `20` |
| `2` | `406` | `346` | `173/203` | `60` | `80` |
| `3` | `1608` | `1417` | `1417/1608` | `191` | `271` |
| `4` | `2760` | `2309` | `2309/2760` | `451` | `722` |

- **Order-monotonic:** `True` (`20 < 80 < 271 < 722`)
- **Matches WP 6.18 prefix identically:** `True` (`20, 80, 271`)
- **Order-4 breaks past 271:** `True` (`+451` novel classes → `722` cumulative)
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`4c9a5d1dbeb484d45b2caaf429733d70fa18f2ff3a494d33a834e65f029a3079`) and candidate sequence SHA-256 (`b4b93eea905ae2e08b938feab7eb1a308b68a00f8f020f5da9997d150dfb8363`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** All `245` protected files (`242` locked + `3` WP 9.16 runners) verified unchanged.
