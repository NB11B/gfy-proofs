# SHADOWS-SPACE-001 — Work Package 6.21 Spec: Controlled Order-5 DTBR Scaling Sweep (`N ∈ {1, 2, 3, 4, 5}`)

| order | raw_candidates | rewrites_to_minimal | compression_ratio | novel_added | cumulative_classes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `1` | `47` | `33` | `33/47` | `14` | `20` |
| `2` | `406` | `346` | `173/203` | `60` | `80` |
| `3` | `1608` | `1417` | `1417/1608` | `191` | `271` |
| `4` | `2760` | `2309` | `2309/2760` | `451` | `722` |
| `5` | `3912` | `2865` | `955/1304` | `1047` | `1769` |

- **Trend 4 → 5:** `CONTINUED_EXPANSION` (`2309/2760 ≈ 83.7%` → `955/1304 ≈ 73.2%`; **`+1,047`** novel classes → **`1,769`** cumulative).
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`2fa80ac106869d6490c0a85bfa5a603de2203e9888b16b293e9bd906d70774f2`) and candidate sequence SHA-256 (`e17b06261261f2c87c96eddc4e236cb391c2b63734c4adaba7b03f26cc888dd1`).
- **Immutability:** All `251` protected files (`248` locked + `3` WP 9.17 runners) verified unchanged.
