# SHADOWS-SPACE-001 — Phase 5 Cross-Check: `C′` Retained-Fraction Parity

> **Companion script:** `Work/shadows-gen2-successor/ext_cprime_parity_test.py`
> **Script SHA-256:** `9cd5a59cc883ba439b575b2ab1d057e7486fc891a9e89aad0a2cf1c51201bbf0`
> **Run status:** `python3 ext_cprime_parity_test.py` — exit code `0` (`8/8` checks passed)

This note records a read-only parity cross-check compiling and executing `.cprime` programs through **both** `C′` entrypoints on this machine:

1. **Frozen standalone `C′`:** `/home/nb11bdev/Work/cprime-standalone/cprime` (`cprime-language-0b2-draft-3`, `fraction_profile="retained"`).
2. **Live `C′` compiler:** `/home/nb11bdev/Work/cprime/cprime.py` (exact fractional dialect, Phase 1 → GNU C11 with `-I/home/nb11bdev/Work/cprime/src/cprime/runtime -lgmp`).

No Phase 1–4 document, index, locked vector, or prior Phase 5 artifact was modified (13/13 SHA-256 hashes matched pre == post).

## 1. Test Results

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `Standalone C': 2/6 vs 1/3 unreduced` | `num=2,den=6,val=T,rep=F,ctor=F` | `2,6,true,false,false` | PASS |
| `Standalone C': RDBDB (2/2) vs B (1/1)` | `2/2 vs 1/1,val=T,rep=F` | `2,2,1,1,true,false` | PASS |
| `Standalone C': sep_zero parity (4 exact Q)` | `4,289/324,42436/40401,1/4` | `4,289/324,42436/40401,1/4` | PASS |
| `Standalone C': series_tail parity (5 exact Q)` | `49/18,5/96,-23/480,613/12000,25/36` | `49/18,5/96,-23/480,613/12000,25/36` | PASS |
| `Standalone C': arctan_rem parity (5 exact Q)` | `505/162,35/162,-127/162,47/405,55/1944` | `505/162,35/162,-127/162,47/405,55/1944` | PASS |
| `Live C': corpus/two_sixths.cprime` | `1/3,1/3,T then spend -> 1/6,0,F` | `1/3,1/3,true,1/6,0,false` | PASS |
| `Live C': RDBDB ticks(2,1/2) vs B ticks(1,1)` | `1,1,T then spend -> 1/2,0,F` | `1,1,true,1/2,0,false` | PASS |
| `Live C': Phase 5 root parity (8 exact Q)` | `289/324,42436/40401,49/18,-23/480,613/12000,35/162,47/405,55/1944` | `289/324,42436/40401,49/18,-23/480,613/12000,35/162,47/405,55/1944` | PASS |

## 2. Read-Only SHA-256 Verification (Pre == Post)

All 13 prior locked files matched byte-for-byte:
- `SHADOWS-SPACE-001-index.md`: `657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a`
- `SHADOWS-SPACE-001-phase1-rational.md`: `5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5`
- `SHADOWS-SPACE-001-phase2-composition.md`: `8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59`
- `SHADOWS-SPACE-001-phase3-analytic.md`: `ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8`
- `SHADOWS-SPACE-001-phase4-regimes.md`: `608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d`
- `SHADOWS-SPACE-001-phase5-sep-zero.md`: `d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e`
- `ext_sep_zero_test.py`: `ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009`
- `SHADOWS-SPACE-001-phase5-composition-ext.md`: `4f25028858a4cf39888cea58f26db21276dba36c1213e253fe82d5e4d27be3e9`
- `ext_composition_test.py`: `430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e`
- `SHADOWS-SPACE-001-phase5-series-tail.md`: `c9d71ff724b9d9670b01e099853281137c7ffd4c8d11e132b0657acd9de33fbe`
- `ext_series_tail_test.py`: `5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94`
- `SHADOWS-SPACE-001-phase5-arctan-rem.md`: `6b31de2940d72528429815ff31774931df117ff72674b47bf434d0cbdab6c266`
- `ext_arctan_rem_test.py`: `960a2ecb9b841a79a3e2bce8073c5a59f0b76e67b84e9d5f0f334e4c41ee4587`

## 3. Next Steps

1. **Next Falsification Check (Depth):** Verify `--emit-rel-ir` / native `DTBR` transition calls (`D`, `T`, `B`, `R`) on `RDBDB` vs `B` in `cprime-standalone` confirm `dt_den`/`dt_weight` match retained numerator/denominator counts without normalization collapse.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open the downstream Phase 3 extensions with all three upstream roots declared as named host inputs: **branch bit** (`certify_axis_eml`, `y < 0`) and **trig certificates** (`E1`–`E4` locked 11-component residual vector, including exact `C′` parity for `667717159/1020366720`, `4061/6432`, `1303/1206`).
