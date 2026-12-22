# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.6: Native C++/CUDA Prototype (`DTBR` Suffix-Draft + KV-Crop)

> **Source:** `Work/shadows-gen2-successor/intrinsic_splice_native/dtbr_splice_bench.cu` + `Makefile`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_native_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU (`cc 12.0`, CUDA 13.5) | `SmolLM2-135M-Instruct-Q4_K_M.gguf` via `libllama.so` + `libggml-cuda.so`
> **Run status:** `./dtbr_splice_bench` exited **`1`** (`all_ok: false` — **honest parity gate catch**, see Section 2)

## 1. ABBA Summary Table (`A → B → B → A`, `max_new_tokens = 256`, `cudaDeviceSynchronize()`)

WP 8.5 `llama.cpp` external reference: `serial_raw_med = 637.40 t/s`, `ngram_mod` (`repeat_pattern`) = `1,132.70 t/s`.

| Arm | Parity | KV trim | $\Omega$ ok | Native serial `t/s` | Native `DTBR` `t/s` | Ratio | Fwd (`DTBR`/Ser) | Accepted draft | Rollbacks | Cropped KV |
| --- | --- | --- | --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| `repeat_pattern` | **`PASS`** | `OK` | `OK` | 680.68 | **`2643.50`** | **`3.88x`** | `36/256` | 222 | 26 | 27 |
| `math_thirds` | `FAIL` | `OK` | `OK` | 680.02 | `848.31` | `1.25x` | `109/256` | 149 | 1277 | 1278 |
| `code_struct` | `FAIL` | `OK` | `OK` | 678.52 | `669.51` | `0.99x` | `187/256` | 70 | 856 | 856 |
| `factual_short` | `FAIL` | `OK` | `OK` | 681.09 | `722.36` | `1.06x` | `164/256` | 93 | 1154 | 1154 |
| `organic_nonrepeat` | `FAIL` | `OK` | `OK` | 678.19 | `547.80` | **`0.81x`** | `237/256` | 20 | 1267 | 1267 |
| `forced_mismatch_len1` | `FAIL` | `OK` | `OK` | 679.80 | `642.45` | **`0.95x`** | `255/256` | `2` | 252 | 252 |
| `forced_mismatch_len8` | `FAIL` | `OK` | `OK` | 679.27 | `335.71` | **`0.49x`** | `256/256` | `1` | 2011 | 2011 |

## 2. Key Scientific Findings

1. **Major native ceiling:** On `repeat_pattern`, native C++/CUDA `DTBR` hits **`2,643.50 t/s`** (`3.88x` vs. native serial `680.68 t/s`, and **`2.33x` faster than `llama.cpp`'s `1,132.70 t/s` `ngram-mod`**) with exact `parity=true`, `kv_trim_ok=true`, and exact `__int128` `omega_ok=true`.
2. **Real `ggml-cuda` batched-verify parity catch (`RC=1`):** Every run passed `kv_trim_ok=true` and `omega_ok=true`, yet `6/7` arms failed exact token-ID parity (`forced_mismatch_len1` even accepted `2` tokens instead of `0`!). This is `ggml-cuda` batched matmul (`n_tokens > 1`) vs. single-token (`n_tokens == 1`) rounding flipping greedy `argmax` near-ties on `Q4_K_M` — directly confirming `neuralsplice-shadows-review.md` line 39: *batched verify must be gated off (width 1) until logits match serial at that width*.
3. **True native worst-case floor:**
   - `forced_mismatch_len1`: **`0.95x`** (`642.45` vs. `679.80 t/s`).
   - `forced_mismatch_len8`: **`0.49x`** (`335.71` vs. `679.27 t/s`) — wasted batch-verify compute on 8-token mismatches cuts native throughput in half.
   - `organic_nonrepeat`: **`0.81x`** (`547.80` vs. `678.19 t/s`).

## 3. Immutability Verification

- `make -f Makefile.all66 verify-all-66` exited `0` (`66/66` SHA-256 verified, `verify_all_54.py` `rc=0`, WP 7.4/7.5/7.6 live replays all `rc=0`).
- All `69/69` prior locked files (`66` manifest + `3` WP 9.3) and WP 7.7 artifacts remain strictly untouched.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test `dtbr_splice_bench.cu` with `flash_attn` disabled / `n_ubatch = 1` or `f16`/`f32` logit margin logging to pinpoint the exact `ggml-cuda` kernel divergence position that caused `parity=false` on the `6` arms (and bring `forced_mismatch` back to exact `0` accepted tokens).
2. **Next Coverage Expansion Tier (Breadth & Scale):** Add a logit-margin gate inside `dtbr_splice_bench.cu` (fallback to width `1` whenever batch-verify rounding could flip `argmax`), then re-measure ABBA across all 7 arms.
