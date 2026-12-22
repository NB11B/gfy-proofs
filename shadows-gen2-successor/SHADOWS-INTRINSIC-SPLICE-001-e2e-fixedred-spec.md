# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.10 Spec & Results

## End-to-End Multi-Layer `SmolLM2-135M-Instruct` (`Q8_0/F32`) Fixed-Reduction Decode

- **Ticket:** `SHADOWS-INTRINSIC-SPLICE-001-WP8.10`
- **GPU:** NVIDIA GeForce RTX 5070 Laptop GPU (`sm_120`, 7767 MiB VRAM)
- **Model GGUF:** `/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf` (inspected on disk: `211` `Q8_0` tensors + `61` `F32` RMSNorm tensors; `30` layers, `D=576`, `D_FF=1536`, `H=9`, `KV_H=3`, `HEAD_DIM=64`, `V=49152`)
- **Tokenizer:** `libllama.so` (`vocab_only=true`) for identical prompt tokenization to WP 8.6–8.8
- **Read-only guarantee:** Zero modifications to any of the `91` locked files in `GLOBAL-MANIFEST-91.json` or the `3` WP 9.5 runner files.

## Architecture

A self-contained 30-layer CUDA inference engine (`dtbr_splice_e2e_fixedred.cu`) applying the WP 8.9 fixed warp-per-row `__fmaf_rn` + butterfly reduction (`16→8→4→2→1`) schedule across every batch-sensitive operator:

- `fixedred_q8_matmul_kernel`: one warp (32 threads) per output row, processing up to `TILE_B=16` tokens per `blockIdx.y` slice. Weights are loaded once per tile slice while each token's accumulator executes the exact same IEEE-754 `__fmaf_rn` loop and butterfly reduction tree as `B == 1`.
- `fixedred_q8_matvec_b1_kernel`: specialized `B == 1` path with the identical instruction stream.
- `fixedred_rmsnorm_kernel`: one warp per token, butterfly reduction invariant to `B`.
- `fixedred_rope_kernel`: adjacent-pair (`LLAMA_ROPE_TYPE_NORM`) RoPE per `(tok, head, pair)`, invariant to `B`.
- `fixedred_gqa_attn_kernel`: one warp per `(tok, head)`, exact two-pass causal softmax + V accumulation over `p in [0..base_pos+tok]`, invariant to `B`.
- `fixedred_argmax_kernel`: GPU per-row argmax with deterministic tie-breaking.
- Zero post-hoc margin fallbacks (`width1_fallbacks == 0`), zero host `K` policy, zero Reflex fallback.
- Explicit KV-cache rollback cropping (`kv_len == committed.size() - 1`) and exact `__int128` $\Omega$ conservation.

## 7-Arm ABBA Results (`max_new_tokens = 256`, `exit 0`)

| Arm | Parity | `kv_trim_ok` | `omega_ok` | Serial (t/s) | E2E Fixed-Red (t/s) | Ratio | Accepted | Rollbacks | `first_diverge_step` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `repeat_pattern` | PASS | PASS | PASS | 276.68 | 805.31 | 2.911x | 222 | 26 | -1 |
| `math_thirds` | PASS | PASS | PASS | 272.20 | 189.62 | 0.697x | 121 | 1107 | -1 |
| `code_struct` | PASS | PASS | PASS | 255.78 | 494.22 | 1.932x | 187 | 276 | -1 |
| `factual_short` | PASS | PASS | PASS | 279.73 | 388.73 | 1.390x | 181 | 473 | -1 |
| `organic_nonrepeat` | PASS | PASS | PASS | 257.21 | 158.33 | 0.616x | 25 | 1007 | -1 |
| `forced_mismatch_len1` | PASS | PASS | PASS | 272.16 | 138.96 | 0.511x | 0 | 256 | -1 |
| `forced_mismatch_len8` | PASS | PASS | PASS | 272.20 | 72.95 | 0.268x | 0 | 2020 | -1 |

## Comparison vs. WP 8.6 & WP 8.7 (`repeat_pattern`)

- **WP 8.6 (ungated `ggml-cuda`):** `2,643.50 t/s` (`3.88x` vs. `680.68 t/s` serial), `1/7` parity (`6/7` drifted).
- **WP 8.7 (post-hoc margin gate, `active_tau=17.9967`):** `194.54 t/s` (`0.285x` vs. serial), `7/7` parity (`234` width-1 fallbacks).
- **WP 8.10 (standalone fixed-reduction CUDA, `width1_fallbacks=0`):** **`805.31 t/s` (`2.911x` vs. `276.68 t/s` standalone serial, `4.14x` vs. WP 8.7)**, **`7/7` exact parity** (`first_diverge_step = -1` on all 7 arms), `0` accepted drafts on both forced-mismatch arms.

## Honest Caveats

- Because this standalone CUDA engine avoids `ggml-cuda`'s fused/tensor-core kernels to preserve strict fixed-reduction invariance without modifying `/home/nb11bdev/FemtoChat/app/llama/`, its single-token serial baseline is `~256–280 t/s` vs. `llama.cpp`'s `~680 t/s`, and high-rollback arms (`math_thirds`, `organic_nonrepeat`, `forced_mismatch_len1/len8`) execute more sequential inner-loop work per draft token (`0.268x`–`0.697x` vs. standalone serial).
- Achieving both `>2,000 t/s` peak and a `>=0.82x` worst-case floor will require integrating this fixed-reduction matmul/attention schedule directly into optimized fused `ggml-cuda` kernels (with `n_tokens == 1`-equivalent per-row reduction trees).
