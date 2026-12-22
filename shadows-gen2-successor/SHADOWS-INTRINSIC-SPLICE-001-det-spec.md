# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.8: Deterministic Batch-Verify Path Check

> **Source:** `Work/shadows-gen2-successor/intrinsic_splice_native_det/dtbr_splice_det.cu` + `Makefile`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_native_det_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU (`cc 12.0`, CUDA 13.5) | `SmolLM2-135M-Instruct-Q4_K_M.gguf`
> **Zero post-hoc margin fallback:** `width1_fallbacks == 0` across all 4 modes

## 1. Per-Mode Parity & Throughput Table

| Mode | `max_new` | `parity_pass_count` | `repeat_pattern t/s` | `ratio_vs_serial` | `len1` ratio | `len8` ratio | `kv_trim_ok` | `omega_ok` |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- | --- |
| `cuda_default` | 256 | **`0/7`** | `658.4` | `1.10x` | `0.94x` | `0.49x` | `True` | `True` |
| `force_mmq` (`GGML_CUDA_FORCE_MMQ=1`) | 256 | **`0/7`** | `620.2` | `1.01x` | `0.94x` | `0.49x` | `True` | `True` |
| `force_cublas` (`GGML_CUDA_FORCE_CUBLAS=1`) | 256 | **`0/7`** | `637.3` | `1.07x` | `0.94x` | `0.49x` | `True` | `True` |
| `cpu_ref_64` (`n_gpu_layers=0`) | 64 | **`5/7`** | `226.6` | `1.23x` | `0.96x` | `0.49x` | `True` | `True` |

All three CUDA modes (`cuda_default`, `force_mmq`, `force_cublas`) produced the **exact same `first_div_step`** on every arm (`repeat_pattern=36`, `math_thirds=57`, `code_struct=3`, `factual_short=65`, `organic_nonrepeat=69`, `forced_mismatch_len1=7`, `forced_mismatch_len8=7`). On CPU (`cpu_ref_64`), 5 of 7 arms passed (`repeat_pattern`, `code_struct`, `factual_short`, `forced_mismatch_len1`, `forced_mismatch_len8`), with only `math_thirds` (`step=61`) and `organic_nonrepeat` (`step=47`) diverging.

## 2. Handoff Conclusion

Stock `ggml-cuda` flags (`LLAMA_FLASH_ATTN_TYPE_DISABLED` in WP 8.7; `GGML_CUDA_FORCE_MMQ=1` and `GGML_CUDA_FORCE_CUBLAS=1` in WP 8.8) **cannot** make `n_tokens > 1` batched `Q4_K_M` verification match `n_tokens == 1` serial argmax exactly.

**Minimal custom CUDA kernel requirement:** A fixed per-row reduction order in the batched-verify matmul (processing each row identically to `n_tokens == 1` serial reduction, avoiding cross-row/tensor-core accumulation order changes) is required to hold *both* exact `7/7` token-ID parity and WP 8.6's `2,643.50 t/s` speculative ceiling without a post-hoc margin fallback.

## 3. Immutability Verification

- `make -f Makefile.all66 verify-all-66` exited `0` (`66/66` SHA-256 verified, `verify_all_54.py` `rc=0`, WP 7.4/7.5/7.6 live replays all `rc=0`).
- WP 7.7, WP 8.6, and WP 8.7 artifacts remain strictly untouched.
