# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.7: `ggml-cuda` Divergence Localization & Width-1 Margin Gate

> **Source:** `Work/shadows-gen2-successor/intrinsic_splice_native_margin/dtbr_splice_margin.cu` + `Makefile`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_native_margin_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU (`cc 12.0`, CUDA 13.5) | `SmolLM2-135M-Instruct-Q4_K_M.gguf`
> **Run status:** `./dtbr_splice_margin` exited **`0`** (`all_ok: true`, **`7/7` exact token-ID parity restored**)

## 1. First-Divergence Localization Table (Ungated, Identical Prompt Prefill)

Disabling `flash_attn` (`LLAMA_FLASH_ATTN_TYPE_DISABLED`) fixed **`0/7`** arms (`fa_off_fixed: false` everywhere), isolating the divergence to `ggml-cuda` quantized `Q4_K_M` batched (`n_tokens > 1`) vs. single-token (`n_tokens == 1`) matmul reduction order rather than Flash Attention.

| Arm | `first_div_step` | `ser_id` | `bat_id` | `margin_serial` | `margin_batch` | `fa_off_fixed` |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `repeat_pattern` | 36 | 347 | 198 | `7.307796` | `8.998360` | `false` |
| `math_thirds` | 57 | 3086 | 351 | `0.864914` | `1.857975` | `false` |
| `code_struct` | 3 | 788 | 1348 | `0.020714` | `0.131943` | `false` |
| `factual_short` | 65 | 3281 | 6178 | `0.001335` | `0.074781` | `false` |
| `organic_nonrepeat` | 69 | 14857 | 970 | `0.104387` | `0.063311` | `false` |
| `forced_mismatch_len1` | 7 | 1044 | 5482 | `0.023676` | `0.016541` | `false` |
| `forced_mismatch_len8` | 7 | 1044 | 5482 | `0.023676` | `0.225546` | `false` |

## 2. Gated ABBA Summary Table (`active_tau = 17.9967`, `max_new_tokens = 256`)

| Arm | Parity | KV trim | $\Omega$ ok | Native serial `t/s` | Gated `DTBR` `t/s` | Ratio | `width1_fallbacks` | `fwd_dtbr` | Accepted draft | Rollbacks |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `repeat_pattern` | **`PASS`** | `OK` | `OK` | 682.01 | `194.54` | **`0.285x`** | 234 | 490 | 232 | 27 |
| `math_thirds` | **`PASS`** | `OK` | `OK` | 680.98 | `252.40` | **`0.371x`** | 145 | 401 | 96 | 1478 |
| `code_struct` | **`PASS`** | `OK` | `OK` | 679.35 | `306.90` | **`0.452x`** | 96 | 352 | 52 | 1784 |
| `factual_short` | **`PASS`** | `OK` | `OK` | 682.41 | `200.20` | **`0.293x`** | 206 | 462 | 150 | 1002 |
| `organic_nonrepeat` | **`PASS`** | `OK` | `OK` | 679.54 | `324.35` | **`0.477x`** | 82 | 338 | 49 | 1298 |
| `forced_mismatch_len1` | **`PASS`** | `OK` | `OK` | 681.01 | `279.50` | **`0.410x`** | 255 | 511 | **`0`** | 255 |
| `forced_mismatch_len8` | **`PASS`** | `OK` | `OK` | 681.26 | `200.01` | **`0.294x`** | 255 | 511 | **`0`** | 2012 |

## 3. Honest Engineering Verdict

- **Parity restored (`7/7`, exit `0`):** Identical prompt prefill + width-1 fallback gate achieves **`7/7` exact token-ID parity**, **`7/7` `kv_trim_ok`**, **`7/7` exact `__int128` `omega_ok`**, and **`0` accepted drafts** on both `forced_mismatch_len1` and `forced_mismatch_len8`.
- **Cost of naive high-$\tau$ fallback:** Auto-escalating $\tau$ to `17.9967` falls back to `n_tokens == 1` on `82`–`255` steps per `256`-token run, collapsing throughput from WP 8.6's `2,643.50 t/s` (`3.88x`) down to **`0.285x`–`0.477x`**.
- **Design implication:** Preserving *both* native speculative throughput and `7/7` exact parity requires deterministic `n_tokens == 1`-equivalent reduction order in the batch-verify CUDA kernel (not a high-$\tau$ post-hoc fallback).

## 4. Immutability Verification

- `make -f Makefile.all66 verify-all-66` exited `0` (`66/66` SHA-256 verified, `verify_all_54.py` `rc=0`, WP 7.4/7.5/7.6 live replays all `rc=0`).
- WP 7.7 and WP 8.6 artifacts remain strictly untouched.
