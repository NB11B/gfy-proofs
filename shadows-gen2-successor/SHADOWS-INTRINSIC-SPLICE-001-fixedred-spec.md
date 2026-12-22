# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.9: Standalone Fixed-Reduction-Order CUDA Kernel

> **Source:** `Work/shadows-gen2-successor/intrinsic_splice_native_fixedred/fixedred_matmul.cu` + `Makefile`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_native_fixedred_receipts.json`
> **Hardware:** NVIDIA GeForce RTX 5070 Laptop GPU (`sm_120`, CUDA 13.5) | shape `[M=1536, K=576]` (SmolLM2-135M MLP)
> **Run status:** `nvcc` exit `0` (zero warnings), `./fixedred_matmul` exit **`0`** (`all_ok: true`)

## 1. Bitwise Equivalence & ABBA Throughput Table (`width1_fallbacks == 0`, `omega_ok == true`)

| `B` | `fixedred max_abs_diff` | `ulp_mismatches` | `control (cuBLAS) max_abs_diff` | `control ULP` | `serial B=1` (rows/s) | `fixedred` (rows/s) | `ratio_vs_b1` | Pass |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | **`0`** | **`0`** | `7.62939453e-06` | `1,269` | `254,103.88` | `254,625.91` | `1.002x` | `PASS` |
| 2 | **`0`** | **`0`** | `7.62939453e-06` | `2,469` | `255,700.57` | `312,650.37` | **`1.223x`** | `PASS` |
| 4 | **`0`** | **`0`** | `7.62939453e-06` | `4,924` | `252,971.77` | `360,871.58` | **`1.427x`** | `PASS` |
| 8 | **`0`** | **`0`** | `7.62939453e-06` | `9,848` | `253,347.48` | `399,283.67` | **`1.576x`** | `PASS` |
| 16 | **`0`** | **`0`** | `7.62939453e-06` | `19,737` | `254,498.45` | `422,893.09` | **`1.662x`** | `PASS` |

## 2. Key Findings

- **Exact bitwise `B > 1 == B == 1`:** One warp per `(row_m, tok_t)` with fixed `k += 32` `__fmaf_rn` loop and fixed butterfly reduction tree (`16 -> 8 -> 4 -> 2 -> 1`) guarantees **`0` ULP mismatches (`max_abs_diff == 0.0`)** across every batch width `B ∈ {1, 2, 4, 8, 16}` with **zero post-hoc margin fallbacks** (`width1_fallbacks == 0`).
- **Negative control (`cublasSgemm`) drift:** On the exact same tensors, standard cuBLAS produces `max_abs_diff = 7.63e-06` and up to **`19,737` ULP mismatches** at `B = 16`, reproducing the reduction-order drift localized in WP 8.7/8.8.
- **Speedup vs. WP 8.6 & WP 8.7:** Kernel-level batched verify stays monotonically faster than `B = 1` (`1.22x` → `1.66x`) instead of collapsing to WP 8.7's `0.285x`–`0.477x` margin-fallback floor. (Full end-to-end integration into multi-layer `SmolLM2` decode to compare directly against WP 8.6's `2,643.50 t/s` ceiling is the next step.)

## 3. Immutability Verification

- `make -f Makefile.all84 verify-all-84` exited `0` (`84/84` SHA-256 verified, all 6 stages PASS).
- The `3` WP 9.4 files (`GLOBAL-MANIFEST-84.json`, `verify_all_84.py`, `Makefile.all84`) stayed byte-for-byte unchanged.
