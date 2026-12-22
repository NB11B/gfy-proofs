# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.3: Forced-Mismatch / Zero-Accept Slowdown Control

> **Harness:** `Work/shadows-gen2-successor/intrinsic_splice_worstcase.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_worstcase_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU | `SmolLM2-135M-Instruct` (`float32`, `transformers 5.25.0`, `torch 2.15.0+cu132`)
> **Pairing:** CUDA-synchronized **`A → B → B → A`** per `(arm, horizon)`, 1 warmup excluded from timing

## 1. Summary Table (Exact Worst-Case Floor vs. `use_cache=True` Serial)

| Arm | Horizon | Parity | Accepted draft | Rollbacks | Cropped KV | Serial tok/s (med) | DTBR tok/s (med) | Ratio | KV trim | Peak VRAM Δ (MB) |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `forced_mismatch_len1` | 64 | `PASS` | `0` | 64 | 64 | 143.97 | 118.62 | **`0.82x`** | `OK` | `+3.16` |
| `forced_mismatch_len1` | 256 | `PASS` | `0` | 256 | 256 | 143.86 | 120.01 | **`0.83x`** | `OK` | `+4.19` |
| `forced_mismatch_len8` | 64 | `PASS` | `0` | 484 | 484 | 142.56 | 116.98 | **`0.82x`** | `OK` | `+5.80` |
| `forced_mismatch_len8` | 256 | `PASS` | `0` | 2020 | 2020 | 143.46 | 118.40 | **`0.83x`** | `OK` | `+6.83` |
| `organic_nonrepeat` | 256 | `PASS` | `24 (9.4%)` | 1603 | 1603 | 143.62 | 145.77 | **`1.01x`** | `OK` | `+46.75` |

## 2. Gate Audit & Honest Overhead Bounds

- **Token-ID parity:** **`5/5` EXACT MATCH** (`704/704` positions), including under 100% forced mismatch.
- **Zero-accept verification:** **`0` accepted drafts** across all 4 forced-mismatch runs (`len1` and `len8` at horizons `64` and `256`).
- **KV-trim audit (`DynamicCache.crop`):** **`5/5` OK** — `2,020` stale KV tokens cleanly removed on `forced_mismatch_len8 @ 256`.
- **Exact `fractions.Fraction` $\Omega$ conservation:** **`5/5`** verified (`Ω_before == Ω_resolved + Ω_unfinished`, `Ω_unfinished == 0`).
- **Full performance envelope (WP 8.2 + WP 8.3 combined, vs. Python `fp32` `use_cache=True` serial):**
  - Worst-case 0% accept floor: **`0.82x`–`0.83x`** (~17–18% overhead, flat from `len1` to `len8` and `64` to `256`).
  - Organic low-repetition (`9.4%` accepted): **`1.01x`** (break-even).
  - Structured/repetitive (WP 8.2): **`1.10x`–`7.30x`**.
- **`llama.cpp` external reference probe:** `/home/nb11bdev/.local/bin/llama-cli` (`b10066-86a9c79f8`) loaded `/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf` (`Q8_0` KV) and printed `Prompt: 2666.2 t/s | Generation: 633.5 t/s` before blocking on interactive stdin (logged as `skipped: TimeoutExpired` in JSON; not an `fp32` parity comparator). This reinforces `neuralsplice-shadows-review.md` promotion rule #5: compare intrinsic `DTBR` directly inside a native C++/CUDA engine before claiming production speedup over `llama.cpp`.

## 3. Immutability Verification

- `make verify` exited `0` (`26/26` SHA-256 unchanged, `9/9` Python scripts exit `0`, `2/2` Lean proofs exit `0`, `--emit-rel-ir` passed).
- `ShadowsSpace001Coupling.lean`, all 3 WP 7.1 files, all 3 WP 8.1 files, and all 3 WP 8.2 files matched pre == post SHA-256 byte-for-byte.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Re-run the `llama-cli` probe with non-interactive `-no-cnv` / `--single-turn` and compare against `llama.cpp`'s native n-gram speculation (`--lookup` / `--draft`) as a true apples-to-apples external baseline.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Port the intrinsic `DTBR` suffix-draft + `DynamicCache.crop` rollback loop into `C′`/CUDA (or C++ `llama.cpp` front-end) and measure ABBA speedup against `633.5 t/s` native generation, **or** expand `PROOFEVOLVE-RECEIPT-001` to depth 3–5 DAGs with adversarial `Fraction` distractors.
