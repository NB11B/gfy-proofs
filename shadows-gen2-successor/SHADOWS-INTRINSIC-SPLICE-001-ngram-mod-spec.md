# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.5: `llama.cpp` `--spec-type ngram-mod` Raw Completion Sweep

> **Harness:** `Work/shadows-gen2-successor/intrinsic_splice_llamacpp_ngram_mod.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_llamacpp_ngram_mod_receipts.json`
> **Binary / Model:** `/home/nb11bdev/.local/bin/llama-cli` (`b10066-86a9c79f8`) | `/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf` (`Q8_0` KV)
> **Precision boundary:** `Q4_K_M / Q8_0 KV` external native reference — **NOT** an `fp32` token-ID parity comparator against PyTorch.
> **Flags:** `-st --simple-io --temp 0 --ignore-eos -n 256` with `stdin=subprocess.DEVNULL`
> - `llamacpp_serial_raw`: `--spec-type none`
> - `llamacpp_ngram_mod_raw`: `--spec-type ngram-mod --spec-ngram-mod-n-min 2 --spec-ngram-mod-n-max 8 --spec-ngram-mod-n-match 2`

## 1. Results Table (3 Alternating Runs per Prompt, Median `t/s`, Full `256` Tokens)

| Prompt | Target `n` | Serial raw tok/s (med) | `ngram-mod` raw tok/s (med) | Ratio | Prompt tok/s (ser/mod) | All exit `0` |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `repeat_pattern` | 256 | 637.40 | **`1132.70`** | **`1.78x`** | `4100.1 / 4007.5` | `PASS` |
| `math_thirds` | 256 | 636.40 | `695.90` | `1.09x` | `4352.6 / 4297.3` | `PASS` |
| `code_struct` | 256 | 636.90 | `629.60` | `0.99x` | `4563.3 / 4994.2` | `PASS` |
| `factual_short` | 256 | 638.30 | `774.50` | `1.21x` | `3801.0 / 3738.6` | `PASS` |
| `organic_nonrepeat` | 256 | 636.80 | `813.70` | `1.28x` | `5102.0 / 5108.1` | `PASS` |

- **Non-interactive exit:** **`30/30`** `llama-cli` invocations exited `0` (zero `TimeoutExpired`).
- **Comparison to WP 8.4 (`ngram-simple`):** Removing early EOS and moving to `--spec-type ngram-mod` lifts the native `llama.cpp` reference from `0.90x`–`1.04x` up to **`0.99x`–`1.78x`** (`1,132.70 t/s` on `repeat_pattern`, with `serial_raw` flat at `~637 t/s` across all 5 prompts).

## 2. Immutability Verification

- `make -f Makefile.all verify-all` exited `0` (`45/45` SHA-256 verified, `verify_manifest.py` `rc=0`, `2/2` Lean proofs exit `0`, `2/2` `PROOFEVOLVE` harnesses exit `0`, `4/4` `INTRINSIC-SPLICE` JSON receipt logs valid).
- All `51/51` prior locked files (`45` manifest + `3` WP 9.1 + `3` WP 7.3) stayed byte-for-byte unchanged pre == post.

## 3. Next Steps

1. **Next Falsification Check (Depth):** Test `ngram-mod` with matched `fp16` / `f32` GGUF if you want an exact logit/token-ID parity check against PyTorch `fp32`.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Promote the global manifest to include WP 7.3 + WP 8.5 (`57` locked files), or wire `DiamondStore` directly to live Lean 4 / `C′` subprocess checks over a held-out theorem corpus.
