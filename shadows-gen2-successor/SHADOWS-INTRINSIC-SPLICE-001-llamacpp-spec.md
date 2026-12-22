# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.4: Non-Interactive `llama.cpp` Native Reference

> **Harness:** `Work/shadows-gen2-successor/intrinsic_splice_llamacpp_ref.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_llamacpp_receipts.json`
> **Binary / Model:** `/home/nb11bdev/.local/bin/llama-cli` (`b10066-86a9c79f8`) | `/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf` (`Q8_0` KV)
> **Precision boundary:** `Q4_K_M / Q8_0 KV` external native throughput reference — **NOT** an `fp32` token-ID parity comparator against PyTorch.
> **Flags:** `-st --simple-io --temp 0 -n 256` with `stdin=subprocess.DEVNULL`
> - `llamacpp_serial`: `--spec-type none`
> - `llamacpp_lookup`: `--spec-type ngram-simple --spec-ngram-simple-size-n 2 --spec-ngram-simple-size-m 8`
> **Optional `SmolLM2-1.7B-Instruct` (`bfloat16`):** `skipped: not_cached`

## 1. Results Table (3 Alternating Runs per Prompt, Median `t/s`)

| Prompt | Serial gen tok/s (med) | Lookup gen tok/s (med) | Ratio | Prompt tok/s (ser/lkp) | All exit 0 |
| --- | ---: | ---: | ---: | --- | --- |
| `repeat_pattern` | 554.20 | 563.40 | `1.02x` | `4038.5 / 4150.5` | `PASS` |
| `math_thirds` | 638.70 | 665.20 | `1.04x` | `4267.4 / 4266.4` | `PASS` |
| `code_struct` | 636.50 | 607.50 | `0.95x` | `4908.3 / 4232.3` | `PASS` |
| `factual_short` | 660.10 | 595.30 | `0.90x` | `3763.3 / 3765.5` | `PASS` |
| `organic_nonrepeat` | 633.50 | 647.00 | `1.02x` | `4975.1 / 4812.3` | `PASS` |

- **Non-interactive exit:** **`30/30`** `llama-cli` invocations exited `0` (zero `TimeoutExpired`).
- **Key observation:** Even in native C++/CUDA `llama.cpp`, 2-token `ngram-simple` speculation sits in a narrow **`0.90x`–`1.04x`** band at `135M` scale, reinforcing why a native engine comparison is essential before promoting any speculative speedup claim.

## 2. Immutability Verification

- `make verify` exited `0` (`26/26` SHA-256 unchanged, `9/9` Python scripts exit `0`, `2/2` Lean proofs exit `0`, `--emit-rel-ir` passed).
- `ShadowsSpace001Coupling.lean`, WP 7.1, WP 8.1, WP 8.2, and WP 8.3 all matched pre == post SHA-256 byte-for-byte.

## 3. Next Steps

1. **Next Falsification Check (Depth):** Test `llama.cpp`'s larger-match speculator (`--spec-type ngram-mod` / `--spec-type ngram-map-k`) on raw non-chat completion prompts so `repeat_pattern` fills the full `256` tokens without hitting EOS early.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Move back to **native `C′`/CUDA** or expand **`PROOFEVOLVE-RECEIPT-001`** to depth 3–5 DAGs with adversarial `Fraction` distractors sharing `(family, domain)`.
