# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.2: `use_cache=True` ABBA Falsification & KV-Trim Audit

> **Harness:** `Work/shadows-gen2-successor/intrinsic_splice_abba.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_abba_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU | `SmolLM2-135M-Instruct` (`float32`, `transformers 5.25.0`, `torch 2.15.0+cu132`)
> **Pairing:** CUDA-synchronized **`A → B → B → A`** per `(prompt, horizon)`, 1 warmup per horizon excluded from timing

## 1. Summary Table (`use_cache=True` Serial vs. Intrinsic `DTBR` + `DynamicCache.crop`)

| Prompt | Horizon | Parity | Serial tok/s (med) | DTBR tok/s (med) | Speedup | Fwd (DTBR/Ser) | Rollbacks | KV trim | Peak VRAM Δ (MB) |
| --- | ---: | --- | ---: | ---: | ---: | --- | ---: | --- | ---: |
| `repeat_pattern` | 64 | `PASS` | 139.49 | 347.91 | `2.49x` | `23/64` | 43 | `OK` | `+9.30` |
| `math_thirds` | 64 | `PASS` | 144.41 | 180.68 | `1.25x` | `49/64` | 138 | `OK` | `+15.79` |
| `code_struct` | 64 | `PASS` | 144.33 | 167.66 | `1.16x` | `53/64` | 65 | `OK` | `+9.10` |
| `factual_short` | 64 | `PASS` | 143.97 | 157.85 | `1.10x` | `56/64` | 96 | `OK` | `+9.71` |
| `adversarial_nonrepeat` | 64 | `PASS` | 144.43 | 368.85 | `2.55x` | `23/64` | 6 | `OK` | `+5.07` |
| `repeat_pattern` | 128 | `PASS` | 143.94 | 659.59 | `4.58x` | `25/128` | 43 | `OK` | `+12.08` |
| `math_thirds` | 128 | `PASS` | 146.83 | 240.15 | `1.64x` | `73/128` | 373 | `OK` | `+18.99` |
| `code_struct` | 128 | `PASS` | 147.03 | 262.84 | `1.79x` | `68/128` | 196 | `OK` | `+24.63` |
| `factual_short` | 128 | `PASS` | 147.23 | 182.49 | `1.24x` | `98/128` | 324 | `OK` | `+19.47` |
| `adversarial_nonrepeat` | 128 | `PASS` | 146.38 | 498.71 | `3.41x` | `33/128` | 6 | `OK` | `+7.85` |
| `repeat_pattern` | 256 | `PASS` | 145.68 | 1062.91 | `7.30x` | `30/256` | 43 | `OK` | `+12.37` |
| `math_thirds` | 256 | `PASS` | 145.41 | 245.56 | `1.69x` | `137/256` | 1134 | `OK` | `+26.63` |
| `code_struct` | 256 | `PASS` | 145.45 | 249.69 | `1.72x` | `141/256` | 578 | `OK` | `+37.02` |
| `factual_short` | 256 | `PASS` | 145.30 | 165.25 | `1.14x` | `211/256` | 1049 | `OK` | `+24.71` |
| `adversarial_nonrepeat` | 256 | `PASS` | 145.26 | 627.50 | `4.32x` | `51/256` | 6 | `OK` | `+7.85` |

## 2. Gate Audit & Honest Verdict

- **Token-ID parity:** **`15/15` EXACT MATCH** across all `(prompt, horizon)` cells (`dtbr == serial_use_cache`).
- **KV-trim audit (`DynamicCache.crop` negative delta):** **`15/15` OK** — zero stale KV tokens after rollback.
- **Exact `fractions.Fraction` ownership conservation:** **`15/15`** verified (`Ω_before == Ω_resolved + Ω_unfinished`, `Ω_unfinished == 0`).
- **Wins / Losses vs. `use_cache=True` serial:** **`15/0`** (`1.10x` to **`7.30x`**), with peak CUDA memory delta `+5.07 MB` to `+37.02 MB`.
- **Honest caveat on `adversarial_nonrepeat`:** Under greedy `SmolLM2-135M-Instruct` decoding, the model self-repeated the prompt's phrase list (only `6` rollbacks across all 3 horizons!), yielding `2.55x`–`4.32x` instead of a true high-entropy slowdown regime. A genuinely non-repetitive prompt/temperature or synthetic random-token-draft mismatch control is still needed to measure the worst-case overhead floor.

## 3. Immutability Verification

- `make verify` exited `0` (`26/26` SHA-256 unchanged, `9/9` Python scripts exit `0`, `2/2` Lean proofs exit `0`, `--emit-rel-ir` passed).
- `ShadowsSpace001Coupling.lean`, all 3 WP 7.1 `PROOFEVOLVE-RECEIPT-001` files, and all 3 WP 8.1 files matched pre == post SHA-256 byte-for-byte.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Add a true worst-case slowdown control (forced mismatch / zero-accept drafts at `max_new_tokens=256`) and compare against `llama.cpp` native speculation on the same prompt set (per `neuralsplice-shadows-review.md` promotion rule #5).
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand to a 20+ prompt held-out suite and test `bfloat16` + larger checkpoint (`SmolLM2-1.7B-Instruct` if cached locally).
