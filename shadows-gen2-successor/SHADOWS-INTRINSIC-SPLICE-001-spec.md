# SHADOWS-INTRINSIC-SPLICE-001 — Work Package 8.1: Serial SmolLM2 Baseline & Intrinsic `DTBR` Draft Parity

> **Harness:** `Work/shadows-gen2-successor/intrinsic_splice_harness.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/intrinsic_splice_receipts.json`
> **Hardware / Model:** NVIDIA GeForce RTX 5070 Laptop GPU | `SmolLM2-135M-Instruct` (`float32`, local offline snapshot `12fd25f77366fa6b3b4b768ec3050bf629380bac`)
> **Python runtime:** `/home/nb11bdev/Work/uow-geo-imprint-001/.venv/bin/python` (`torch 2.15.0+cu132`, `cuda=True`)
> **Reference (read-only):** `~/Documents/neuralsplice-shadows-review.md`

## 1. Execution Protocol & Gate Compliance

- **No host $K$ policy / no Reflex:** `intrinsic_dtbr_draft` proposes the contiguous continuation following the rightmost prior occurrence of the last 2 committed tokens (bounded strictly by the committed run length and remaining tokens). Zero hardcoded $K$, zero bandit, zero Reflex table.
- **Exact token-ID parity gate:** Compares raw `token_ids` (never UTF-8) against deterministic greedy serial decoding (`argmax`, fixed seed `0`).
- **Exact `fractions.Fraction` ownership accounting:** `omega_before == omega_resolved + omega_unfinished` verified as exact `Fraction` with `omega_unfinished == 0` at completion.
- **Timing note:** Single-run observations are recorded below; ABBA-paired timing is flagged as the next falsification step before making any promoted speedup claim (per `neuralsplice-shadows-review.md`).

## 2. RTX 5070 Results (`max_new_tokens = 32`)

| Prompt | Parity | Serial tok/s | DTBR tok/s | Forward calls (DTBR/Serial) | Draft proposals | Mean draft len | Rollbacks | Omega conserved |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `repeat_pattern` | `PASS (32/32)` | `99.62` | `177.32` | `21/32` | `6` | `9.0` | `42` | `32/32` |
| `math_thirds` | `PASS (32/32)` | `119.9` | `136.84` | `28/32` | `3` | `7.0` | `16` | `32/32` |
| `code_struct` | `PASS (32/32)` | `114.82` | `120.18` | `31/32` | `2` | `6.5` | `11` | `32/32` |
| `factual_short` | `PASS (32/32)` | `115.91` | `142.66` | `27/32` | `2` | `11.5` | `18` | `32/32` |

- **Token-ID parity:** **`4/4` EXACT MATCH (`128/128` positions)**.
- **Exit code:** `0`.

## 3. Immutability Verification

- `make verify` in `Work/shadows-gen2-successor/` exited `0` (`26/26` manifest SHA-256 unchanged, `9/9` Python scripts exit `0`, `2/2` Lean proofs exit `0`, `--emit-rel-ir` passed).
- `ShadowsSpace001Coupling.lean` (`a7228cb4…`) and all three WP 7.1 `PROOFEVOLVE-RECEIPT-001` files matched byte-for-byte pre == post.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Re-run with **ABBA-paired timing** and KV-cached serial decoding (comparing against `use_cache=True` serial baseline + llama.cpp native speculation) and test longer horizons (`max_new_tokens ∈ {64, 128, 256}`).
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand the prompt suite to 20+ held-out prompts (including adversarial non-repetitive text where forced speculation slows down) and record rollback/reclaim behavior when an external KV cache is trimmed to the exact committed prefix length.
