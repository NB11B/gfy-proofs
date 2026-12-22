#!/usr/bin/env python3
"""SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.2):
ABBA-paired falsification of intrinsic DTBR drafting vs. use_cache=True serial
SmolLM2-135M-Instruct on the RTX 5070 across horizons {64, 128, 256}, with
exact token-ID parity, exact Fraction Omega conservation, and DynamicCache.crop
KV-trim audit on every rollback.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import statistics
import time
from fractions import Fraction as Q
from typing import Any

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "SHADOWS-SPACE-001-manifest.json"
RECEIPTS_OUT = HERE / "intrinsic_splice_abba_receipts.json"
MODEL_PATH = pathlib.Path(
    "/home/nb11bdev/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-135M-Instruct/snapshots/12fd25f77366fa6b3b4b768ec3050bf629380bac"
)

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    pathlib.Path("/home/nb11bdev/Work/formal-math/ShadowsSpace001Coupling.lean"): "a7228cb4ff2badd039e8e3d5254ecc5c0a7d4c42b6f238ba48a90f913f9913e6",
    HERE / "proofevolve_receipt_harness.py": "15438a2f1e24f1d613efebda340c18afa94b9d709cc9b7c6bcb33e05cf1cfeab",
    pathlib.Path("/home/nb11bdev/Work/formal-math/ProofEvolveReceipt.lean"): "98b297f5e32caa3663d76506fc75005e13eb3f38ec8abf3b207af9949df133da",
    HERE / "PROOFEVOLVE-RECEIPT-001-spec.md": "cee3dcf0a1edb568db86b14c8d31b831bc3ad486c99aaead907a7785c922817a",
    HERE / "intrinsic_splice_harness.py": "bac4955dba1cb82f20562869d68314d6fa8746a273caf04b035a1c19f9893ba0",
    HERE / "intrinsic_splice_receipts.json": "dda4fb018ca9e2b2065ecce3797a05ba62b947736d0f4dfd3a9beecf18621e2d",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-spec.md": "3e211102a6f2dc9db221fe9e3ef170380f0637ccc12c417f0fd83c605d4148cc",
}

PROMPTS: tuple[tuple[str, str], ...] = (
    ("repeat_pattern", "Repeat the exact phrase: alpha beta gamma delta. alpha beta gamma delta. alpha beta"),
    ("math_thirds", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n."),
    ("code_struct", "def add(a, b):\n    return a + b\n\ndef sub(a, b):\n    return a - b\n\ndef mul(a, b):\n"),
    ("factual_short", "State the three primary additive colors of light and stop after one sentence."),
    ("adversarial_nonrepeat", "Invent seven unrelated quirky words describing unusual clouds, bronze gears, quiet orchards, amber lanterns, tidal flutes, copper sparrows, and velvet glaciers."),
)
HORIZONS: tuple[int, ...] = (64, 128, 256)


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "26/26 manifest + Coupling + 3 WP 7.1 + 3 WP 8.1 files unchanged")


def intrinsic_dtbr_draft(committed: list[int], remaining: int) -> list[int]:
    """Intrinsic context-owned draft proposal (NO host K policy, NO Reflex)."""
    n = len(committed)
    if n < 3 or remaining <= 0:
        return []
    a, b = committed[-2], committed[-1]
    match_pos = -1
    for i in range(n - 3, -1, -1):
        if committed[i] == a and committed[i + 1] == b:
            match_pos = i + 2
            break
    if match_pos < 0 or match_pos >= n:
        return []
    draft: list[int] = []
    pos = match_pos
    while pos < n and len(draft) < remaining:
        draft.append(committed[pos])
        pos += 1
    return draft


@torch.inference_mode()
def run_serial_cached(model: Any, input_ids: list[int], max_new: int, device: str) -> dict[str, Any]:
    kv = DynamicCache()
    out_ids: list[int] = []
    torch.cuda.reset_peak_memory_stats(device)
    torch.cuda.synchronize(device)
    t0 = time.perf_counter()

    # Prefill prompt
    inp = torch.tensor([input_ids], dtype=torch.long, device=device)
    out = model(input_ids=inp, past_key_values=kv, use_cache=True)
    nxt = int(torch.argmax(out.logits[0, -1]).item())
    out_ids.append(nxt)
    forward_calls = 1

    for _ in range(max_new - 1):
        step_inp = torch.tensor([[nxt]], dtype=torch.long, device=device)
        out = model(input_ids=step_inp, past_key_values=kv, use_cache=True)
        forward_calls += 1
        nxt = int(torch.argmax(out.logits[0, -1]).item())
        out_ids.append(nxt)

    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_bytes = int(torch.cuda.max_memory_allocated(device))
    return {
        "token_ids": out_ids,
        "forward_calls": forward_calls,
        "wall_s": wall,
        "tok_per_s": max_new / max(wall, 1e-9),
        "peak_cuda_mem_bytes": peak_bytes,
    }


@torch.inference_mode()
def run_dtbr_cached(model: Any, input_ids: list[int], max_new: int, device: str) -> dict[str, Any]:
    """Intrinsic DTBR draft/verify loop with DynamicCache.crop rollback trim.

    Invariant before every loop iteration:
      kv.get_seq_length() == len(committed) - 1
    so feeding [committed[-1]] + proposal verifies every position against exact
    target greedy logits without recomputing committed prefix KV.
    """
    committed = list(input_ids)
    kv = DynamicCache()
    forward_calls = 0
    rollbacks = 0
    draft_lengths: list[int] = []
    kv_trim_ok = True
    kv_trim_events = 0

    omega_before = Q(max_new, 1)
    omega_resolved = Q(0, 1)

    torch.cuda.reset_peak_memory_stats(device)
    torch.cuda.synchronize(device)
    t0 = time.perf_counter()

    # Prefill prompt[:-1] so kv invariant holds: kv_len == len(committed) - 1
    if len(committed) > 1:
        pre = torch.tensor([committed[:-1]], dtype=torch.long, device=device)
        _ = model(input_ids=pre, past_key_values=kv, use_cache=True)
        forward_calls += 1

    while len(committed) - len(input_ids) < max_new:
        remaining = max_new - (len(committed) - len(input_ids))
        proposal = intrinsic_dtbr_draft(committed, remaining)

        if not proposal:
            step_inp = torch.tensor([[committed[-1]]], dtype=torch.long, device=device)
            out = model(input_ids=step_inp, past_key_values=kv, use_cache=True)
            forward_calls += 1
            nxt = int(torch.argmax(out.logits[0, -1]).item())
            committed.append(nxt)
            omega_resolved += Q(1, 1)
            continue

        draft_lengths.append(len(proposal))
        verify_tokens = [committed[-1]] + proposal
        inp = torch.tensor([verify_tokens], dtype=torch.long, device=device)
        out = model(input_ids=inp, past_key_values=kv, use_cache=True)
        forward_calls += 1
        logits = out.logits[0]
        kv_before = kv.get_seq_length()

        mismatched = False
        for i, drafted_tok in enumerate(proposal):
            target_tok = int(torch.argmax(logits[i]).item())
            if target_tok == drafted_tok:
                committed.append(drafted_tok)
                omega_resolved += Q(1, 1)
            else:
                committed.append(target_tok)
                omega_resolved += Q(1, 1)
                rollbacks += (len(proposal) - i)
                mismatched = True
                break

        if (not mismatched) and (len(committed) - len(input_ids) < max_new):
            bonus = int(torch.argmax(logits[len(proposal)]).item())
            committed.append(bonus)
            omega_resolved += Q(1, 1)

        # Trim KV cleanly back to exact committed prefix minus last committed token
        target_kv_len = len(committed) - 1
        cur_kv_len = kv.get_seq_length()
        if cur_kv_len > target_kv_len:
            kv.crop(-(cur_kv_len - target_kv_len))
            kv_after = kv.get_seq_length()
            if mismatched:
                kv_trim_events += 1
                if kv_after != target_kv_len or kv_after > kv_before:
                    kv_trim_ok = False
        elif cur_kv_len != target_kv_len:
            kv_trim_ok = False

    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_bytes = int(torch.cuda.max_memory_allocated(device))
    omega_unfinished = omega_before - omega_resolved
    assert omega_before == omega_resolved + omega_unfinished
    assert omega_unfinished == Q(0, 1)

    out_ids = committed[len(input_ids):]
    mean_draft = (sum(draft_lengths) / len(draft_lengths)) if draft_lengths else 0.0
    return {
        "token_ids": out_ids,
        "forward_calls": forward_calls,
        "wall_s": wall,
        "tok_per_s": max_new / max(wall, 1e-9),
        "peak_cuda_mem_bytes": peak_bytes,
        "rollbacks": rollbacks,
        "draft_proposals": len(draft_lengths),
        "mean_draft_len": round(mean_draft, 2),
        "kv_trim_ok": kv_trim_ok,
        "kv_trim_events": kv_trim_events,
        "omega_before": str(omega_before),
        "omega_resolved": str(omega_resolved),
        "omega_unfinished": str(omega_unfinished),
    }


def main() -> int:
    imm_ok, imm_msg = verify_prior_immutability()
    assert imm_ok, imm_msg
    assert torch.cuda.is_available(), "CUDA GPU required"
    device = "cuda"
    gpu_name = torch.cuda.get_device_name(0)

    torch.manual_seed(0)
    torch.cuda.manual_seed_all(0)

    tokenizer = AutoTokenizer.from_pretrained(str(MODEL_PATH), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        str(MODEL_PATH),
        local_files_only=True,
        dtype=torch.float32,
    ).to(device)
    model.eval()

    print(f"SHADOWS-INTRINSIC-SPLICE-001 (WP 8.2 ABBA use_cache=True) | GPU: {gpu_name}")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Prompt | Horizon | Parity | Serial tok/s (med) | DTBR tok/s (med) | Speedup | Fwd (DTBR/Ser) | Rollbacks | KV trim | Peak VRAM Δ (MB) |")
    print("|---|---|---|---|---|---|---|---|---|---|")

    all_parity = True
    all_kv_ok = True
    cells: list[dict[str, Any]] = []
    wins = 0
    losses = 0

    for horizon in HORIZONS:
        # Warmup once per horizon (excluded from timing)
        w_ids = tokenizer("Warmup prompt.", add_special_tokens=True).input_ids
        _ = run_serial_cached(model, w_ids, min(horizon, 16), device)
        _ = run_dtbr_cached(model, w_ids, min(horizon, 16), device)

        for pid, text in PROMPTS:
            inp_ids = tokenizer(text, add_special_tokens=True).input_ids
            # ABBA pairing: A (serial) -> B (dtbr) -> B (dtbr) -> A (serial)
            a1 = run_serial_cached(model, inp_ids, horizon, device)
            b1 = run_dtbr_cached(model, inp_ids, horizon, device)
            b2 = run_dtbr_cached(model, inp_ids, horizon, device)
            a2 = run_serial_cached(model, inp_ids, horizon, device)

            parity = (
                a1["token_ids"] == a2["token_ids"]
                and b1["token_ids"] == a1["token_ids"]
                and b2["token_ids"] == a1["token_ids"]
            )
            kv_ok = bool(b1["kv_trim_ok"] and b2["kv_trim_ok"])
            if not parity:
                all_parity = False
            if not kv_ok:
                all_kv_ok = False

            ser_tps_med = statistics.median([a1["tok_per_s"], a2["tok_per_s"]])
            dtbr_tps_med = statistics.median([b1["tok_per_s"], b2["tok_per_s"]])
            speedup = dtbr_tps_med / max(ser_tps_med, 1e-9)
            if speedup >= 1.0:
                wins += 1
            else:
                losses += 1
            vram_delta_mb = (max(b1["peak_cuda_mem_bytes"], b2["peak_cuda_mem_bytes"]) - max(a1["peak_cuda_mem_bytes"], a2["peak_cuda_mem_bytes"])) / (1024 * 1024)

            cells.append({
                "prompt_id": pid,
                "horizon": horizon,
                "parity": parity,
                "kv_trim_ok": kv_ok,
                "serial_tok_per_s_med": round(ser_tps_med, 2),
                "serial_tok_per_s_runs": [round(a1["tok_per_s"], 2), round(a2["tok_per_s"], 2)],
                "dtbr_tok_per_s_med": round(dtbr_tps_med, 2),
                "dtbr_tok_per_s_runs": [round(b1["tok_per_s"], 2), round(b2["tok_per_s"], 2)],
                "speedup_ratio": round(speedup, 3),
                "serial_forward_calls": a1["forward_calls"],
                "dtbr_forward_calls": b1["forward_calls"],
                "draft_proposals": b1["draft_proposals"],
                "mean_draft_len": b1["mean_draft_len"],
                "rollbacks": b1["rollbacks"],
                "kv_trim_events": b1["kv_trim_events"],
                "peak_cuda_mem_bytes_serial": max(a1["peak_cuda_mem_bytes"], a2["peak_cuda_mem_bytes"]),
                "peak_cuda_mem_bytes_dtbr": max(b1["peak_cuda_mem_bytes"], b2["peak_cuda_mem_bytes"]),
                "vram_delta_mb": round(vram_delta_mb, 2),
                "omega_conserved": f"{b1['omega_resolved']}/{b1['omega_before']}",
            })

            print(
                f"| {pid} | {horizon} | {'PASS' if parity else 'FAIL'} "
                f"| {ser_tps_med:.2f} | {dtbr_tps_med:.2f} | {speedup:.2f}x "
                f"| {b1['forward_calls']}/{a1['forward_calls']} | {b1['rollbacks']} "
                f"| {'OK' if kv_ok else 'FAIL'} | {vram_delta_mb:+.2f} |"
            )

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "SHADOWS-INTRINSIC-SPLICE-001-WP8.2",
                "gpu": gpu_name,
                "model": str(MODEL_PATH),
                "dtype": "float32",
                "pairing": "ABBA",
                "use_cache": True,
                "host_k_policy": None,
                "reflex_policy": None,
                "all_parity": all_parity,
                "all_kv_trim_ok": all_kv_ok,
                "wins_vs_serial": wins,
                "losses_vs_serial": losses,
                "cells": cells,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    imm_post_ok, imm_post_msg = verify_prior_immutability()
    assert imm_post_ok, imm_post_msg
    ok = all_parity and all_kv_ok and imm_post_ok
    print()
    print(f"Parity: {sum(1 for c in cells if c['parity'])}/{len(cells)} | KV trim: {sum(1 for c in cells if c['kv_trim_ok'])}/{len(cells)} | Wins/Losses vs cached serial: {wins}/{losses}")
    print(f"Overall exit code: {0 if ok else 1}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
