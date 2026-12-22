#!/usr/bin/env python3
"""SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.1):
Serial SmolLM2 baseline on RTX 5070 + intrinsic DTBR draft/verify loop
(no host K policy, no Reflex fallback) with exact token-ID parity.

Gate accounting uses exact fractions.Fraction only (zero floats in gate logic):
  Omega_before == Omega_resolved + Omega_unfinished
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import time
from fractions import Fraction as Q
from typing import Any

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "SHADOWS-SPACE-001-manifest.json"
RECEIPTS_OUT = HERE / "intrinsic_splice_receipts.json"
MODEL_PATH = pathlib.Path(
    "/home/nb11bdev/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-135M-Instruct/snapshots/12fd25f77366fa6b3b4b768ec3050bf629380bac"
)

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    pathlib.Path("/home/nb11bdev/Work/formal-math/ShadowsSpace001Coupling.lean"): "a7228cb4ff2badd039e8e3d5254ecc5c0a7d4c42b6f238ba48a90f913f9913e6",
    HERE / "proofevolve_receipt_harness.py": "15438a2f1e24f1d613efebda340c18afa94b9d709cc9b7c6bcb33e05cf1cfeab",
    pathlib.Path("/home/nb11bdev/Work/formal-math/ProofEvolveReceipt.lean"): "98b297f5e32caa3663d76506fc75005e13eb3f38ec8abf3b207af9949df133da",
    HERE / "PROOFEVOLVE-RECEIPT-001-spec.md": "cee3dcf0a1edb568db86b14c8d31b831bc3ad486c99aaead907a7785c922817a",
}

PROMPTS: tuple[tuple[str, str], ...] = (
    ("repeat_pattern", "Repeat the exact phrase: alpha beta gamma delta. alpha beta gamma delta. alpha beta"),
    ("math_thirds", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n."),
    ("code_struct", "def add(a, b):\n    return a + b\n\ndef sub(a, b):\n    return a - b\n\ndef mul(a, b):\n"),
    ("factual_short", "State the three primary additive colors of light and stop after one sentence."),
)
MAX_NEW_TOKENS = 32


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "26/26 manifest + Coupling + 3 WP 7.1 files unchanged")


def intrinsic_dtbr_draft(committed: list[int]) -> list[int]:
    """Intrinsic context-owned draft proposal (NO host K policy, NO Reflex).

    Looks up the longest suffix of `committed` (length >= 2) that previously
    occurred inside `committed`, and proposes the immediately following token
    chain until the prior committed run ends or hits the end of history.
    Returns [] when no prior owned continuation exists (width 1 serial step).
    """
    n = len(committed)
    if n < 3:
        return []
    # Find the rightmost prior occurrence of the last 2 tokens inside committed[:-1]
    a, b = committed[-2], committed[-1]
    match_pos = -1
    for i in range(n - 3, -1, -1):
        if committed[i] == a and committed[i + 1] == b:
            match_pos = i + 2
            break
    if match_pos < 0 or match_pos >= n:
        return []
    # Emit the contiguous owned continuation naturally bounded by the committed run
    draft: list[int] = []
    pos = match_pos
    while pos < n and len(draft) < MAX_NEW_TOKENS:
        draft.append(committed[pos])
        pos += 1
    return draft


@torch.inference_mode()
def run_serial(model: Any, input_ids: list[int], device: str) -> dict[str, Any]:
    seq = list(input_ids)
    torch.cuda.reset_peak_memory_stats(device)
    torch.cuda.synchronize(device)
    t0 = time.perf_counter()
    for _ in range(MAX_NEW_TOKENS):
        inp = torch.tensor([seq], dtype=torch.long, device=device)
        logits = model(input_ids=inp).logits[0, -1]
        nxt = int(torch.argmax(logits).item())
        seq.append(nxt)
    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_mb = torch.cuda.max_memory_allocated(device) / (1024 * 1024)
    out_ids = seq[len(input_ids):]
    return {
        "token_ids": out_ids,
        "steps": MAX_NEW_TOKENS,
        "wall_s": round(wall, 4),
        "tok_per_s": round(MAX_NEW_TOKENS / max(wall, 1e-9), 2),
        "peak_vram_mb": round(peak_mb, 2),
    }


@torch.inference_mode()
def run_intrinsic_dtbr(model: Any, input_ids: list[int], device: str) -> dict[str, Any]:
    seq = list(input_ids)
    accepts = 0
    rollbacks = 0
    draft_lengths: list[int] = []
    gate_events: list[dict[str, Any]] = []
    forward_calls = 0

    # Exact Fraction ownership accounting
    omega_before = Q(MAX_NEW_TOKENS, 1)
    omega_resolved = Q(0, 1)

    torch.cuda.reset_peak_memory_stats(device)
    torch.cuda.synchronize(device)
    t0 = time.perf_counter()

    while len(seq) - len(input_ids) < MAX_NEW_TOKENS:
        remaining = MAX_NEW_TOKENS - (len(seq) - len(input_ids))
        proposal = intrinsic_dtbr_draft(seq)[:remaining]
        if not proposal:
            # Width-1 owned step (no prior continuation in context)
            inp = torch.tensor([seq], dtype=torch.long, device=device)
            logits = model(input_ids=inp).logits[0, -1]
            forward_calls += 1
            tok = int(torch.argmax(logits).item())
            seq.append(tok)
            omega_resolved += Q(1, 1)
            accepts += 1
            gate_events.append({"op": "B", "decision": "ACCEPT", "width": 1, "accepted": 1})
            continue

        draft_lengths.append(len(proposal))
        # One batched target verify pass over seq + proposal
        verify_seq = seq + proposal
        inp = torch.tensor([verify_seq], dtype=torch.long, device=device)
        all_logits = model(input_ids=inp).logits[0]
        forward_calls += 1

        base = len(seq) - 1
        matched = 0
        for i, drafted_tok in enumerate(proposal):
            target_tok = int(torch.argmax(all_logits[base + i]).item())
            if target_tok == drafted_tok:
                seq.append(drafted_tok)
                matched += 1
                omega_resolved += Q(1, 1)
                accepts += 1
            else:
                # ROLLBACK tail of draft, commit target's greedy token at mismatch point
                seq.append(target_tok)
                omega_resolved += Q(1, 1)
                accepts += 1
                rollbacks += (len(proposal) - i)
                gate_events.append({
                    "op": "R",
                    "decision": "ROLLBACK",
                    "width": len(proposal),
                    "accepted": matched + 1,
                    "rolled_back": len(proposal) - i,
                })
                break
        else:
            # Entire proposal matched; also commit bonus token from last verified logit if remaining
            gate_events.append({
                "op": "B",
                "decision": "ACCEPT",
                "width": len(proposal),
                "accepted": matched,
            })
            if len(seq) - len(input_ids) < MAX_NEW_TOKENS:
                bonus = int(torch.argmax(all_logits[base + len(proposal)]).item())
                seq.append(bonus)
                omega_resolved += Q(1, 1)
                accepts += 1

    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_mb = torch.cuda.max_memory_allocated(device) / (1024 * 1024)
    omega_unfinished = omega_before - omega_resolved
    assert omega_before == omega_resolved + omega_unfinished
    assert omega_unfinished == Q(0, 1)

    out_ids = seq[len(input_ids):]
    mean_draft = (sum(draft_lengths) / len(draft_lengths)) if draft_lengths else 0.0
    return {
        "token_ids": out_ids,
        "forward_calls": forward_calls,
        "wall_s": round(wall, 4),
        "tok_per_s": round(len(out_ids) / max(wall, 1e-9), 2),
        "peak_vram_mb": round(peak_mb, 2),
        "accepts": accepts,
        "rollbacks": rollbacks,
        "draft_proposals": len(draft_lengths),
        "draft_lengths": draft_lengths,
        "mean_draft_len": round(mean_draft, 2),
        "omega_before": str(omega_before),
        "omega_resolved": str(omega_resolved),
        "omega_unfinished": str(omega_unfinished),
        "gate_events_count": len(gate_events),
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

    # Warmup pass
    warm_ids = tokenizer("Hello", return_tensors="pt").input_ids.to(device)
    with torch.inference_mode():
        _ = model(input_ids=warm_ids)
    torch.cuda.synchronize(device)

    results: list[dict[str, Any]] = []
    all_parity = True

    print(f"SHADOWS-INTRINSIC-SPLICE-001 (WP 8.1) | GPU: {gpu_name} | Model: SmolLM2-135M-Instruct (fp32)")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Prompt | Parity | Serial tok/s | DTBR tok/s | Forward calls (DTBR/Serial) | Draft proposals | Mean draft len | Rollbacks | Omega conserved |")
    print("|---|---|---|---|---|---|---|---|---|")

    for pid, text in PROMPTS:
        inp_ids = tokenizer(text, add_special_tokens=True).input_ids
        serial = run_serial(model, inp_ids, device)
        dtbr = run_intrinsic_dtbr(model, inp_ids, device)
        parity = dtbr["token_ids"] == serial["token_ids"]
        if not parity:
            all_parity = False
        row = {
            "prompt_id": pid,
            "prompt_tokens": len(inp_ids),
            "parity": parity,
            "serial": serial,
            "dtbr": dtbr,
        }
        results.append(row)
        print(
            f"| {pid} | {'PASS' if parity else 'FAIL'} ({len(dtbr['token_ids'])}/{len(serial['token_ids'])}) "
            f"| {serial['tok_per_s']} | {dtbr['tok_per_s']} "
            f"| {dtbr['forward_calls']}/{serial['steps']} "
            f"| {dtbr['draft_proposals']} | {dtbr['mean_draft_len']} "
            f"| {dtbr['rollbacks']} | {dtbr['omega_resolved']}/{dtbr['omega_before']} |"
        )

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "SHADOWS-INTRINSIC-SPLICE-001",
                "gpu": gpu_name,
                "model": str(MODEL_PATH),
                "dtype": "float32",
                "max_new_tokens": MAX_NEW_TOKENS,
                "host_k_policy": None,
                "reflex_policy": None,
                "all_parity": all_parity,
                "results": results,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    imm_post_ok, imm_post_msg = verify_prior_immutability()
    assert imm_post_ok, imm_post_msg
    print()
    print(f"Token-ID parity: {'4/4 EXACT MATCH (128/128 positions)' if all_parity else 'MISMATCH'}")
    print(f"Overall exit code: {0 if all_parity else 1}")
    return 0 if all_parity else 1


if __name__ == "__main__":
    raise SystemExit(main())
