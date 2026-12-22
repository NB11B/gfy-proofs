#!/usr/bin/env python3
"""SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.3):
Forced-mismatch / zero-accept slowdown control + organic non-repeat check
on the RTX 5070 with ABBA pairing, exact token-ID parity, exact Fraction Omega
conservation, and DynamicCache.crop KV-trim audit.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import statistics
import subprocess
import time
from fractions import Fraction as Q
from typing import Any

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "SHADOWS-SPACE-001-manifest.json"
RECEIPTS_OUT = HERE / "intrinsic_splice_worstcase_receipts.json"
MODEL_PATH = pathlib.Path(
    "/home/nb11bdev/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-135M-Instruct/snapshots/12fd25f77366fa6b3b4b768ec3050bf629380bac"
)
LLAMA_CLI = pathlib.Path("/home/nb11bdev/.local/bin/llama-cli")
SMOL_GGUF = pathlib.Path("/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf")

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    pathlib.Path("/home/nb11bdev/Work/formal-math/ShadowsSpace001Coupling.lean"): "a7228cb4ff2badd039e8e3d5254ecc5c0a7d4c42b6f238ba48a90f913f9913e6",
    HERE / "proofevolve_receipt_harness.py": "15438a2f1e24f1d613efebda340c18afa94b9d709cc9b7c6bcb33e05cf1cfeab",
    pathlib.Path("/home/nb11bdev/Work/formal-math/ProofEvolveReceipt.lean"): "98b297f5e32caa3663d76506fc75005e13eb3f38ec8abf3b207af9949df133da",
    HERE / "PROOFEVOLVE-RECEIPT-001-spec.md": "cee3dcf0a1edb568db86b14c8d31b831bc3ad486c99aaead907a7785c922817a",
    HERE / "intrinsic_splice_harness.py": "bac4955dba1cb82f20562869d68314d6fa8746a273caf04b035a1c19f9893ba0",
    HERE / "intrinsic_splice_receipts.json": "dda4fb018ca9e2b2065ecce3797a05ba62b947736d0f4dfd3a9beecf18621e2d",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-spec.md": "3e211102a6f2dc9db221fe9e3ef170380f0637ccc12c417f0fd83c605d4148cc",
    HERE / "intrinsic_splice_abba.py": "4795bc04a612a92b1cf5430c1c0c7c43ccb3940c8e87f6ad2febfd3334db841f",
    HERE / "intrinsic_splice_abba_receipts.json": "85e6cf1b2b066a1a20f3a108201bbf55f073548966b1f5f811cfbb080d320377",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-abba-spec.md": "cb8a3a26f71cc776d09ec92dd27560b779e9023b05c3d50ebca39a790f81d9df",
}

ORGANIC_PROMPT = (
    "Write a single concise news paragraph covering a city harbor ferry delay, "
    "a municipal library roof repair, a weekend botanical exhibit, and a regional "
    "chess tournament result, avoiding repeated phrases."
)
BASE_PROMPT = "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n."


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "26/26 manifest + Coupling + WP 7.1 + WP 8.1 + WP 8.2 unchanged")


def intrinsic_dtbr_draft(committed: list[int], remaining: int) -> list[int]:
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

    inp = torch.tensor([input_ids], dtype=torch.long, device=device)
    out = model(input_ids=inp, past_key_values=kv, use_cache=True)
    nxt = int(torch.argmax(out.logits[0, -1]).item())
    out_ids.append(nxt)
    fwd = 1

    for _ in range(max_new - 1):
        step_inp = torch.tensor([[nxt]], dtype=torch.long, device=device)
        out = model(input_ids=step_inp, past_key_values=kv, use_cache=True)
        fwd += 1
        nxt = int(torch.argmax(out.logits[0, -1]).item())
        out_ids.append(nxt)

    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_bytes = int(torch.cuda.max_memory_allocated(device))
    return {
        "token_ids": out_ids,
        "forward_calls": fwd,
        "wall_s": wall,
        "tok_per_s": max_new / max(wall, 1e-9),
        "peak_cuda_mem_bytes": peak_bytes,
    }


@torch.inference_mode()
def run_dtbr_arm(
    model: Any,
    input_ids: list[int],
    max_new: int,
    device: str,
    *,
    mode: str,
    oracle_ids: list[int],
) -> dict[str, Any]:
    """Run either forced_mismatch_lenK or organic intrinsic DTBR with DynamicCache.crop."""
    committed = list(input_ids)
    kv = DynamicCache()
    fwd = 0
    accepted_draft_tokens = 0
    rollbacks = 0
    total_cropped_tokens = 0
    kv_trim_ok = True
    vocab_size = model.config.vocab_size

    omega_before = Q(max_new, 1)
    omega_resolved = Q(0, 1)

    torch.cuda.reset_peak_memory_stats(device)
    torch.cuda.synchronize(device)
    t0 = time.perf_counter()

    if len(committed) > 1:
        pre = torch.tensor([committed[:-1]], dtype=torch.long, device=device)
        _ = model(input_ids=pre, past_key_values=kv, use_cache=True)
        fwd += 1

    while len(committed) - len(input_ids) < max_new:
        step = len(committed) - len(input_ids)
        remaining = max_new - step

        if mode == "forced_mismatch_len1":
            bad_tok = (oracle_ids[step] + 1) % vocab_size
            proposal = [bad_tok]
        elif mode == "forced_mismatch_len8":
            bad_tok = (oracle_ids[step] + 1) % vocab_size
            plen = min(8, remaining)
            proposal = [(bad_tok + k) % vocab_size for k in range(plen)]
        else:
            proposal = intrinsic_dtbr_draft(committed, remaining)

        if not proposal:
            step_inp = torch.tensor([[committed[-1]]], dtype=torch.long, device=device)
            out = model(input_ids=step_inp, past_key_values=kv, use_cache=True)
            fwd += 1
            nxt = int(torch.argmax(out.logits[0, -1]).item())
            committed.append(nxt)
            omega_resolved += Q(1, 1)
            continue

        verify_tokens = [committed[-1]] + proposal
        inp = torch.tensor([verify_tokens], dtype=torch.long, device=device)
        out = model(input_ids=inp, past_key_values=kv, use_cache=True)
        fwd += 1
        logits = out.logits[0]

        mismatched = False
        for i, drafted_tok in enumerate(proposal):
            target_tok = int(torch.argmax(logits[i]).item())
            if target_tok == drafted_tok:
                committed.append(drafted_tok)
                omega_resolved += Q(1, 1)
                accepted_draft_tokens += 1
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

        target_kv_len = len(committed) - 1
        cur_kv_len = kv.get_seq_length()
        if cur_kv_len > target_kv_len:
            delta = cur_kv_len - target_kv_len
            kv.crop(-delta)
            total_cropped_tokens += delta
            if kv.get_seq_length() != target_kv_len:
                kv_trim_ok = False
        elif cur_kv_len != target_kv_len:
            kv_trim_ok = False

    torch.cuda.synchronize(device)
    wall = time.perf_counter() - t0
    peak_bytes = int(torch.cuda.max_memory_allocated(device))
    omega_unfinished = omega_before - omega_resolved
    assert omega_before == omega_resolved + omega_unfinished
    assert omega_unfinished == Q(0, 1)

    return {
        "token_ids": committed[len(input_ids):],
        "forward_calls": fwd,
        "wall_s": wall,
        "tok_per_s": max_new / max(wall, 1e-9),
        "peak_cuda_mem_bytes": peak_bytes,
        "accepted_draft_tokens": accepted_draft_tokens,
        "rollbacks": rollbacks,
        "total_cropped_tokens": total_cropped_tokens,
        "kv_trim_ok": kv_trim_ok,
        "omega_before": str(omega_before),
        "omega_resolved": str(omega_resolved),
        "omega_unfinished": str(omega_unfinished),
    }


def probe_llama_cpp() -> dict[str, Any]:
    if not (LLAMA_CLI.is_file() and SMOL_GGUF.is_file()):
        return {"status": "skipped: binary_or_gguf_not_found"}
    try:
        res = subprocess.run(
            [str(LLAMA_CLI), "-m", str(SMOL_GGUF), "-n", "64", "-p", BASE_PROMPT, "--temp", "0", "--no-display-prompt"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        return {
            "status": "probed_external_q4_k_m" if res.returncode == 0 else f"error_rc_{res.returncode}",
            "note": "Q4_K_M GGUF reference (not fp32 parity comparator)",
            "stderr_tail": res.stderr.strip().splitlines()[-3:] if res.stderr.strip() else [],
        }
    except Exception as exc:  # noqa: BLE001
        return {"status": f"skipped: {type(exc).__name__}"}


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

    arms = [
        ("forced_mismatch_len1", BASE_PROMPT, 64),
        ("forced_mismatch_len1", BASE_PROMPT, 256),
        ("forced_mismatch_len8", BASE_PROMPT, 64),
        ("forced_mismatch_len8", BASE_PROMPT, 256),
        ("organic_nonrepeat", ORGANIC_PROMPT, 256),
    ]

    print(f"SHADOWS-INTRINSIC-SPLICE-001 (WP 8.3 Worst-Case Control) | GPU: {gpu_name}")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Arm | Horizon | Parity | Accepted draft | Rollbacks | Cropped KV | Serial tok/s (med) | DTBR tok/s (med) | Ratio | KV trim | Peak VRAM Δ (MB) |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")

    rows: list[dict[str, Any]] = []
    all_ok = True

    for mode, prompt_text, horizon in arms:
        inp_ids = tokenizer(prompt_text, add_special_tokens=True).input_ids
        # Warmup once per condition (excluded from timing)
        oracle = run_serial_cached(model, inp_ids, horizon, device)["token_ids"]
        _ = run_dtbr_arm(model, inp_ids, min(horizon, 16), device, mode=mode, oracle_ids=oracle)

        # ABBA pairing: A -> B -> B -> A
        a1 = run_serial_cached(model, inp_ids, horizon, device)
        b1 = run_dtbr_arm(model, inp_ids, horizon, device, mode=mode, oracle_ids=oracle)
        b2 = run_dtbr_arm(model, inp_ids, horizon, device, mode=mode, oracle_ids=oracle)
        a2 = run_serial_cached(model, inp_ids, horizon, device)

        parity = (
            a1["token_ids"] == oracle
            and a2["token_ids"] == oracle
            and b1["token_ids"] == oracle
            and b2["token_ids"] == oracle
        )
        kv_ok = bool(b1["kv_trim_ok"] and b2["kv_trim_ok"])
        zero_accept_ok = (mode == "organic_nonrepeat") or (b1["accepted_draft_tokens"] == 0 and b2["accepted_draft_tokens"] == 0)
        if not (parity and kv_ok and zero_accept_ok):
            all_ok = False

        ser_med = statistics.median([a1["tok_per_s"], a2["tok_per_s"]])
        dtbr_med = statistics.median([b1["tok_per_s"], b2["tok_per_s"]])
        ratio = dtbr_med / max(ser_med, 1e-9)
        vram_delta_mb = (max(b1["peak_cuda_mem_bytes"], b2["peak_cuda_mem_bytes"]) - max(a1["peak_cuda_mem_bytes"], a2["peak_cuda_mem_bytes"])) / (1024 * 1024)

        row = {
            "arm": mode,
            "horizon": horizon,
            "parity": parity,
            "zero_accept_ok": zero_accept_ok,
            "accepted_draft_tokens": b1["accepted_draft_tokens"],
            "accepted_draft_rate": round(b1["accepted_draft_tokens"] / horizon, 4),
            "rollbacks": b1["rollbacks"],
            "total_cropped_tokens": b1["total_cropped_tokens"],
            "kv_trim_ok": kv_ok,
            "serial_tok_per_s_med": round(ser_med, 2),
            "serial_tok_per_s_minmax": [round(min(a1["tok_per_s"], a2["tok_per_s"]), 2), round(max(a1["tok_per_s"], a2["tok_per_s"]), 2)],
            "dtbr_tok_per_s_med": round(dtbr_med, 2),
            "dtbr_tok_per_s_minmax": [round(min(b1["tok_per_s"], b2["tok_per_s"]), 2), round(max(b1["tok_per_s"], b2["tok_per_s"]), 2)],
            "ratio_vs_serial": round(ratio, 3),
            "serial_forward_calls": a1["forward_calls"],
            "dtbr_forward_calls": b1["forward_calls"],
            "peak_vram_delta_mb": round(vram_delta_mb, 2),
            "omega_conserved": f"{b1['omega_resolved']}/{b1['omega_before']}",
        }
        rows.append(row)

        print(
            f"| {mode} | {horizon} | {'PASS' if parity else 'FAIL'} "
            f"| {b1['accepted_draft_tokens']} | {b1['rollbacks']} | {b1['total_cropped_tokens']} "
            f"| {ser_med:.2f} | {dtbr_med:.2f} | {ratio:.2f}x "
            f"| {'OK' if kv_ok else 'FAIL'} | {vram_delta_mb:+.2f} |"
        )

    llama_info = probe_llama_cpp()
    print(f"\nllama.cpp reference: {llama_info['status']}")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "SHADOWS-INTRINSIC-SPLICE-001-WP8.3",
                "gpu": gpu_name,
                "model": str(MODEL_PATH),
                "dtype": "float32",
                "pairing": "ABBA",
                "all_ok": all_ok,
                "llama_cpp_reference": llama_info,
                "rows": rows,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    imm_post_ok, imm_post_msg = verify_prior_immutability()
    assert imm_post_ok, imm_post_msg
    print(f"Overall exit code: {0 if (all_ok and imm_post_ok) else 1}")
    return 0 if (all_ok and imm_post_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
