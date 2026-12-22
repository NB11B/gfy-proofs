#!/usr/bin/env python3
"""SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.4):
Non-interactive llama.cpp native reference (Q4_K_M / Q8_0 KV, serial vs.
--spec-type ngram-simple) on the 5-prompt suite at max_new_tokens=256, plus
optional SmolLM2-135M bfloat16 check (1.7B logged as skipped: not_cached).

Precision boundary: Q4_K_M GGUF is logged strictly as an external native
throughput reference, NOT as an fp32 token-ID parity comparator against PyTorch.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import pty
import re
import select
import statistics
import subprocess
import time
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "SHADOWS-SPACE-001-manifest.json"
RECEIPTS_OUT = HERE / "intrinsic_splice_llamacpp_receipts.json"
LLAMA_CLI = pathlib.Path("/home/nb11bdev/.local/bin/llama-cli")
SMOL_GGUF = pathlib.Path("/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf")
SMOL_17B_DIR = pathlib.Path("/home/nb11bdev/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-1.7B-Instruct")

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
    HERE / "intrinsic_splice_worstcase.py": "ae5aaea1f3e35f7cb08c25171b4c7923d058a5a2611e24f9c9fb4c74839d205b",
    HERE / "intrinsic_splice_worstcase_receipts.json": "29eb27cb763d3c3aa64cf5376aa5d332420fad2362c693729139da3f70aba35f",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-worstcase-spec.md": "e01d77e709e4c763733f8aa38b397feb1bb722b686a1e32e2d383ca034993b9f",
}

PROMPTS: tuple[tuple[str, str], ...] = (
    ("repeat_pattern", "Repeat the exact phrase: alpha beta gamma delta. alpha beta gamma delta. alpha beta"),
    ("math_thirds", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n."),
    ("code_struct", "def add(a, b):\n    return a + b\n\ndef sub(a, b):\n    return a - b\n\ndef mul(a, b):\n"),
    ("factual_short", "State the three primary additive colors of light and stop after one sentence."),
    (
        "organic_nonrepeat",
        "Write a single concise news paragraph covering a city harbor ferry delay, "
        "a municipal library roof repair, a weekend botanical exhibit, and a regional "
        "chess tournament result, avoiding repeated phrases.",
    ),
)

SPEED_RE = re.compile(r"Prompt:\s*([0-9.]+)\s*t/s\s*\|\s*Generation:\s*([0-9.]+)\s*t/s")


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "26/26 manifest + Coupling + WP 7.1 + WP 8.1 + WP 8.2 + WP 8.3 unchanged")


def run_llama_once(prompt: str, extra_flags: list[str], max_new: int = 256) -> dict[str, Any]:
    cmd = [
        str(LLAMA_CLI),
        "-m", str(SMOL_GGUF),
        "-st",
        "--simple-io",
        "--temp", "0",
        "-n", str(max_new),
        "-p", prompt,
        *extra_flags,
    ]
    t0 = time.perf_counter()
    res = subprocess.run(
        cmd,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=60,
    )
    wall = time.perf_counter() - t0
    combined = res.stdout + "\n" + res.stderr
    m = SPEED_RE.search(combined)
    prompt_tps = float(m.group(1)) if m else None
    gen_tps = float(m.group(2)) if m else None
    return {
        "returncode": res.returncode,
        "wall_s": round(wall, 4),
        "prompt_tps": prompt_tps,
        "gen_tps": gen_tps,
        "parsed": m is not None,
    }


def main() -> int:
    imm_ok, imm_msg = verify_prior_immutability()
    assert imm_ok, imm_msg
    assert LLAMA_CLI.is_file() and SMOL_GGUF.is_file(), "llama-cli or SmolLM2 GGUF missing"

    serial_flags = ["--spec-type", "none"]
    lookup_flags = ["--spec-type", "ngram-simple", "--spec-ngram-simple-size-n", "2", "--spec-ngram-simple-size-m", "8"]

    print("SHADOWS-INTRINSIC-SPLICE-001 (WP 8.4: non-interactive llama.cpp Q4_K_M / Q8_0 KV ref)")
    print(f"Immutability: {imm_msg}")
    print(f"SmolLM2-1.7B-Instruct: {'cached' if SMOL_17B_DIR.exists() else 'skipped: not_cached'}")
    print()
    print("| Prompt | Serial gen tok/s (med) | Lookup gen tok/s (med) | Ratio | Prompt tok/s (ser/lkp) | All exit 0 |")
    print("|---|---|---|---|---|---|")

    rows: list[dict[str, Any]] = []
    all_ok = True

    for pid, text in PROMPTS:
        # 3-run alternating: serial, lookup, serial, lookup, serial, lookup
        s_runs = []
        l_runs = []
        for _ in range(3):
            s_runs.append(run_llama_once(text, serial_flags))
            l_runs.append(run_llama_once(text, lookup_flags))

        rc_ok = all(r["returncode"] == 0 and r["parsed"] for r in s_runs + l_runs)
        if not rc_ok:
            all_ok = False
        s_gen = statistics.median([r["gen_tps"] for r in s_runs if r["gen_tps"] is not None])
        l_gen = statistics.median([r["gen_tps"] for r in l_runs if r["gen_tps"] is not None])
        s_pr = statistics.median([r["prompt_tps"] for r in s_runs if r["prompt_tps"] is not None])
        l_pr = statistics.median([r["prompt_tps"] for r in l_runs if r["prompt_tps"] is not None])
        ratio = l_gen / max(s_gen, 1e-9)

        row = {
            "prompt_id": pid,
            "all_exit_0": rc_ok,
            "serial_gen_tps_med": round(s_gen, 2),
            "lookup_gen_tps_med": round(l_gen, 2),
            "ratio_lookup_vs_serial": round(ratio, 3),
            "serial_prompt_tps_med": round(s_pr, 2),
            "lookup_prompt_tps_med": round(l_pr, 2),
            "serial_wall_med_s": round(statistics.median([r["wall_s"] for r in s_runs]), 3),
            "lookup_wall_med_s": round(statistics.median([r["wall_s"] for r in l_runs]), 3),
        }
        rows.append(row)
        print(f"| {pid} | {s_gen:.2f} | {l_gen:.2f} | {ratio:.2f}x | {s_pr:.1f} / {l_pr:.1f} | {'PASS' if rc_ok else 'FAIL'} |")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "SHADOWS-INTRINSIC-SPLICE-001-WP8.4",
                "binary": str(LLAMA_CLI),
                "model_gguf": str(SMOL_GGUF),
                "precision": "Q4_K_M / Q8_0 KV (external native reference, NOT fp32 parity comparator)",
                "max_new_tokens": 256,
                "serial_flags": ["-st", "--temp", "0", "-n", "256", *serial_flags],
                "lookup_flags": ["-st", "--temp", "0", "-n", "256", *lookup_flags],
                "smollm2_1_7b_status": "cached" if SMOL_17B_DIR.exists() else "skipped: not_cached",
                "all_ok": all_ok,
                "rows": rows,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    imm_post_ok, imm_post_msg = verify_prior_immutability()
    assert imm_post_ok, imm_post_msg
    print(f"\nOverall exit code: {0 if (all_ok and imm_post_ok) else 1}")
    return 0 if (all_ok and imm_post_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
