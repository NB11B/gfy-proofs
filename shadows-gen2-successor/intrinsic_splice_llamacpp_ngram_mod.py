#!/usr/bin/env python3
"""SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.5):
Non-interactive llama.cpp raw completion sweep with --ignore-eos -n 256:
  - llamacpp_serial_raw:    --spec-type none
  - llamacpp_ngram_mod_raw: --spec-type ngram-mod --spec-ngram-mod-n-min 2
                            --spec-ngram-mod-n-max 8 --spec-ngram-mod-n-match 2

Precision boundary: Q4_K_M / Q8_0 KV external native reference — NOT an fp32
token-ID parity comparator against PyTorch.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import statistics
import subprocess
import time
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-45.json"
RECEIPTS_OUT = HERE / "intrinsic_splice_llamacpp_ngram_mod_receipts.json"
LLAMA_CLI = pathlib.Path("/home/nb11bdev/.local/bin/llama-cli")
SMOL_GGUF = pathlib.Path("/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf")

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    HERE / "GLOBAL-MANIFEST-45.json": "a7c5e00132b2a782928aa5b1b867b6415a5c6f05220cf3e81a5f2ea8b1e10aa4",
    HERE / "verify_all.py": "0e26822ef0dd13486d9c48e9fdac048b6567f98c2115c044eabbfc2d67640c3e",
    HERE / "Makefile.all": "788b28c8918b69e27826cfb9a552530707b4398b84b630e25493b5de2b41dce2",
    HERE / "proofevolve_diamond_memo_harness.py": "711db4041de692bf0584a424057f7efdae12941cbbe62eb7390409f36efaf4bc",
    HERE / "proofevolve_diamond_memo_receipts.json": "8f60aa412c6710d52f8d97ac3645f34ac5a3a38a015d8d1564b1f98b768a774f",
    HERE / "PROOFEVOLVE-RECEIPT-001-diamond-memo-spec.md": "7abb8ae4b902ea58da4e08bfdeca0ef8c542ea586b2b4ea9636a39ac6bae5fa0",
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
    return (True, "45/45 manifest + 3 WP 9.1 + 3 WP 7.3 unchanged (51/51)")


def run_llama_once(prompt: str, extra_flags: list[str], max_new: int = 256) -> dict[str, Any]:
    cmd = [
        str(LLAMA_CLI),
        "-m", str(SMOL_GGUF),
        "-st",
        "--simple-io",
        "--temp", "0",
        "--ignore-eos",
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
    assert LLAMA_CLI.is_file() and SMOL_GGUF.is_file()

    serial_flags = ["--spec-type", "none"]
    ngram_mod_flags = [
        "--spec-type", "ngram-mod",
        "--spec-ngram-mod-n-min", "2",
        "--spec-ngram-mod-n-max", "8",
        "--spec-ngram-mod-n-match", "2",
    ]

    print("SHADOWS-INTRINSIC-SPLICE-001 (WP 8.5: llama.cpp --spec-type ngram-mod, --ignore-eos -n 256)")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Prompt | Target n | Serial raw tok/s (med) | ngram-mod raw tok/s (med) | Ratio | Prompt tok/s (ser/mod) | All exit 0 |")
    print("|---|---:|---:|---:|---:|---|---|")

    rows: list[dict[str, Any]] = []
    all_ok = True

    for pid, text in PROMPTS:
        s_runs = []
        m_runs = []
        for _ in range(3):
            s_runs.append(run_llama_once(text, serial_flags))
            m_runs.append(run_llama_once(text, ngram_mod_flags))

        rc_ok = all(r["returncode"] == 0 and r["parsed"] for r in s_runs + m_runs)
        if not rc_ok:
            all_ok = False
        s_gen = statistics.median([r["gen_tps"] for r in s_runs if r["gen_tps"] is not None])
        m_gen = statistics.median([r["gen_tps"] for r in m_runs if r["gen_tps"] is not None])
        s_pr = statistics.median([r["prompt_tps"] for r in s_runs if r["prompt_tps"] is not None])
        m_pr = statistics.median([r["prompt_tps"] for r in m_runs if r["prompt_tps"] is not None])
        ratio = m_gen / max(s_gen, 1e-9)

        row = {
            "prompt_id": pid,
            "target_tokens": 256,
            "all_exit_0": rc_ok,
            "serial_raw_gen_tps_med": round(s_gen, 2),
            "ngram_mod_raw_gen_tps_med": round(m_gen, 2),
            "ratio_ngram_mod_vs_serial": round(ratio, 3),
            "serial_prompt_tps_med": round(s_pr, 2),
            "ngram_mod_prompt_tps_med": round(m_pr, 2),
            "serial_wall_med_s": round(statistics.median([r["wall_s"] for r in s_runs]), 3),
            "ngram_mod_wall_med_s": round(statistics.median([r["wall_s"] for r in m_runs]), 3),
        }
        rows.append(row)
        print(f"| {pid} | 256 | {s_gen:.2f} | {m_gen:.2f} | {ratio:.2f}x | {s_pr:.1f} / {m_pr:.1f} | {'PASS' if rc_ok else 'FAIL'} |")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "SHADOWS-INTRINSIC-SPLICE-001-WP8.5",
                "binary": str(LLAMA_CLI),
                "model_gguf": str(SMOL_GGUF),
                "precision": "Q4_K_M / Q8_0 KV (external native reference, NOT fp32 parity comparator)",
                "max_new_tokens": 256,
                "ignore_eos": True,
                "serial_flags": ["-st", "--simple-io", "--temp", "0", "--ignore-eos", "-n", "256", *serial_flags],
                "ngram_mod_flags": ["-st", "--simple-io", "--temp", "0", "--ignore-eos", "-n", "256", *ngram_mod_flags],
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
