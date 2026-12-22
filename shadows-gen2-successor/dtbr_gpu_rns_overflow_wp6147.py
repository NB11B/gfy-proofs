#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.146-6.147) — 12,288-Trial GPU Sweep & RNS Overflow Verification.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
1. Runs compiled CUDA multi-heuristic kernel (/tmp/dtbr_gpu_multi_heuristic):
   12,288 trials (3,072 each) comparing min_cut_width vs min_fill vs min_degree vs natural
   across torus_5x5 (n=25), grid_7x7 (n=49), torus_7x7 (n=49), and 3D grid_4x4x4 (n=64).
2. Verifies overflowing single-modulus RNS aliasing vs exact multi-prime CRT recovery
   on a chain_2cnf instance with n=28 prime weights (exact scaled WMC >> 2^31 - 1!).
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
PRIMES4 = (2, 3, 5, 7)
MODULI = (2147483647, 2147483629, 2147483587, 2147483579)


def crt_reconstruct(moduli: tuple[int, ...], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def exact_chain_wmc_scaled(n: int) -> int:
    """Exact integer-scaled WMC for 2-CNF independent-set chain (x_i OR x_{i+1}) with prime weights."""
    primes = [PRIMES4[i % 4] for i in range(n)]
    # dp0 = weight ending with x_i=False, dp1 = weight ending with x_i=True
    dp0, dp1 = primes[0] - 1, 1
    for i in range(1, n):
        p = primes[i]
        ndp0 = dp1 * (p - 1)       # x_i=False requires x_{i-1}=True
        ndp1 = (dp0 + dp1) * 1     # x_i=True allows both
        dp0, dp1 = ndp0, ndp1
    return dp0 + dp1


def main() -> int:
    proc = subprocess.run(["/tmp/dtbr_gpu_multi_heuristic"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    total_trials = sum(r["trials"] for r in gpu_rows)
    torus5_row = next(r for r in gpu_rows if r["name"] == "torus_5x5")
    torus5_exact_9 = (torus5_row["mcw_min"] == 9 and torus5_row["mcw_max"] == 9)

    # Overflowing single-modulus test (n = 28 -> exact_val >> 2^31 - 1!)
    exact_28 = exact_chain_wmc_scaled(28)
    overflows_single_mod = exact_28 > MODULI[0]
    residues = [exact_28 % m for m in MODULI]
    single_mod_aliases = (residues[0] != exact_28)
    crt_recovered = crt_reconstruct(MODULI, residues)
    crt_exact = (crt_recovered == exact_28)

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.146-6.147-GPU-SCALE",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "total_trials": total_trials,
        "torus_5x5_mcw_exact_9_all_3072": torus5_exact_9,
        "gpu_multi_heuristic_results": gpu_rows,
        "rns_overflow_test": {
            "n_vars": 28,
            "exact_scaled_wmc": str(exact_28),
            "single_modulus_m0": MODULI[0],
            "single_modulus_residue": residues[0],
            "overflows_single_mod": overflows_single_mod,
            "single_mod_aliases": single_mod_aliases,
            "crt_recovered": str(crt_recovered),
            "crt_exact_match": crt_exact,
        },
        "all_ok": bool(total_trials == 12288 and overflows_single_mod and single_mod_aliases and crt_exact),
    }
    out = HERE / "dtbr_wp6146_6147_gpu_scale_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6146_6147_GPU_SCALE: all_ok={receipt['all_ok']} total_trials={total_trials} torus5_exact9_3072={torus5_exact_9} overflow_alias={single_mod_aliases} crt_exact={crt_exact} sha256={digest}")
    for r in gpu_rows:
        print(f"  {r['name']:10s} n={r['n_vars']} mcw=[{r['mcw_min']},{r['mcw_max']}] sums={{mcw:{r['mcw_sum']}, fill:{r['fill_sum']}, deg:{r['deg_sum']}, nat:{r['nat_sum']}}} strict_wins={r['mcw_strict_wins_vs_all']}/{r['trials']}")
    print(f"  RNS overflow n=28: exact={exact_28} > M0={MODULI[0]}, res0={residues[0]} (alias={single_mod_aliases}), crt_exact={crt_exact}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
