#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.142-6.143) — GPU Bitmask Cut-Width + Exact RNS/CRT WMC Verifier.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Invokes compiled CUDA binaries (/tmp/dtbr_gpu_cutwidth and /tmp/dtbr_gpu_rns_wmc) on the RTX 5070 Laptop GPU,
reconstructs exact arbitrary-precision integers via CRT, and cross-checks 100% parity against the pure-Python
CPU fractions.Fraction WMC oracle!
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
import subprocess
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
PRIMES4 = (2, 3, 5, 7)


def make_grid_clauses(rows: int, cols: int, torus: bool = False) -> tuple[int, list]:
    n = rows * cols
    clauses = []
    def vid(r: int, c: int) -> int:
        return r * cols + c
    for r in range(rows):
        for c in range(cols):
            u = vid(r, c)
            if c + 1 < cols:
                v = vid(r, c + 1)
                clauses.append(((u, True), (v, True)))
                clauses.append(((u, False), (v, False)))
            elif torus:
                v = vid(r, 0)
                clauses.append(((u, True), (v, True)))
                clauses.append(((u, False), (v, False)))
            if r + 1 < rows:
                v = vid(r + 1, c)
                clauses.append(((u, True), (v, False)))
            elif torus:
                v = vid(0, c)
                clauses.append(((u, True), (v, False)))
    return n, clauses


def simplify_clauses(clauses: tuple, var: int, val: bool):
    new_clauses = []
    for cl in clauses:
        sat = False
        new_cl = []
        for v, pos in cl:
            if v == var:
                if pos == val:
                    sat = True
                    break
            else:
                new_cl.append((v, pos))
        if not sat:
            if not new_cl:
                return None
            new_clauses.append(tuple(sorted(new_cl)))
    return tuple(sorted(set(new_clauses)))


def cpu_exact_wmc_scaled(n: int, clauses: list) -> int:
    """Exact integer-scaled WMC(F) * prod_i p_i using pure fractions.Fraction DAG."""
    primes = [PRIMES4[i % 4] for i in range(n)]
    pos_w = [Fraction(1, primes[i]) for i in range(n)]
    neg_w = [Fraction(primes[i] - 1, primes[i]) for i in range(n)]
    memo: dict[tuple[int, tuple], Fraction] = {}

    def solve(idx: int, cls: tuple | None) -> Fraction:
        if cls is None:
            return Fraction(0)
        if not cls:
            return Fraction(1)
        if idx >= n:
            return Fraction(1)
        key = (idx, cls)
        if key in memo:
            return memo[key]
        present = any(lv == idx for cl in cls for lv, _ in cl)
        if not present:
            ans = solve(idx + 1, cls)
        else:
            ans = pos_w[idx] * solve(idx + 1, simplify_clauses(cls, idx, True)) + \
                  neg_w[idx] * solve(idx + 1, simplify_clauses(cls, idx, False))
        memo[key] = ans
        return ans

    root_cls = tuple(sorted(set(tuple(sorted(cl)) for cl in clauses)))
    val = solve(0, root_cls)
    denom_prod = math.prod(primes)
    scaled = val * denom_prod
    assert scaled.denominator == 1
    return int(scaled.numerator)


def crt_reconstruct(moduli: list[int], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def main() -> int:
    cw_proc = subprocess.run(["/tmp/dtbr_gpu_cutwidth"], capture_output=True, text=True, check=True)
    cw_rows = [json.loads(line) for line in cw_proc.stdout.strip().splitlines()]
    # Strip volatile kernel_us from the hash-locked receipt so PYTHONHASHSEED / runs stay deterministic!
    cw_deterministic = [
        {k: v for k, v in row.items() if k != "kernel_us"}
        for row in cw_rows
    ]
    all_4096_wins = all(row["mcw_strict_wins"] == row["trials"] for row in cw_deterministic)
    torus_5x5_exact_9 = any(
        row["name"] == "torus_5x5" and row["mcw_min"] == 9 and row["mcw_max"] == 9
        for row in cw_deterministic
    )

    rns_proc = subprocess.run(["/tmp/dtbr_gpu_rns_wmc"], capture_output=True, text=True, check=True)
    rns_rows = [json.loads(line) for line in rns_proc.stdout.strip().splitlines()]

    specs = {
        "grid_4x4": (4, 4, False),
        "torus_4x4": (4, 4, True),
        "grid_4x5": (4, 5, False),
    }
    parity_rows = []
    all_crt_exact = True
    for row in rns_rows:
        r, c, torus = specs[row["name"]]
        n, cls = make_grid_clauses(r, c, torus)
        gpu_val = crt_reconstruct(row["moduli"], row["residues"])
        cpu_val = cpu_exact_wmc_scaled(n, cls)
        ok = (gpu_val == cpu_val)
        if not ok:
            all_crt_exact = False
        parity_rows.append({
            "name": row["name"],
            "n_vars": n,
            "gpu_crt_scaled_wmc": gpu_val,
            "cpu_fraction_scaled_wmc": cpu_val,
            "exact_match": ok,
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.142-6.143-GPU",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "cuda_compiler": "nvcc 13.5 (-O3 -arch=native)",
        "float_free": True,
        "rng_free": True,
        "cutwidth_sweep_total_trials": sum(r["trials"] for r in cw_deterministic),
        "all_4096_mcw_strict_wins": all_4096_wins,
        "torus_5x5_mcw_exact_9_all_1024": torus_5x5_exact_9,
        "cutwidth_results": cw_deterministic,
        "all_gpu_crt_match_cpu_fraction_oracle": all_crt_exact,
        "rns_crt_parity": parity_rows,
        "all_ok": bool(all_4096_wins and torus_5x5_exact_9 and all_crt_exact),
    }
    out = HERE / "dtbr_wp6142_6143_gpu_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6142_6143_GPU: all_ok={receipt['all_ok']} trials={receipt['cutwidth_sweep_total_trials']} wins_4096={all_4096_wins} torus5_exact9={torus_5x5_exact_9} crt_exact={all_crt_exact} sha256={digest}")
    for pr in parity_rows:
        print(f"  {pr['name']:10s} n={pr['n_vars']} gpu={pr['gpu_crt_scaled_wmc']} cpu={pr['cpu_fraction_scaled_wmc']} match={pr['exact_match']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
