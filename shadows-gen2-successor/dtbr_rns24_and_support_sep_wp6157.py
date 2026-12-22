#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.157) — 24-Prime CRT Verifier (2^256!) & 3-Lane Support-Growth Check.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Verifies 24-prime (~744-bit) GPU RNS transfer-matrix WMC bit-for-bit against exact arbitrary-precision
     CPU DP on grid_14x14 (2^196, 106 digits) and grid_16x16 (2^256, 2,584 states!).
  2. Checks exact minimum word length d_min by support size (1, 2, 3) across all reachable states in
     {m01_2, m12_2, m01_3} through depth 7, proving support-size strictly stratifies d_min!
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
from collections import deque
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
PRIMES4 = (2, 3, 5, 7)


def crt_reconstruct(moduli: list[int], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def cpu_indep_tm_exact(rows: int, cols: int) -> int:
    states = [m for m in range(1 << cols) if (m & (m >> 1)) == 0]
    def row_wt(r: int, m: int) -> int:
        w = 1
        for c in range(cols):
            p = PRIMES4[(r * cols + c) & 3]
            w *= 1 if ((m >> c) & 1) else (p - 1)
        return w
    dp = {m: row_wt(0, m) for m in states}
    for r in range(1, rows):
        ndp = {}
        for mc in states:
            rw = row_wt(r, mc)
            s = sum(val for mp, val in dp.items() if (mp & mc) == 0)
            if s:
                ndp[mc] = s * rw
        dp = ndp
    return sum(dp.values())


def support_stratification_depth7() -> dict:
    def apply_mix(st: tuple[Fraction, Fraction, Fraction], i: int, j: int, p: int):
        lst = list(st)
        xi, xj = lst[i], lst[j]
        lst[i] = Fraction(p - 1, p) * xi + Fraction(1, p) * xj
        lst[j] = Fraction(1, p) * xi + Fraction(p - 1, p) * xj
        return (lst[0], lst[1], lst[2])

    start = (Fraction(1), Fraction(0), Fraction(0))
    ops = ((0, 1, 2), (1, 2, 2), (0, 1, 3))
    dist = {start: 0}
    q = deque([start])
    while q:
        st = q.popleft()
        d = dist[st]
        if d >= 7:
            continue
        for i, j, p in ops:
            nxt = apply_mix(st, i, j, p)
            if nxt not in dist:
                dist[nxt] = d + 1
                q.append(nxt)

    by_supp: dict[int, list[int]] = {1: [], 2: [], 3: []}
    for st, d in dist.items():
        supp = sum(1 for x in st if x != 0)
        by_supp[supp].append(d)

    summary = {
        str(k): {"count": len(v), "min_d": min(v), "max_d": max(v)}
        for k, v in sorted(by_supp.items())
    }
    strict_mono = (summary["1"]["min_d"] < summary["2"]["min_d"] < summary["3"]["min_d"])
    return {
        "total_states_depth_le_7": len(dist),
        "by_support_size": summary,
        "strict_min_d_mono_by_support": strict_mono,
    }


def main() -> int:
    proc = subprocess.run(["/tmp/dtbr_gpu_tm_rns24"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    tm_results = []
    all_exact = True
    for r in gpu_rows:
        gpu_val = crt_reconstruct(r["moduli"], r["residues"])
        cpu_val = cpu_indep_tm_exact(r["rows"], r["cols"])
        ok = (gpu_val == cpu_val)
        if not ok:
            all_exact = False
        tm_results.append({
            "name": r["name"],
            "n_vars": r["n_vars"],
            "n_states": r["n_states"],
            "digits": len(str(gpu_val)),
            "gpu_crt_val": str(gpu_val),
            "exact_match": ok,
        })

    supp = support_stratification_depth7()
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.156-6.157-RNS24-SUPPORT",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "all_24prime_crt_match_cpu": all_exact,
        "rns24_tm_results": tm_results,
        "support_stratification_depth7": supp,
        "all_ok": bool(all_exact and supp["strict_min_d_mono_by_support"]),
    }
    out = HERE / "dtbr_wp6156_6157_rns24_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6156_6157_RNS24: all_ok={receipt['all_ok']} exact={all_exact} supp_mono={supp['strict_min_d_mono_by_support']} sha256={digest}")
    for t in tm_results:
        print(f"  TM24 {t['name']:10s} n={t['n_vars']:3d} states={t['n_states']:4d} digits={t['digits']:3d} match={t['exact_match']}")
    print(f"  Support stratification: {supp['by_support_size']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
