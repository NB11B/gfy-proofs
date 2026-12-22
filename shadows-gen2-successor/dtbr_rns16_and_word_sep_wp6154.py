#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.154) — 16-Prime CRT Verifier (2^196!) & Semigroup Word-Length Separation.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Verifies 16-prime GPU RNS transfer-matrix WMC bit-for-bit against exact arbitrary-precision CPU DP
     on grid_10x10 (2^100), grid_12x12 (2^144), and grid_14x14 (2^196)!
  2. Reports exact Fibonacci transfer-matrix state-count & VRAM ceiling ladder for c in {10,12,14,16,18,20}.
  3. Hunts for exact non-commutative word-length separation in {m01_2, m12_2, m01_3} through depth 7:
     two reachable states sharing identical (max v_2, max v_3) valuation pairs yet strictly different d_min!
"""

from __future__ import annotations

import hashlib
import json
import math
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


def fib_ceiling_ladder() -> list[dict]:
    def fib(k: int) -> int:
        a, b = 0, 1
        for _ in range(k):
            a, b = b, a + b
        return a
    rows = []
    for c in (10, 12, 14, 16, 18, 20):
        n = c * c
        st = fib(c + 2)
        prod_p = math.prod(PRIMES4[i & 3] for i in range(n))
        k_primes = (prod_p.bit_length() + 29) // 30
        rows.append({
            "cols": c,
            "n_vars": n,
            "fib_states": st,
            "prod_p_bits": prod_p.bit_length(),
            "k_31bit_primes_needed": k_primes,
            "dense_matrix_mb_u64": (st * st * 8) // (1024 * 1024),
        })
    return rows


def word_length_separation_depth7() -> dict:
    def apply_mix(st: tuple[Fraction, Fraction, Fraction], i: int, j: int, p: int):
        lst = list(st)
        xi, xj = lst[i], lst[j]
        lst[i] = Fraction(p - 1, p) * xi + Fraction(1, p) * xj
        lst[j] = Fraction(1, p) * xi + Fraction(p - 1, p) * xj
        return (lst[0], lst[1], lst[2])

    def v_p(x: int, p: int) -> int:
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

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

    by_sig: dict[tuple[int, int], list[tuple[int, tuple[str, ...]]]] = {}
    for st, d in dist.items():
        sig = (max(v_p(x.denominator, 2) for x in st), max(v_p(x.denominator, 3) for x in st))
        by_sig.setdefault(sig, []).append((d, tuple(f"{x.numerator}/{x.denominator}" for x in st)))

    sep_witness = None
    for sig, items in sorted(by_sig.items()):
        ds = sorted({d for d, _ in items})
        if len(ds) >= 2:
            s_min = min((x for x in items if x[0] == ds[0]), key=lambda t: t[1])
            s_max = min((x for x in items if x[0] == ds[-1]), key=lambda t: t[1])
            sep_witness = {
                "val_sig_v2_v3": list(sig),
                "short_len": s_min[0],
                "short_state": list(s_min[1]),
                "long_len": s_max[0],
                "long_state": list(s_max[1]),
                "gap": s_max[0] - s_min[0],
            }
            break
    return {
        "total_states_depth_le_7": len(dist),
        "separation_found": sep_witness is not None,
        "witness": sep_witness,
    }


def main() -> int:
    proc = subprocess.run(["/tmp/dtbr_gpu_tm_rns16"], capture_output=True, text=True, check=True)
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

    ladder = fib_ceiling_ladder()
    sep = word_length_separation_depth7()

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.153-6.154-RNS16-WORDSEP",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "all_16prime_crt_match_cpu": all_exact,
        "rns16_tm_results": tm_results,
        "hardware_ceiling_ladder": ladder,
        "word_length_separation_depth7": sep,
        "all_ok": bool(all_exact and sep["separation_found"]),
    }
    out = HERE / "dtbr_wp6153_6154_rns16_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6153_6154_RNS16: all_ok={receipt['all_ok']} exact={all_exact} sep_found={sep['separation_found']} sha256={digest}")
    for t in tm_results:
        print(f"  TM16 {t['name']:10s} n={t['n_vars']:3d} states={t['n_states']:3d} digits={t['digits']:3d} match={t['exact_match']}")
    print(f"  Word-len sep: {sep['witness']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
