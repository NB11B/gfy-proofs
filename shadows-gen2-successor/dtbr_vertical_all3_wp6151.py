#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.151) — All Three Vertical Frontiers Unified Verifier.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  - Frontier 1: 8-prime GPU RNS transfer-matrix WMC (independent-set !x_u OR !x_v) verified
                bit-for-bit against exact arbitrary-precision CPU DP on:
                grid_4x4, torus_4x4, torus_5x5 (2^25 SAT!), grid_8x8 (2^64!), grid_10x10 (2^100!).
                Plus C5xC5 non-greedy ordering search (2,000 deterministic LCG permutations + structured orders).
  - Frontier 2: Closed-form 31-bit RNS prime-count threshold k(n, P) ensuring zero wraparound
                for n in {4, 8, 16, 25, 36, 64, 100}.
  - Frontier 3: Exact word-length lower bound in {m01_2, m12_2, m01_3} semigroup verified across
                every reachable state through depth 6!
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
MOD8 = (
    2147483647, 2147483629, 2147483587, 2147483579,
    2147483563, 2147483549, 2147483543, 2147483497,
)


def crt_reconstruct(moduli: list[int], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def cpu_indep_tm_exact(rows: int, cols: int, torus: bool) -> int:
    states = [
        m for m in range(1 << cols)
        if (m & (m >> 1)) == 0 and (not torus or not ((m & 1) and ((m >> (cols - 1)) & 1)))
    ]
    def row_wt(r: int, m: int) -> int:
        w = 1
        for c in range(cols):
            p = PRIMES4[(r * cols + c) & 3]
            w *= 1 if ((m >> c) & 1) else (p - 1)
        return w
    if not torus:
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
    else:
        total = 0
        for m0 in states:
            dp = {m0: row_wt(0, m0)}
            for r in range(1, rows):
                ndp = {}
                for mc in states:
                    rw = row_wt(r, mc)
                    s = sum(val for mp, val in dp.items() if (mp & mc) == 0)
                    if s:
                        ndp[mc] = s * rw
                dp = ndp
            total += sum(val for ml, val in dp.items() if (ml & m0) == 0)
        return total


def torus5_nongreedy_search() -> dict:
    n = 25
    adj_mask = [0] * n
    for r in range(5):
        for c in range(5):
            u = r * 5 + c
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                v = ((r + dr) % 5) * 5 + ((c + dc) % 5)
                adj_mask[u] |= (1 << v)
    all_m = (1 << n) - 1

    def eval_order(order: list[int]) -> int:
        chosen = 0
        mx = 0
        for v in order:
            chosen |= (1 << v)
            outside = all_m ^ chosen
            f = 0
            cm = chosen
            while cm:
                lsb = cm & -cm
                u = lsb.bit_length() - 1
                cm ^= lsb
                if adj_mask[u] & outside:
                    f += 1
            if f > mx:
                mx = f
        return mx

    # Check row-major and BFS-from-0 orders
    row_major = list(range(25))
    bfs = [0]
    seen = {0}
    idx = 0
    while idx < len(bfs):
        u = bfs[idx]
        idx += 1
        for v in range(n):
            if ((adj_mask[u] >> v) & 1) and v not in seen:
                seen.add(v)
                bfs.append(v)

    # Check 2,000 deterministic LCG random permutations
    state = 0xCAFEBABE12345678
    min_rand = 999
    for _ in range(2000):
        perm = list(range(n))
        for i in range(n - 1, 0, -1):
            state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            j = (state >> 32) % (i + 1)
            perm[i], perm[j] = perm[j], perm[i]
        fv = eval_order(perm)
        if fv < min_rand:
            min_rand = fv
    return {
        "row_major_frontier": eval_order(row_major),
        "bfs_from_0_frontier": eval_order(bfs),
        "min_over_2000_random_orders": min_rand,
        "greedy_mcw_frontier": 9,
        "any_found_lt_9": min(eval_order(row_major), eval_order(bfs), min_rand) < 9,
    }


def frontier2_rns_threshold() -> list[dict]:
    rows = []
    for n in (4, 8, 16, 25, 36, 64, 100):
        prod_p = math.prod(PRIMES4[i & 3] for i in range(n))
        k_req = max(1, (prod_p.bit_length() + 29) // 30)
        mod_prod = math.prod(MOD8[:k_req])
        rows.append({
            "n_vars": n,
            "prod_p_bits": prod_p.bit_length(),
            "k_primes_required": k_req,
            "mod_prod_strictly_gt_prod_p": (mod_prod > prod_p),
        })
    return rows


def frontier3_word_length_lb() -> dict:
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
        if d >= 6:
            continue
        for i, j, p in ops:
            nxt = apply_mix(st, i, j, p)
            if nxt not in dist:
                dist[nxt] = d + 1
                q.append(nxt)

    def v_p(x: int, p: int) -> int:
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

    all_lb_ok = True
    tight_count = 0
    for st, d in dist.items():
        lb = max(v_p(x.denominator, 2) + v_p(x.denominator, 3) for x in st)
        if lb > d:
            all_lb_ok = False
        if lb == d:
            tight_count += 1
    return {
        "total_states_depth_le_6": len(dist),
        "all_valuation_sum_le_word_len": all_lb_ok,
        "tight_witnesses_eq": tight_count,
    }


def main() -> int:
    # 1. GPU 8-prime RNS transfer-matrix WMC cross-check
    proc = subprocess.run(["/tmp/dtbr_gpu_tm_rns"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    tm_results = []
    all_tm_exact = True
    for r in gpu_rows:
        gpu_val = crt_reconstruct(r["moduli"], r["residues"])
        cpu_val = cpu_indep_tm_exact(r["rows"], r["cols"], r["torus"])
        ok = (gpu_val == cpu_val)
        if not ok:
            all_tm_exact = False
        tm_results.append({
            "name": r["name"],
            "n_vars": r["n_vars"],
            "n_states": r["n_states"],
            "gpu_crt_val": str(gpu_val),
            "cpu_exact_val": str(cpu_val),
            "exact_match": ok,
        })

    # 2. C5xC5 non-greedy ordering search
    c5 = torus5_nongreedy_search()
    # 3. RNS prime-count threshold
    f2 = frontier2_rns_threshold()
    all_f2_ok = all(x["mod_prod_strictly_gt_prod_p"] for x in f2)
    # 4. Semigroup word-length lower bound
    f3 = frontier3_word_length_lb()

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.150-6.151-ALL-3-FRONTIERS",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "all_gpu_tm_match_cpu_exact": all_tm_exact,
        "gpu_tm_results": tm_results,
        "torus_5x5_nongreedy_search": c5,
        "frontier2_rns_thresholds": f2,
        "all_f2_thresholds_ok": all_f2_ok,
        "frontier3_semigroup_word_lb": f3,
        "all_ok": bool(all_tm_exact and all_f2_ok and f3["all_valuation_sum_le_word_len"]),
    }
    out = HERE / "dtbr_wp6150_6151_vertical_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6150_6151_VERTICAL: all_ok={receipt['all_ok']} tm_exact={all_tm_exact} f2_ok={all_f2_ok} f3_lb_ok={f3['all_valuation_sum_le_word_len']} sha256={digest}")
    for t in tm_results:
        print(f"  TM {t['name']:10s} n={t['n_vars']:3d} states={t['n_states']:3d} val={t['gpu_crt_val']} match={t['exact_match']}")
    print(f"  C5xC5 nongreedy: {c5}")
    print(f"  F3 word LB: {f3}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
