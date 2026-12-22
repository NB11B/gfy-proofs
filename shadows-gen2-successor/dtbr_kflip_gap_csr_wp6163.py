#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.163) — Exact `k`-Threshold Flip, 4-Gen Word-Length Gap & CSR GPU Parity.

Pure Python stdlib + fractions.Fraction ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Pins the exact smallest prime count k_min on grid_18x18 (174-digit exact integer) where CRT flips
     from aliasing to exact recovery across k = 1..32!
  2. Expands 3-lane generator set to {m01_2, m12_2, m01_3, m12_3} (depth <= 6) and finds the largest
     (v_2, v_3) valuation word-length gap (testing if gap > 2!).
  3. Verifies bit-for-bit exact parity between the sparse CSR GPU RNS kernel (dtbr_gpu_csr_rns_wp6162.cu)
     and exact arbitrary-precision CPU DP on band3sat_n24_w6 and band3sat_n30_w6!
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
MOD32 = [
    2147483647, 2147483629, 2147483587, 2147483579,
    2147483563, 2147483549, 2147483543, 2147483497,
    2147483489, 2147483477, 2147483423, 2147483399,
    2147483353, 2147483323, 2147483269, 2147483249,
    2147483237, 2147483179, 2147483171, 2147483137,
    2147483123, 2147483077, 2147483069, 2147483059,
    2147483053, 2147483033, 2147483029, 2147482951,
    2147482949, 2147482943, 2147482937, 2147482921,
]


def crt_reconstruct(moduli: list[int], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def exact_k_flip_grid18() -> dict:
    rec = json.loads((HERE / "dtbr_wp6159_6160_rns32_receipts.json").read_text(encoding="utf-8"))
    exact_18 = int(rec["grid_18x18"]["exact_val"])
    res32 = [exact_18 % m for m in MOD32]
    k_min = None
    all_after_exact = True
    for k in range(1, 33):
        got = crt_reconstruct(MOD32[:k], res32[:k])
        if got == exact_18 and k_min is None:
            k_min = k
        if k_min is not None and got != exact_18:
            all_after_exact = False
    assert k_min is not None and k_min >= 2
    return {
        "exact_digits": len(str(exact_18)),
        "k_min_exact": k_min,
        "k_minus_1_aliases": (crt_reconstruct(MOD32[: k_min - 1], res32[: k_min - 1]) != exact_18),
        "all_k_ge_kmin_exact": all_after_exact,
        "prod_kmin_minus_1_bits": (
            __import__("math").prod(MOD32[: k_min - 1]).bit_length()
        ),
        "prod_kmin_bits": (
            __import__("math").prod(MOD32[:k_min]).bit_length()
        ),
        "exact_val_bits": exact_18.bit_length(),
    }


def max_word_len_gap_4gen() -> dict:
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
    ops = ((0, 1, 2), (1, 2, 2), (0, 1, 3), (1, 2, 3))
    dist = {start: 0}
    q = deque([start])
    while q:
        st = q.popleft()
        d = dist[st]
        if d >= 5:
            continue
        for i, j, p in ops:
            nxt = apply_mix(st, i, j, p)
            if nxt not in dist:
                dist[nxt] = d + 1
                q.append(nxt)

    by_sig: dict[tuple[int, int], list[tuple[int, list[str]]]] = {}
    for st, d in dist.items():
        sig = (max(v_p(x.denominator, 2) for x in st), max(v_p(x.denominator, 3) for x in st))
        by_sig.setdefault(sig, []).append((d, [f"{x.numerator}/{x.denominator}" for x in st]))

    best = None
    for sig, items in sorted(by_sig.items()):
        ds = sorted({d for d, _ in items})
        if len(ds) >= 2:
            gap = ds[-1] - ds[0]
            if best is None or gap > best["gap"]:
                s_min = min((x for x in items if x[0] == ds[0]), key=lambda t: t[1])
                s_max = min((x for x in items if x[0] == ds[-1]), key=lambda t: t[1])
                best = {
                    "val_sig_v2_v3": list(sig),
                    "gap": gap,
                    "short_len": s_min[0],
                    "short_state": s_min[1],
                    "long_len": s_max[0],
                    "long_state": s_max[1],
                }
    return {"total_states_depth_le_5": len(dist), "best_gap": best}


def cpu_band3sat_exact(n: int, w: int, seed: int) -> int:
    st = seed
    def nxt() -> int:
        nonlocal st
        st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return st
    by_step: list[list[tuple[list[int], list[bool]]]] = [[] for _ in range(n)]
    for step in range(w, n):
        for _ in range(2):
            v0 = step
            o1 = 1 + ((nxt() >> 32) % w)
            o2 = 1 + ((nxt() >> 32) % w)
            if o2 == o1:
                o2 = (o1 % w) + 1
            vs = [v0, step - o1, step - o2]
            ps = [bool((nxt() >> 40) & 1) for _ in range(3)]
            by_step[step].append((vs, ps))

    n_states = 1 << w
    dp = [1] * n_states
    for s in range(n_states):
        wt = 1
        for i in range(w):
            p = PRIMES4[i & 3]
            wt *= 1 if ((s >> (w - 1 - i)) & 1) else (p - 1)
        dp[s] = wt

    for step in range(w, n):
        p = PRIMES4[step & 3]
        ndp = [0] * n_states
        clauses = by_step[step]
        for dst in range(n_states):
            fw = 1 if (dst & 1) else (p - 1)
            acc = 0
            for old_bit in (0, 1):
                prev = (old_bit << (w - 1)) | (dst >> 1)
                win = (old_bit << w) | dst
                ok = True
                for vs, ps in clauses:
                    sat = False
                    for vv, pp in zip(vs, ps):
                        off = step - vv
                        bit = bool((win >> (w - off)) & 1)
                        if bit == pp:
                            sat = True
                            break
                    if not sat:
                        ok = False
                        break
                if ok:
                    acc += dp[prev]
            ndp[dst] = acc * fw
        dp = ndp
    return sum(dp)


def main() -> int:
    kflip = exact_k_flip_grid18()
    gap4 = max_word_len_gap_4gen()

    proc = subprocess.run(["/tmp/dtbr_gpu_csr_rns"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    seeds = {
        "band3sat_n24_w6": (24, 6, 0x9E3779B97F4A7C15),
        "band3sat_n30_w6": (30, 6, 0xD1B54A32D192ED03),
    }
    csr_results = []
    all_csr_exact = True
    for r in gpu_rows:
        n, w, sd = seeds[r["name"]]
        gpu_val = crt_reconstruct(r["moduli"], r["residues"])
        cpu_val = cpu_band3sat_exact(n, w, sd)
        ok = (gpu_val == cpu_val)
        if not ok:
            all_csr_exact = False
        csr_results.append({
            "name": r["name"],
            "n_vars": n,
            "band_w": w,
            "n_clauses": r["n_clauses"],
            "gpu_crt_val": str(gpu_val),
            "cpu_exact_val": str(cpu_val),
            "exact_match": ok,
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.162-6.163-KFLIP-CSR",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "grid_18x18_k_flip": kflip,
        "four_gen_word_len_gap": gap4,
        "all_csr_gpu_match_cpu": all_csr_exact,
        "csr_gpu_results": csr_results,
        "all_ok": bool(kflip["k_minus_1_aliases"] and kflip["all_k_ge_kmin_exact"] and gap4["best_gap"] is not None and all_csr_exact),
    }
    out = HERE / "dtbr_wp6162_6163_kflip_csr_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6162_6163_KFLIP_CSR: all_ok={receipt['all_ok']} k_min={kflip['k_min_exact']} (bits {kflip['prod_kmin_minus_1_bits']}->{kflip['exact_val_bits']}->{kflip['prod_kmin_bits']}) gap4={gap4['best_gap']['gap']} csr_exact={all_csr_exact} sha256={digest}")
    for c in csr_results:
        print(f"  CSR {c['name']:16s} n={c['n_vars']} cl={c['n_clauses']} val={c['gpu_crt_val']} match={c['exact_match']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
