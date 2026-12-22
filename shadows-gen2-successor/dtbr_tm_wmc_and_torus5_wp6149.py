#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.149) — Exact Transfer-Matrix WMC (grid_6x6, torus_5x5) & C5xC5 Tie-Break Check.

Pure Python stdlib ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
1. Exact row-by-row transfer-matrix WMC for grid_4x4, torus_4x4, grid_4x5 (cross-checked against
   previously locked GPU RNS values 20992, 20992, 112896!), plus exact torus_5x5 (2^25) and grid_6x6 (2^36)
   verified via 6-prime CRT reconstruction!
2. Tests greedy min_cut_width on torus_5x5 (C5 x C5) under 4 distinct tie-breaking rules
   (asc, desc, even-first, odd-first) to probe whether mcw=9 is a tie-break-invariant fixed point!
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
PRIMES4 = (2, 3, 5, 7)
MODULI6 = (2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549)


def crt_reconstruct(moduli: tuple[int, ...], residues: list[int]) -> int:
    x = 0
    m_prod = 1
    for m, r in zip(moduli, residues):
        inv = pow(m_prod % m, -1, m)
        t = ((r - x) % m) * inv % m
        x += m_prod * t
        m_prod *= m
    return x


def exact_tm_grid_wmc(rows: int, cols: int, torus: bool = False, mod: int | None = None) -> int:
    """Exact integer-scaled WMC(F) * prod p_i via row-by-row transfer matrix.
    Horizontal edges: (x_u OR x_v) AND (!x_u OR !x_v)  => x_u != x_v (proper 2-coloring per row!)
    Vertical edges:   (x_u OR !x_v)                    => !(x_u == 0 and x_v == 1)
    """
    n = rows * cols
    primes = [PRIMES4[i % 4] for i in range(n)]
    pos_w = [1 for _ in range(n)]
    neg_w = [primes[i] - 1 for i in range(n)]

    # Valid row bitmasks (adjacent columns must differ; if torus, col cols-1 != col 0)
    valid_rows = []
    for mask in range(1 << cols):
        ok = True
        for c in range(cols - 1):
            if ((mask >> c) & 1) == ((mask >> (c + 1)) & 1):
                ok = False
                break
        if ok and torus and (mask & 1) == ((mask >> (cols - 1)) & 1):
            ok = False
        if ok:
            valid_rows.append(mask)

    def row_weight(r: int, mask: int) -> int:
        w = 1
        for c in range(cols):
            idx = r * cols + c
            f = pos_w[idx] if ((mask >> c) & 1) else neg_w[idx]
            w = (w * f) % mod if mod is not None else (w * f)
        return w

    def vert_ok(m_prev: int, m_curr: int) -> bool:
        for c in range(cols):
            if ((m_prev >> c) & 1) == 0 and ((m_curr >> c) & 1) == 1:
                return False
        return True

    if not torus:
        dp = {m: row_weight(0, m) for m in valid_rows}
        for r in range(1, rows):
            ndp: dict[int, int] = {}
            for mc in valid_rows:
                rw = row_weight(r, mc)
                s = 0
                for mp, val in dp.items():
                    if vert_ok(mp, mc):
                        s += val
                        if mod is not None:
                            s %= mod
                if s:
                    ndp[mc] = (s * rw) % mod if mod is not None else (s * rw)
            dp = ndp
        total = sum(dp.values())
        return total % mod if mod is not None else total
    else:
        total = 0
        for m0 in valid_rows:
            dp = {m0: row_weight(0, m0)}
            for r in range(1, rows):
                ndp = {}
                for mc in valid_rows:
                    rw = row_weight(r, mc)
                    s = 0
                    for mp, val in dp.items():
                        if vert_ok(mp, mc):
                            s += val
                            if mod is not None:
                                s %= mod
                    if s:
                        ndp[mc] = (s * rw) % mod if mod is not None else (s * rw)
                dp = ndp
            for ml, val in dp.items():
                if vert_ok(ml, m0):
                    total += val
                    if mod is not None:
                        total %= mod
        return total


def torus5_tiebreak_check() -> dict:
    n = 25
    adj: list[set[int]] = [set() for _ in range(n)]
    for r in range(5):
        for c in range(5):
            u = r * 5 + c
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                v = ((r + dr) % 5) * 5 + ((c + dc) % 5)
                adj[u].add(v)

    tie_rules = {
        "asc": lambda v: v,
        "desc": lambda v: -v,
        "even_first": lambda v: (v % 2, v),
        "odd_first": lambda v: (1 - (v % 2), v),
    }
    res = {}
    for name, keyfn in tie_rules.items():
        chosen: set[int] = set()
        rem = set(range(n))
        mx = 0
        while rem:
            best_v = min(
                sorted(rem),
                key=lambda v: (
                    sum(1 for u in (chosen | {v}) if any(w not in (chosen | {v}) for w in adj[u])),
                    len(adj[v] & rem),
                    keyfn(v),
                ),
            )
            chosen.add(best_v)
            rem.remove(best_v)
            f = sum(1 for u in chosen if any(w not in chosen for w in adj[u]))
            if f > mx:
                mx = f
        res[name] = mx
    return res


def main() -> int:
    # 1. 128-bit GPU sweep
    proc = subprocess.run(["/tmp/dtbr_gpu_u128_sweep"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    all_1536_wins = all(r["mcw_strict_wins"] == r["trials"] for r in gpu_rows)

    # 2. Exact transfer-matrix WMC & 6-prime CRT cross-checks
    g44 = exact_tm_grid_wmc(4, 4, False)
    t44 = exact_tm_grid_wmc(4, 4, True)
    g45 = exact_tm_grid_wmc(4, 5, False)
    prior_match = (g44 == 20992 and t44 == 20992 and g45 == 112896)

    t55_exact = exact_tm_grid_wmc(5, 5, True)
    t55_res = [exact_tm_grid_wmc(5, 5, True, m) for m in MODULI6]
    t55_crt = crt_reconstruct(MODULI6, t55_res)

    g66_exact = exact_tm_grid_wmc(6, 6, False)
    g66_res = [exact_tm_grid_wmc(6, 6, False, m) for m in MODULI6]
    g66_crt = crt_reconstruct(MODULI6, g66_res)

    # 3. Torus 5x5 tie-break invariance
    tb = torus5_tiebreak_check()
    all_tb_9 = all(v == 9 for v in tb.values())

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.148-6.149-U128-TM",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "u128_gpu_total_trials": sum(r["trials"] for r in gpu_rows),
        "all_u128_mcw_strict_wins": all_1536_wins,
        "u128_gpu_results": gpu_rows,
        "tm_prior_parity_ok": prior_match,
        "tm_wmc_exact": {
            "grid_4x4": str(g44),
            "torus_4x4": str(t44),
            "grid_4x5": str(g45),
            "torus_5x5": str(t55_exact),
            "torus_5x5_crt_match": (t55_crt == t55_exact),
            "grid_6x6": str(g66_exact),
            "grid_6x6_crt_match": (g66_crt == g66_exact),
        },
        "torus_5x5_tiebreak_mcw": tb,
        "torus_5x5_all_tiebreaks_eq_9": all_tb_9,
        "all_ok": bool(all_1536_wins and prior_match and t55_crt == t55_exact and g66_crt == g66_exact and all_tb_9),
    }
    out = HERE / "dtbr_wp6148_6149_u128_tm_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6148_6149_U128_TM: all_ok={receipt['all_ok']} u128_trials={receipt['u128_gpu_total_trials']} wins={all_1536_wins} prior_match={prior_match} tb9={all_tb_9} sha256={digest}")
    for r in gpu_rows:
        print(f"  {r['name']:10s} n={r['n_vars']:3d} mcw=[{r['mcw_min']},{r['mcw_max']}] mcw_sum={r['mcw_sum']} nat_sum={r['nat_sum']} wins={r['mcw_strict_wins']}/{r['trials']}")
    print(f"  TM torus_5x5={t55_exact} (crt_match={t55_crt == t55_exact}) grid_6x6={g66_exact} (crt_match={g66_crt == g66_exact})")
    print(f"  torus_5x5 tiebreaks: {tb}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
