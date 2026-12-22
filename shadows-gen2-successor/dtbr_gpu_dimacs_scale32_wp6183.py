#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.183) — Non-Vacuous uf20 SAT, Bandwidth-Overflow rc=3 & Shuffled n=128 (32-Prime GPU)."""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
PRIMES4 = (2, 3, 5, 7)


def crt(moduli: list[int], residues: list[int]) -> int:
    x, M = 0, 1
    for m, r in zip(moduli, residues):
        inv = pow(M % m, -1, m)
        x += M * (((r - x) % m) * inv % m)
        M *= m
    return x


def write_dimacs(path: pathlib.Path, n: int, clauses: list[list[int]], comment: str) -> None:
    lines = [f"c {comment}", f"p cnf {n} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(l) for l in cl) + " 0")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def make_uf20_sat(n: int = 20, m: int = 48) -> list[list[int]]:
    st = 0x517CC1B727220A95
    def nxt() -> int:
        nonlocal st
        st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return st
    cls = []
    for _ in range(m):
        vs = set()
        lits = []
        while len(vs) < 3:
            v = 1 + ((nxt() >> 32) % n)
            if v in vs:
                continue
            vs.add(v)
            lits.append(v if ((nxt() >> 40) & 1) else -v)
        cls.append(lits)
    return cls


def cpu_brute_wmc(n: int, cls: list[list[int]]) -> int:
    tot = 0
    for mask in range(1 << n):
        ok = True
        for cl in cls:
            if not any(bool((mask >> (abs(l) - 1)) & 1) == (l > 0) for l in cl):
                ok = False
                break
        if ok:
            w = 1
            for i in range(n):
                p = PRIMES4[i & 3]
                w *= 1 if ((mask >> i) & 1) else (p - 1)
            tot += w
    return tot


def cpu_chain_indep_wmc_relabelled(n: int, perm: list[int]) -> int:
    p0 = PRIMES4[perm[0] & 3]
    dp0, dp1 = p0 - 1, 1
    for i in range(1, n):
        p = PRIMES4[perm[i] & 3]
        dp0, dp1 = (dp0 + dp1) * (p - 1), dp0
    return dp0 + dp1


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)

        # 1. Non-vacuous uf20 (m=48, val > 0!)
        uf_cls = make_uf20_sat(20, 48)
        uf_p = d / "uf20_sat_m48.cnf"
        write_dimacs(uf_p, 20, uf_cls, "Satisfiable uf20 (n=20, m=48)")
        r_uf = json.loads(subprocess.check_output(["/tmp/dtbr_gpu_dimacs_rns", str(uf_p)], text=True).strip())
        gpu_uf = crt(r_uf["moduli"], r_uf["residues"])
        cpu_uf = cpu_brute_wmc(20, uf_cls)
        uf_ok = (gpu_uf > 0 and gpu_uf == cpu_uf)

        # 2. Bandwidth-overflow control (K_16 clique -> auto_band_w = 15 > 12 -> rc = 3!)
        k16_cls = [[i + 1, j + 1] for i in range(16) for j in range(i + 1, 16)]
        k16_p = d / "k16_overflow.cnf"
        write_dimacs(k16_p, 16, k16_cls, "K_16 clique forcing auto_band_w > 12")
        r_ov = subprocess.run(["/tmp/dtbr_gpu_dimacs_auto_tm32", str(k16_p)], capture_output=True, text=True)
        ov_ok = (r_ov.returncode == 3 and "BANDWIDTH_TOO_WIDE" in (r_ov.stdout + r_ov.stderr))

        # 3. Shuffled n=128 independent-set chain (2^128 assignments, 32 primes ~992 bits!)
        n128 = 128
        perm = [((37 * i + 11) % n128) for i in range(n128)]
        assert len(set(perm)) == n128
        ch128_cls = [[-(perm[i] + 1), -(perm[i + 1] + 1)] for i in range(n128 - 1)]
        ch128_p = d / "shuffled_chain_n128.cnf"
        write_dimacs(ch128_p, n128, ch128_cls, "coprime-shuffled 128-var chain (2^128)")
        r_128 = json.loads(subprocess.check_output(["/tmp/dtbr_gpu_dimacs_auto_tm32", str(ch128_p)], text=True).strip())
        gpu_128 = crt(r_128["moduli"], r_128["residues"])
        cpu_128 = cpu_chain_indep_wmc_relabelled(n128, perm)
        c128_ok = (gpu_128 == cpu_128)

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.183-RNS32-DIMACS-128",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "uf20_sat_nonvacuous": {"n_vars": 20, "n_clauses": 48, "gpu_val": str(gpu_uf), "cpu_val": str(cpu_uf), "gt_zero": gpu_uf > 0, "match": uf_ok},
        "bandwidth_overflow_rc3": {"rc": r_ov.returncode, "rejected_rc3": ov_ok},
        "shuffled_chain_n128_rns32": {
            "n_vars": 128,
            "auto_band_w": r_128["auto_band_w"],
            "digits": len(str(gpu_128)),
            "gpu_crt_val": str(gpu_128),
            "cpu_exact_val": str(cpu_128),
            "match": c128_ok,
        },
        "all_ok": bool(uf_ok and ov_ok and c128_ok),
    }
    out = HERE / "dtbr_wp6183_rns32_dimacs_128_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6183_RNS32_DIMACS_128: all_ok={receipt['all_ok']} uf20_sat={uf_ok} ({gpu_uf}) ov_rc3={ov_ok} n128={c128_ok} (w={r_128['auto_band_w']}, {len(str(gpu_128))} digits) sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
