#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.181-6.182) — External DIMACS Suite, Malformed Control & Auto-Ordered GPU TM.

Pure Python stdlib ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Tests:
  1. Malformed/truncated DIMACS negative control on BOTH GPU executables (rc != 0!).
  2. Deterministic SATLIB-ratio uf20 (n=20, m=91) on /tmp/dtbr_gpu_dimacs_rns vs CPU brute force!
  3. Auto-ordered sparse-CSR 16-prime GPU transfer-matrix solver (/tmp/dtbr_gpu_dimacs_auto_tm) on:
       - php_3_2_unsat.cnf (exact 0 across all 16 primes!)
       - chain_10.cnf      (exact 121,440 matching WP 6.180!)
       - shuffled_chain_n64.cnf (n=64, 2^64 assignments, coprime-shuffled variable labels!)
"""

from __future__ import annotations

import hashlib
import json
import math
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


def make_uf20_clauses(n: int = 20, m: int = 91) -> list[list[int]]:
    st = 0x9E3779B97F4A7C15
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
    # Exact DP along the true chain order 0..n-1 with permuted prime weights PRIMES4[perm[i] & 3]
    p0 = PRIMES4[perm[0] & 3]
    dp0, dp1 = p0 - 1, 1
    for i in range(1, n):
        p = PRIMES4[perm[i] & 3]
        dp0, dp1 = (dp0 + dp1) * (p - 1), dp0
    return dp0 + dp1


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        bad = d / "bad_missing_header.cnf"
        bad.write_text("c malformed file missing p cnf header\n1 2 0\n", encoding="utf-8")
        r_bad1 = subprocess.run(["/tmp/dtbr_gpu_dimacs_rns", str(bad)], capture_output=True, text=True)
        r_bad2 = subprocess.run(["/tmp/dtbr_gpu_dimacs_auto_tm", str(bad)], capture_output=True, text=True)
        bad_rejected = (r_bad1.returncode != 0 and r_bad2.returncode != 0)

        # 1. uf20 (n=20, m=91) exact brute-force vs GPU 8-prime RNS
        uf20_cls = make_uf20_clauses(20, 91)
        uf20_p = d / "uf20_det.cnf"
        write_dimacs(uf20_p, 20, uf20_cls, "Deterministic SATLIB-ratio uf20 (n=20, m=91)")
        out_uf = subprocess.check_output(["/tmp/dtbr_gpu_dimacs_rns", str(uf20_p)], text=True)
        row_uf = json.loads(out_uf.strip())
        gpu_uf = crt(row_uf["moduli"], row_uf["residues"])
        cpu_uf = cpu_brute_wmc(20, uf20_cls)
        uf_ok = (gpu_uf == cpu_uf)

        # 2. Auto-ordered DIMACS sparse-CSR 16-prime GPU TM on PHP(3,2), chain_10, shuffled_chain_64
        php_cls = [[1, 2], [3, 4], [5, 6], [-1, -3], [-1, -5], [-3, -5], [-2, -4], [-2, -6], [-4, -6]]
        php_p = d / "php_3_2_unsat.cnf"
        write_dimacs(php_p, 6, php_cls, "PHP(3,2) UNSAT")
        ch10_cls = [[-(i + 1), -(i + 2)] for i in range(9)]
        ch10_p = d / "chain_10.cnf"
        write_dimacs(ch10_p, 10, ch10_cls, "chain_10 independent set")

        n64 = 64
        perm = [((17 * i + 5) % n64) for i in range(n64)]
        assert len(set(perm)) == n64
        ch64_cls = [[-(perm[i] + 1), -(perm[i + 1] + 1)] for i in range(n64 - 1)]
        ch64_p = d / "shuffled_chain_n64.cnf"
        write_dimacs(ch64_p, n64, ch64_cls, "coprime-shuffled 64-var independent-set chain (2^64)")

        r_php = json.loads(subprocess.check_output(["/tmp/dtbr_gpu_dimacs_auto_tm", str(php_p)], text=True).strip())
        r_c10 = json.loads(subprocess.check_output(["/tmp/dtbr_gpu_dimacs_auto_tm", str(ch10_p)], text=True).strip())
        r_c64 = json.loads(subprocess.check_output(["/tmp/dtbr_gpu_dimacs_auto_tm", str(ch64_p)], text=True).strip())

        v_php = crt(r_php["moduli"], r_php["residues"])
        v_c10 = crt(r_c10["moduli"], r_c10["residues"])
        v_c64 = crt(r_c64["moduli"], r_c64["residues"])
        cpu_c64 = cpu_chain_indep_wmc_relabelled(n64, perm)

        php_ok = (v_php == 0 and all(x == 0 for x in r_php["residues"]))
        c10_ok = (v_c10 == 121440)
        c64_ok = (v_c64 == cpu_c64)

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.181-6.182-DIMACS-AUTO-TM",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "malformed_dimacs_rejected_both": bad_rejected,
        "uf20_det": {"n_vars": 20, "n_clauses": 91, "gpu_val": str(gpu_uf), "cpu_val": str(cpu_uf), "match": uf_ok},
        "auto_tm_php_3_2": {"val": str(v_php), "auto_band_w": r_php["auto_band_w"], "exact_zero": php_ok},
        "auto_tm_chain_10": {"val": str(v_c10), "auto_band_w": r_c10["auto_band_w"], "match_121440": c10_ok},
        "auto_tm_shuffled_chain_n64": {
            "n_vars": 64,
            "auto_band_w": r_c64["auto_band_w"],
            "digits": len(str(v_c64)),
            "gpu_crt_val": str(v_c64),
            "cpu_exact_val": str(cpu_c64),
            "match": c64_ok,
        },
        "all_ok": bool(bad_rejected and uf_ok and php_ok and c10_ok and c64_ok),
    }
    out = HERE / "dtbr_wp6181_6182_dimacs_auto_tm_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6181_6182_DIMACS_AUTO_TM: all_ok={receipt['all_ok']} bad_rej={bad_rejected} uf20={uf_ok} ({gpu_uf}) php={php_ok} c10={c10_ok} c64={c64_ok} (w={r_c64['auto_band_w']}, {len(str(v_c64))} digits) sha256={digest}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
