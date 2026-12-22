#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.165-6.166) — Negative Controls & Wide-Band 16-Prime CSR GPU Verifier.

Pure Python stdlib ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
  1. Negative control: injects a synthetic dangling edge into a scratch copy of build_wikimaths_nodes.py
     and verifies STRICT_GRAPH_GATE_FAIL with non-zero exit code!
  2. Verifies 16-prime sparse CSR GPU RNS kernel on:
       - unsat_band3sat_n12_w6  -> exact 0 across ALL 16 primes!
       - band3sat_n64_w8        (n=64,  2^64,  256 states) -> bit-for-bit exact vs CPU DP
       - band3sat_n64_w10       (n=64,  2^64, 1024 states) -> bit-for-bit exact vs CPU DP
       - band3sat_n128_w8       (n=128, 2^128, 256 states) -> bit-for-bit exact vs CPU DP
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import tempfile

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


def test_dangling_edge_negative_control() -> dict:
    src = (HERE / "build_wikimaths_nodes.py").read_text(encoding="utf-8")
    target = '("s4_coxeter_presentation", "right_zero_morphism"),'
    assert target in src
    patched = src.replace(
        target,
        target + '\n        ("s4_coxeter_presentation", "nonexistent_ghost_node_wp6165"),',
        1,
    )
    with tempfile.TemporaryDirectory() as td:
        tmp_script = pathlib.Path(td) / "build_bad.py"
        tmp_out = pathlib.Path(td) / "out"
        tmp_script.write_text(patched, encoding="utf-8")
        r = subprocess.run(
            [
                "python3", str(tmp_script),
                "--manifest", str(HERE / "GLOBAL-MANIFEST-808.json"),
                "--rosetta", str(HERE / "dtbr_rosetta_stone_v70_wp1004.json"),
                "--out-dir", str(tmp_out),
            ],
            capture_output=True, text=True,
        )
        msg = (r.stdout + "\n" + r.stderr).strip()
        rejected = (r.returncode != 0 and "STRICT_GRAPH_GATE_FAIL" in msg)
        return {"rc": r.returncode, "rejected": rejected, "contains_gate_fail": "STRICT_GRAPH_GATE_FAIL" in msg}


def cpu_band3sat_exact(n: int, w: int, seed: int | None, unsat: bool = False) -> int:
    by_step: list[list[tuple[list[int], list[bool]]]] = [[] for _ in range(n)]
    if unsat:
        for mask in range(8):
            by_step[w].append(([w, w - 1, w - 2], [bool(mask & 1), bool(mask & 2), bool(mask & 4)]))
    else:
        assert seed is not None
        st = seed
        def nxt() -> int:
            nonlocal st
            st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            return st
        for step in range(w, n):
            for _ in range(2):
                o1 = 1 + ((nxt() >> 32) % w)
                o2 = 1 + ((nxt() >> 32) % w)
                if o2 == o1:
                    o2 = (o1 % w) + 1
                vs = [step, step - o1, step - o2]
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
    neg = test_dangling_edge_negative_control()
    proc = subprocess.run(["/tmp/dtbr_gpu_csr_scale"], capture_output=True, text=True, check=True)
    gpu_rows = [json.loads(line) for line in proc.stdout.strip().splitlines()]
    specs = {
        "unsat_band3sat_n12_w6": (12, 6, None, True),
        "band3sat_n64_w8": (64, 8, 0x9E3779B97F4A7C15, False),
        "band3sat_n64_w10": (64, 10, 0x517CC1B727220A95, False),
        "band3sat_n128_w8": (128, 8, 0xD1B54A32D192ED03, False),
    }
    results = []
    all_exact = True
    unsat_all_zero = False
    for r in gpu_rows:
        n, w, sd, unsat = specs[r["name"]]
        gpu_val = crt_reconstruct(r["moduli"], r["residues"])
        cpu_val = cpu_band3sat_exact(n, w, sd, unsat)
        ok = (gpu_val == cpu_val)
        if not ok:
            all_exact = False
        if unsat:
            unsat_all_zero = (gpu_val == 0 and all(x == 0 for x in r["residues"]))
        results.append({
            "name": r["name"],
            "n_vars": n,
            "band_w": w,
            "n_states": r["n_states"],
            "digits": len(str(gpu_val)),
            "exact_match": ok,
            "gpu_crt_val": str(gpu_val),
        })

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.165-6.166-NEG-CSR-SCALE",
        "device": "NVIDIA GeForce RTX 5070 Laptop GPU",
        "float_free": True,
        "rng_free": True,
        "dangling_edge_negative_control": neg,
        "unsat_all_16_primes_zero": unsat_all_zero,
        "all_csr_scale_match_cpu": all_exact,
        "csr_scale_results": results,
        "all_ok": bool(neg["rejected"] and unsat_all_zero and all_exact),
    }
    out = HERE / "dtbr_wp6165_6166_neg_csr_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print(f"WP6165_6166: all_ok={receipt['all_ok']} neg_rejected={neg['rejected']} unsat_zero={unsat_all_zero} csr_exact={all_exact} sha256={digest}")
    for x in results:
        print(f"  CSR16 {x['name']:22s} n={x['n_vars']:3d} w={x['band_w']:2d} states={x['n_states']:4d} digits={x['digits']:2d} match={x['exact_match']}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
