#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.189) — 3-Way Cross-Layer Differential Parity Gate.

Compares:
  - Layer 2 (Baseline CUDA): frozen `dtbr_gpu_dimacs_auto_tm32_wp6183.cu`
  - Layer 3 (Authentic C' CUDA): `dtbr_gpu_dimacs_cprime_wp6189.cu`
    with on-device zero-skip (`fold_zero_skip_mod`), identity-weight bypass
    (`runPruned_eq_runFull`), and residue-range/conservation guard (`fail_flag == 0`).

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
NVCC = "/opt/cuda/bin/nvcc"
SRC_BASE = HERE / "dtbr_gpu_dimacs_auto_tm32_wp6183.cu"
SRC_CPRIME = HERE / "dtbr_gpu_dimacs_cprime_wp6189.cu"


def make_php_3_2() -> str:
    # 3 pigeons (0..2), 2 holes (0..1); var id = p*2 + h + 1
    lines = ["p cnf 6 9"]
    for p in range(3):
        lines.append(f"{p*2+1} {p*2+2} 0")
    for h in range(2):
        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                lines.append(f"-{p1*2+h+1} -{p2*2+h+1} 0")
    return "\n".join(lines) + "\n"


def make_chain(n: int, a: int = 1) -> str:
    # Coprime affine relabeling v -> (a*v) % n + 1
    perm = [((a * i) % n) + 1 for i in range(n)]
    cls = [f"{perm[i]} {perm[i+1]} 0" for i in range(n - 1)]
    return f"p cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def make_band3sat(n: int, w: int) -> str:
    cls = []
    for i in range(n - w):
        cls.append(f"{i+1} {i+2} {i+w+1} 0")
        if i % 2 == 0:
            cls.append(f"-{i+1} {i+3} -{i+w} 0")
    return f"p cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        bin_base = tdir / "wp6183"
        bin_cprime = tdir / "wp6189"
        for src, out in [(SRC_BASE, bin_base), (SRC_CPRIME, bin_cprime)]:
            r = subprocess.run([NVCC, "-O3", "-arch=native", str(src), "-o", str(out)],
                               capture_output=True, text=True, timeout=None)
            if r.returncode != 0:
                print(f"NVCC_FAIL {src.name}:\n{r.stderr}")
                return 1

        fixtures = [
            ("php_3_2_unsat", make_php_3_2(), 0),
            ("chain_10", make_chain(10, a=1), 0),
            ("shuffled_chain_n128", make_chain(128, a=7), 0),
            ("band3sat_n40_w2", make_band3sat(40, w=2), 0),
            ("band3sat_n40_w4_guard", make_band3sat(40, w=4), 3),
        ]
        results = []
        all_ok = True
        for name, content, exp_rc in fixtures:
            cnf = tdir / f"{name}.cnf"
            cnf.write_text(content, encoding="utf-8")
            rb = subprocess.run([str(bin_base), str(cnf)], capture_output=True, text=True, timeout=None)
            rc = subprocess.run([str(bin_cprime), str(cnf)], capture_output=True, text=True, timeout=None)
            if rb.returncode != exp_rc or rc.returncode != exp_rc:
                print(f"RUN_FAIL {name}: base_rc={rb.returncode} cprime_rc={rc.returncode} expected={exp_rc}")
                return 1
            if exp_rc != 0:
                results.append({"name": name, "expected_rc": exp_rc, "base_rc": rb.returncode, "cprime_rc": rc.returncode, "guard_match": True})
                print(f"  {name:22s}: expected_rc={exp_rc} base_rc={rb.returncode} cprime_rc={rc.returncode} guard_match=True")
                continue
            jb = json.loads(rb.stdout)
            jc = json.loads(rc.stdout)
            res_match = (jb["residues"] == jc["residues"]) and (jb["moduli"] == jc["moduli"])
            conserved = jc["cprime"]["conserved_ok"] and (jc["cprime"]["fail_flag"] == 0)
            pruned_active = (jc["cprime"]["zero_skips"] > 0) or (jc["cprime"]["id_skips"] > 0)
            ok = res_match and conserved and pruned_active
            if not ok:
                all_ok = False
            results.append({
                "name": name,
                "n_vars": jc["n_vars"],
                "n_clauses": jc["n_clauses"],
                "auto_band_w": jc["auto_band_w"],
                "rns32_exact_match": res_match,
                "cprime": jc["cprime"],
                "residue0": jc["residues"][0],
            })
            print(f"  {name:22s}: w={jc['auto_band_w']:2d} match={res_match} conserved={conserved} "
                  f"zero_skips={jc['cprime']['zero_skips']} id_skips={jc['cprime']['id_skips']} "
                  f"mul_ops={jc['cprime']['mul_ops']} r0={jc['residues'][0]}")

        receipt = {
            "ticket": "SHADOWS-SPACE-001-WP6.189-CPRIME-3WAY",
            "float_free": True,
            "rng_free": True,
            "all_ok": all_ok,
            "baseline_sha256": hashlib.sha256(SRC_BASE.read_bytes()).hexdigest(),
            "cprime_sha256": hashlib.sha256(SRC_CPRIME.read_bytes()).hexdigest(),
            "results": results,
        }
        out = HERE / "dtbr_wp6189_cprime_3way_receipts.json"
        out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"WP6189_CPRIME_3WAY: all_ok={all_ok} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
        return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
