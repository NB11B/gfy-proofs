#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.191) — Remaining `fail_flag` Branches & 1-Hop `.olean` Taint Control.

Tests:
  1. `gpu_corrupt_factor_w_ge_mod`: injects `h_fw[0] = mod` into a scratch copy of
     `dtbr_gpu_dimacs_cprime_wp6189.cu` -> expects `rc == 4`, `fail_flag & 2 != 0`, `conserved_ok == False`.
  2. `gpu_nonconserving_out_guard`: injects a synthetic `fail_flag=4` trip on the output
     conservation guard -> expects `rc == 4`, `fail_flag & 4 != 0`, `conserved_ok == False`.
  3. `lean_1hop_olean_taint`: compiles `TaintBase.olean` with a hidden custom `axiom`,
     then imports it into `TaintConsumer.lean` and runs `dtbr_cprime_autopilot.check_axioms`
     -> expects `ok == False` (`quarantined == True`).

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
Leaves `GLOBAL-MANIFEST-962.json` and all locked files completely untouched.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import dtbr_cprime_autopilot as ap  # noqa: E402

NVCC = "/opt/cuda/bin/nvcc"
LEAN = "/home/nb11bdev/.elan/bin/lean"
SRC_CPRIME = HERE / "dtbr_gpu_dimacs_cprime_wp6189.cu"


def run_gpu_variant(tdir: pathlib.Path, name: str, old: str, new: str, bit: int) -> dict:
    src = SRC_CPRIME.read_text(encoding="utf-8")
    assert old in src, f"Injection point missing for {name}"
    cu = tdir / f"{name}.cu"
    exe = tdir / name
    cu.write_text(src.replace(old, new, 1), encoding="utf-8")
    rb = subprocess.run([NVCC, "-O3", "-arch=native", str(cu), "-o", str(exe)],
                        capture_output=True, text=True, timeout=None)
    assert rb.returncode == 0, f"NVCC failed for {name}:\n{rb.stderr}"
    cls = [f"{i+1} {i+2} 0" for i in range(9)]
    cnf = tdir / "chain_10.cnf"
    cnf.write_text(f"p cnf 10 {len(cls)}\n" + "\n".join(cls) + "\n", encoding="utf-8")
    r = subprocess.run([str(exe), str(cnf)], capture_output=True, text=True, timeout=None)
    j = json.loads(r.stdout)
    ff = j["cprime"]["fail_flag"]
    ok = (r.returncode == 4) and ((ff & bit) != 0) and (j["cprime"]["conserved_ok"] is False)
    print(f"  {name:30s}: rc={r.returncode} fail_flag={ff} bit={bit} rejected={ok}")
    return {"name": name, "rc": r.returncode, "fail_flag": ff, "expected_bit": bit,
            "conserved_ok": j["cprime"]["conserved_ok"], "rejected": ok}


def run_1hop_taint(tdir: pathlib.Path) -> dict:
    base_lean = tdir / "TaintBase.lean"
    base_olean = tdir / "TaintBase.olean"
    base_lean.write_text(
        "axiom hidden_oracle : False\n"
        "theorem hidden_lemma : False := hidden_oracle\n",
        encoding="utf-8",
    )
    rb = subprocess.run([LEAN, str(base_lean), "-o", str(base_olean)],
                        cwd=str(tdir), capture_output=True, text=True, timeout=None)
    assert rb.returncode == 0, f"TaintBase compile failed:\n{rb.stderr}"

    cons_lean = tdir / "TaintConsumer.lean"
    cons_lean.write_text(
        "import TaintBase\n"
        "theorem consumer_bad : False := hidden_lemma\n",
        encoding="utf-8",
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{tdir}:/tmp/dtbr_spine_olean"
    res = ap.check_axioms(cons_lean, ["consumer_bad"], env)
    rej = not res["ok"]
    print(f"  {'lean_1hop_olean_taint':30s}: ok={res['ok']} rc={res['rc']} quarantined={rej}")
    return {"name": "lean_1hop_olean_taint", "axioms_ok": res["ok"], "lean_rc": res["rc"], "quarantined": rej}


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        g2 = run_gpu_variant(
            tdir,
            "gpu_corrupt_factor_w_ge_mod",
            "CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
            "h_fw[0] = mod;\n            CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
            2,
        )
        g4 = run_gpu_variant(
            tdir,
            "gpu_nonconserving_out_guard",
            "if (out >= mod) {",
            "if (out == out) { // synthetic non-conserving residue guard trip",
            4,
        )
        t1 = run_1hop_taint(tdir)

    all_ok = g2["rejected"] and g4["rejected"] and t1["quarantined"]
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.191-EXT-NEG-CONTROLS",
        "float_free": True,
        "rng_free": True,
        "all_rejected": all_ok,
        "gpu_controls": [g2, g4],
        "taint_control": t1,
    }
    out = HERE / "dtbr_wp6191_ext_neg_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6191_EXT_NEG: all_rejected={all_ok} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
