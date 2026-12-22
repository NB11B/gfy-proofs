#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.190) — Fail-Closed Negative Controls for C' GPU & Autopilot.

1. Corrupt-residue GPU control: injects `h_init[0] = mod` into a scratch copy of
   `dtbr_gpu_dimacs_cprime_wp6189.cu` and verifies `rc == 4`, `fail_flag != 0`, `conserved_ok == False`.
2. Poisoned-candidate autopilot control: feeds `sorry`, custom `axiom`, and weakened-claim
   Lean files through `dtbr_cprime_autopilot.check_axioms` and verifies 3/3 are quarantined.

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
Leaves `GLOBAL-MANIFEST-948.json` and all locked files completely untouched.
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
SRC_CPRIME = HERE / "dtbr_gpu_dimacs_cprime_wp6189.cu"
OLEAN = "/tmp/dtbr_spine_olean"


def test_gpu_corrupt_residue(tdir: pathlib.Path) -> dict:
    src = SRC_CPRIME.read_text(encoding="utf-8")
    target = "CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));"
    assert target in src, "Expected cudaMemcpy injection point not found"
    poisoned = src.replace(
        target,
        "h_init[0] = mod; // WP 6.190 synthetic corrupt residue (>= mod)\n        " + target,
        1,
    )
    cu_bad = tdir / "wp6189_corrupt.cu"
    bin_bad = tdir / "wp6189_corrupt"
    cu_bad.write_text(poisoned, encoding="utf-8")
    rc_build = subprocess.run([NVCC, "-O3", "-arch=native", str(cu_bad), "-o", str(bin_bad)],
                              capture_output=True, text=True, timeout=None)
    assert rc_build.returncode == 0, f"NVCC failed:\n{rc_build.stderr}"

    # Minimal 10-var chain CNF
    cls = [f"{i+1} {i+2} 0" for i in range(9)]
    cnf = tdir / "chain_10.cnf"
    cnf.write_text(f"p cnf 10 {len(cls)}\n" + "\n".join(cls) + "\n", encoding="utf-8")
    r = subprocess.run([str(bin_bad), str(cnf)], capture_output=True, text=True, timeout=None)
    j = json.loads(r.stdout)
    ok = (r.returncode == 4) and (j["cprime"]["fail_flag"] != 0) and (j["cprime"]["conserved_ok"] is False)
    print(f"  gpu_corrupt_residue   : rc={r.returncode} fail_flag={j['cprime']['fail_flag']} conserved_ok={j['cprime']['conserved_ok']} rejected={ok}")
    return {
        "name": "gpu_corrupt_residue_ge_mod",
        "rc": r.returncode,
        "fail_flag": j["cprime"]["fail_flag"],
        "conserved_ok": j["cprime"]["conserved_ok"],
        "rejected": ok,
    }


def test_autopilot_poisoned_candidates(tdir: pathlib.Path) -> list[dict]:
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    cases = [
        ("poison_sorry", "theorem bad : True := by sorry\n", ["bad"]),
        ("poison_custom_axiom", "axiom fake_oracle : False\ntheorem bad : False := fake_oracle\n", ["bad"]),
        (
            "poison_weakened_claim",
            "import AdapterChebyshevList\n"
            "open AdapterChebyshev AdapterChebyshevList\n"
            "theorem bad :\n"
            "    let xs : List (Int × Int) := [(0, -2), (1, -2)]\n"
            "    sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤\n"
            "    chebRhsList (expNumList xs) (omegaList xs) xs := by decide\n",
            ["bad"],
        ),
    ]
    out = []
    for name, code, thms in cases:
        f = tdir / f"{name}.lean"
        f.write_text(code, encoding="utf-8")
        res = ap.check_axioms(f, thms, env)
        rej = not res["ok"]
        print(f"  {name:22s}: ok={res['ok']} rc={res['rc']} quarantined={rej}")
        out.append({"name": name, "axioms_ok": res["ok"], "lean_rc": res["rc"], "quarantined": rej})
    return out


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)
        gpu_res = test_gpu_corrupt_residue(tdir)
        lean_res = test_autopilot_poisoned_candidates(tdir)

    all_ok = gpu_res["rejected"] and all(x["quarantined"] for x in lean_res)
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.190-CPRIME-NEG-CONTROLS",
        "float_free": True,
        "rng_free": True,
        "all_rejected": all_ok,
        "gpu_control": gpu_res,
        "autopilot_controls": lean_res,
    }
    out = HERE / "dtbr_wp6190_cprime_neg_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6190_NEG_CONTROLS: all_rejected={all_ok} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
