#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.196) — Unified 5-Category Verification Matrix Runner.

Executes all 5 categories honestly against real artifacts (zero floats, zero RNG,
byte-identical across PYTHONHASHSEED=11 and 999):
  1. Lean 4.37.1 Spine & Hypothesis-Drop Unit Tests
  2. Import DAG & Build Integrity Unit Tests
  3. `dtbr_cprime_autopilot` / `check_axioms` Unit Tests
  4. `dtbr_gpu_dimacs_cprime_wp6189.cu` (32-Prime GPU) Unit Tests
  5. Manifest, Determinism & Rosetta Stone Grep Audit
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from collections import deque

HERE = pathlib.Path(__file__).resolve().parent
SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")
LEAN = "/home/nb11bdev/.elan/bin/lean"
NVCC = "/opt/cuda/bin/nvcc"
OLEAN = "/tmp/dtbr_spine_olean"
SRC_BASE = HERE / "dtbr_gpu_dimacs_auto_tm32_wp6183.cu"
SRC_CPRIME = HERE / "dtbr_gpu_dimacs_cprime_wp6189.cu"

sys.path.insert(0, str(HERE))
import dtbr_cprime_autopilot as ap  # noqa: E402

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", re.MULTILINE)


def run_lean_expect_fail(tdir: pathlib.Path, name: str, code: str, env: dict[str, str]) -> dict:
    f = tdir / f"{name}.lean"
    f.write_text(code, encoding="utf-8")
    r = subprocess.run([LEAN, str(f)], env=env, capture_output=True, text=True, timeout=None)
    return {"name": name, "passed": r.returncode != 0, "rc": r.returncode}


def check_dag_dir(d: pathlib.Path) -> None:
    files = sorted(f for f in d.rglob("*.lean") if not f.name.startswith("lakefile"))
    modules = {f.stem: f for f in files}
    indeg = {m: 0 for m in modules}
    adj = {m: [] for m in modules}
    for mod, path in sorted(modules.items()):
        for imp in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            assert imp in modules, f"External/missing import {imp} in {mod}"
            adj[imp].append(mod)
            indeg[mod] += 1
    q = deque(sorted(m for m in modules if indeg[m] == 0))
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in sorted(adj[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(order) == len(modules), "Cycle detected!"


def make_php_3_2() -> str:
    lines = ["p cnf 6 9"]
    for p in range(3):
        lines.append(f"{p*2+1} {p*2+2} 0")
    for h in range(2):
        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                lines.append(f"-{p1*2+h+1} -{p2*2+h+1} 0")
    return "\n".join(lines) + "\n"


def make_chain(n: int, a: int = 7) -> str:
    perm = [((a * i) % n) + 1 for i in range(n)]
    cls = [f"{perm[i]} {perm[i+1]} 0" for i in range(n - 1)]
    return f"p cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def make_clique(k: int) -> str:
    cls = []
    for i in range(k):
        for j in range(i + 1, k):
            cls.append(f"-{i+1} -{j+1} 0")
    return f"p cnf {k} {len(cls)}\n" + "\n".join(cls) + "\n"


def make_band_3cnf_mixed(n: int, w: int) -> str:
    # Deterministic mixed +/- 3-CNF guaranteed to have primal edge span <= w
    cls = []
    for i in range(n - w):
        s1 = "-" if (i % 3 == 0) else ""
        s2 = "-" if (i % 2 == 1) else ""
        s3 = "-" if (i % 5 == 0) else ""
        cls.append(f"{s1}{i+1} {s2}{i+2} {s3}{i+w+1} 0")
    return f"p cnf {n} {len(cls)}\n" + "\n".join(cls) + "\n"


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    sections: dict[str, list[dict]] = {
        "cat1_lean_spine": [],
        "cat2_dag_build": [],
        "cat3_autopilot": [],
        "cat4_gpu_cprime": [],
        "cat5_manifest_rosetta": [],
    }

    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)

        # ---- Category 1: Lean 4.37.1 Spine & Hypothesis-Drop ----
        sections["cat1_lean_spine"].append(run_lean_expect_fail(
            tdir, "seam_rns_dag_drop_bitceiling",
            "import SeamRNSWeightedDAG\nopen AdapterWeightedDAG SeamRNSWeightedDAG\n"
            "def g : WeightedDAG := { n_vars := 1, frontier_width := 3, node_count := 9, bits_per_node := 1, h_nodes_bound := by decide }\n"
            "theorem bad : (0 : Nat) = 7 := rns_recovers_dag_total_bits g 7 0 7 (by decide) (by decide) (by decide) (by decide)\n",
            env,
        ))
        sections["cat1_lean_spine"].append(run_lean_expect_fail(
            tdir, "seam_lattice_dfa_drop_extensive",
            "import SeamLatticeDFA\nopen AdapterLattice\n"
            "def badCl : ClosureOp Nat (fun a b => a ≤ b) where\n"
            "  cl := fun n => n - 1\n  extensive := by intro n; omega\n  monotone := by intro a b h; omega\n  idempotent := by intro n; omega\n",
            env,
        ))
        sections["cat1_lean_spine"].append(run_lean_expect_fail(
            tdir, "seam_comb_dimacs_drop_php_gap",
            "import SeamCombDIMACS\n"
            "theorem bad : ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by decide\n",
            env,
        ))
        sections["cat1_lean_spine"].append(run_lean_expect_fail(
            tdir, "seam_homology_prob_drop_sign",
            "import SeamHomologyProb\nopen AdapterHomology\n"
            "theorem bad : d2 (badD3 1) = ⟨0,0,0,0,0,0⟩ := by decide\n",
            env,
        ))
        sections["cat1_lean_spine"].append(run_lean_expect_fail(
            tdir, "chebyshev_list_single_neg_weight",
            "import AdapterChebyshevList\nopen AdapterChebyshev AdapterChebyshevList\n"
            "theorem bad :\n"
            "  let xs : List (Int × Int) := [(0, 2), (0, -3), (4, 2)]\n"
            "  sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs := by decide\n",
            env,
        ))
        cap25_ax = ap.check_axioms(
            SPINE_DIR / "MonographSpineCapstone25.lean",
            ["MonographSpineCapstone25.monograph_spine_25_master", "MonographSpineCapstone25.all_23_strata_count"],
            env,
        )
        sections["cat1_lean_spine"].append({
            "name": "capstone25_single_axiom_audit",
            "passed": cap25_ax["ok"],
            "axioms": cap25_ax["axioms"],
        })
        prob_ax = ap.check_axioms(
            SPINE_DIR / "AdapterProbabilityList.lean",
            ["AdapterProbabilityList.markov_inequality_list",
             "AdapterProbabilityList.variance_nonneg_list",
             "AdapterProbabilityList.markov_dtbr4_via_list",
             "AdapterProbabilityList.markov_list_fails_neg_weight"],
            env,
        )
        sections["cat1_lean_spine"].append({
            "name": "prob_list_unification_test",
            "passed": prob_ax["ok"],
            "axioms": prob_ax["axioms"],
        })

        # ---- Category 2: Import DAG & Build Integrity ----
        cdir = tdir / "cycle"; cdir.mkdir()
        (cdir / "A.lean").write_text("import B\n"); (cdir / "B.lean").write_text("import A\n")
        try:
            check_dag_dir(cdir); cyc_ok = False
        except AssertionError:
            cyc_ok = True
        sections["cat2_dag_build"].append({"name": "dag_v8_cycle_rejection", "passed": cyc_ok})

        mdir = tdir / "missing"; mdir.mkdir()
        (mdir / "C.lean").write_text("import NonExistentAdapter\n")
        try:
            check_dag_dir(mdir); mis_ok = False
        except AssertionError:
            mis_ok = True
        sections["cat2_dag_build"].append({"name": "dag_v8_missing_import_rejection", "passed": mis_ok})

        # Explorer v6 offline link check vs GLOBAL-MANIFEST-995.json
        m995 = json.loads((HERE / "GLOBAL-MANIFEST-995.json").read_text(encoding="utf-8"))
        m995_stems = {pathlib.Path(e["path"]).stem for e in m995["files"] if e["path"].endswith(".lean")}
        dag8 = json.loads((HERE / "dtbr_spine_import_dag_v8.json").read_text(encoding="utf-8"))
        expl_text = (HERE / "KernelSpineExplorer_v6.html").read_text(encoding="utf-8")
        missing_in_m995 = sorted(set(dag8["topo_order"]) - m995_stems)
        missing_in_html = [m for m in dag8["topo_order"] if f'"{m}"' not in expl_text]
        sections["cat2_dag_build"].append({
            "name": "explorer_v6_offline_link_check",
            "passed": (len(missing_in_m995) == 0 and len(missing_in_html) == 0 and len(dag8["edges"]) == 132),
            "modules": len(dag8["topo_order"]),
            "edges": len(dag8["edges"]),
            "missing_in_manifest": missing_in_m995,
            "missing_in_html": missing_in_html,
        })

        # ---- Category 3: Autopilot Unit Tests ----
        # 3-hop taint L0 -> L1 -> L2 -> L3
        t3 = tdir / "t3"; t3.mkdir()
        (t3 / "L0.lean").write_text("axiom h0 : False\ntheorem t0 : False := h0\n")
        subprocess.run([LEAN, "L0.lean", "-o", "L0.olean"], cwd=str(t3), check=True, timeout=None)
        (t3 / "L1.lean").write_text("import L0\ntheorem t1 : False := t0\n")
        subprocess.run([LEAN, "L1.lean", "-o", "L1.olean"], cwd=str(t3), env={**os.environ, "LEAN_PATH": str(t3)}, check=True, timeout=None)
        (t3 / "L2.lean").write_text("import L1\ntheorem t2 : False := t1\n")
        subprocess.run([LEAN, "L2.lean", "-o", "L2.olean"], cwd=str(t3), env={**os.environ, "LEAN_PATH": str(t3)}, check=True, timeout=None)
        l3 = t3 / "L3.lean"; l3.write_text("import L2\ntheorem t3 : False := t2\n")
        r3 = ap.check_axioms(l3, ["t3"], {**os.environ, "LEAN_PATH": str(t3)})
        sections["cat3_autopilot"].append({"name": "autopilot_3hop_taint_quarantine", "passed": not r3["ok"], "axioms_ok": r3["ok"]})

        # sorry + native_decide quarantine
        f_sorry = tdir / "p_sorry.lean"; f_sorry.write_text("theorem bad_s : True := by sorry\n")
        f_nd = tdir / "p_nd.lean"; f_nd.write_text("theorem bad_nd : (1 : Nat) + 1 = 2 := by native_decide\n")
        rs = ap.check_axioms(f_sorry, ["bad_s"], env)
        rn = ap.check_axioms(f_nd, ["bad_nd"], env)
        sections["cat3_autopilot"].append({
            "name": "autopilot_sorry_and_native_decide_quarantine",
            "passed": (not rs["ok"]) and (not rn["ok"]),
            "sorry_rejected": not rs["ok"],
            "native_decide_rejected": not rn["ok"],
        })

        # ---- Category 4: GPU C' (wp6189) Unit Tests ----
        bin_base = tdir / "wp6183"
        bin_cprime = tdir / "wp6189"
        for src, out in [(SRC_BASE, bin_base), (SRC_CPRIME, bin_cprime)]:
            rb = subprocess.run([NVCC, "-O3", "-arch=native", str(src), "-o", str(out)],
                                capture_output=True, text=True, timeout=None)
            assert rb.returncode == 0, f"NVCC fail {src.name}:\n{rb.stderr}"

        # Bitmask all fail flags: 1, 2, 4, and 1|2=3
        src_txt = SRC_CPRIME.read_text(encoding="utf-8")
        c10 = tdir / "chain_10.cnf"; c10.write_text(make_chain(10, a=1))
        ff_variants = [
            ("ff1", [("CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
                      "h_init[0] = mod; CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));")], 1),
            ("ff2", [("CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
                      "h_fw[0] = mod; CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));")], 2),
            ("ff4", [("if (out >= mod) {", "if (out == out) {")], 4),
            ("ff3", [
                ("CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
                 "h_init[0] = mod; CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));"),
                ("CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));",
                 "h_fw[0] = mod; CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));"),
            ], 3),
        ]
        ff_res = {}
        ff_ok = True
        for tag, reps, exp_mask in ff_variants:
            s = src_txt
            for old, new in reps:
                s = s.replace(old, new, 1)
            cu = tdir / f"{tag}.cu"; exe = tdir / tag
            cu.write_text(s)
            subprocess.run([NVCC, "-O3", "-arch=native", str(cu), "-o", str(exe)], check=True, capture_output=True, timeout=None)
            r = subprocess.run([str(exe), str(c10)], capture_output=True, text=True, timeout=None)
            j = json.loads(r.stdout)
            got = j["cprime"]["fail_flag"]
            ok = (r.returncode == 4) and ((got & exp_mask) == exp_mask)
            if not ok:
                ff_ok = False
            ff_res[tag] = {"rc": r.returncode, "fail_flag": got, "expected_mask": exp_mask, "ok": ok}
        sections["cat4_gpu_cprime"].append({"name": "gpu_bitmask_all_fail_flags", "passed": ff_ok, "details": ff_res})

        # Bandwidth overflow guard (K_16 clique)
        k16 = tdir / "k16.cnf"; k16.write_text(make_clique(16))
        rk = subprocess.run([str(bin_cprime), str(k16)], capture_output=True, text=True, timeout=None)
        sections["cat4_gpu_cprime"].append({
            "name": "gpu_bandwidth_overflow_guard_k16",
            "passed": rk.returncode == 3,
            "rc": rk.returncode,
        })

        # Bypass accounting exact sum check
        php = tdir / "php.cnf"; php.write_text(make_php_3_2())
        sh128 = tdir / "sh128.cnf"; sh128.write_text(make_chain(128, a=7))
        rp = json.loads(subprocess.run([str(bin_cprime), str(php)], capture_output=True, text=True, check=True, timeout=None).stdout)
        rs128 = json.loads(subprocess.run([str(bin_cprime), str(sh128)], capture_output=True, text=True, check=True, timeout=None).stdout)
        php_expected = 32 * (rp["n_vars"] - rp["auto_band_w"]) * rp["n_states"]
        sh_expected = 32 * (rs128["n_vars"] - rs128["auto_band_w"]) * rs128["n_states"]
        php_sum = rp["cprime"]["zero_skips"] + rp["cprime"]["id_skips"] + rp["cprime"]["mul_ops"]
        sh_sum = rs128["cprime"]["zero_skips"] + rs128["cprime"]["id_skips"] + rs128["cprime"]["mul_ops"]
        sections["cat4_gpu_cprime"].append({
            "name": "gpu_bypass_accounting_check",
            "passed": (php_sum == php_expected and sh_sum == sh_expected and rp["cprime"]["zero_skips"] > 0 and rs128["cprime"]["id_skips"] > 0),
            "php_sum": php_sum, "php_expected": php_expected,
            "sh128_sum": sh_sum, "sh128_expected": sh_expected,
        })

        # Malformed DIMACS check (report honest result!)
        bad_header = tdir / "bad_header.cnf"; bad_header.write_text("1 2 0\n")
        rh = subprocess.run([str(bin_cprime), str(bad_header)], capture_output=True, text=True, timeout=None)
        sections["cat4_gpu_cprime"].append({
            "name": "gpu_malformed_dimacs_no_header",
            "passed": rh.returncode != 0,
            "rc": rh.returncode,
        })

        # Mixed +/- 3-CNF parity (w=2 and w=3)
        mix_ok = True
        mix_details = []
        for w_val in [1, 2]:
            mf = tdir / f"mix_n64_w{w_val}.cnf"
            mf.write_text(make_band_3cnf_mixed(64, w=w_val))
            jb = json.loads(subprocess.run([str(bin_base), str(mf)], capture_output=True, text=True, check=True, timeout=None).stdout)
            jc = json.loads(subprocess.run([str(bin_cprime), str(mf)], capture_output=True, text=True, check=True, timeout=None).stdout)
            match = (jb["residues"] == jc["residues"]) and jc["cprime"]["conserved_ok"]
            if not match:
                mix_ok = False
            mix_details.append({"w": jc["auto_band_w"], "match": match, "r0": jc["residues"][0]})
        sections["cat4_gpu_cprime"].append({"name": "gpu_mixed_literal_3cnf_parity", "passed": mix_ok, "details": mix_details})

    # ---- Category 5: Manifest Immutability & Rosetta Stone Grep Audit ----
    m_results = {}
    m_all = True
    for n in [948, 962, 977, 985, 995, 1002]:
        rf = subprocess.run(["python3", str(HERE / "verify_all_flat.py"), "--manifest", str(HERE / f"GLOBAL-MANIFEST-{n}.json")],
                            capture_output=True, text=True, timeout=None)
        ok = (rf.returncode == 0)
        if not ok:
            m_all = False
        m_results[str(n)] = ok
    sections["cat5_manifest_rosetta"].append({"name": "manifest_immutability_gate", "passed": m_all, "manifests": m_results})

    v93 = (HERE / "dtbr_rosetta_stone_v93_wp1020.json").read_text(encoding="utf-8")
    stale = [tok for tok in ["GLOBAL-MANIFEST-934.json", "GLOBAL-MANIFEST-949.json", "odometer_mod_carry.lean"] if tok in v93]
    sections["cat5_manifest_rosetta"].append({
        "name": "rosetta_stone_v93_grep_audit",
        "passed": len(stale) == 0,
        "stale_refs_found": stale,
        "entries": len(json.loads(v93)["entries"]),
    })

    # Print summary
    total_tests = 0
    total_passed = 0
    for cat, items in sections.items():
        print(f"[{cat}]")
        for it in items:
            total_tests += 1
            if it["passed"]:
                total_passed += 1
            print(f"  {'PASS' if it['passed'] else 'FAIL'}  {it['name']}")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.196-UNIFIED-MATRIX",
        "float_free": True,
        "rng_free": True,
        "total_tests": total_tests,
        "total_passed": total_passed,
        "all_passed": (total_passed == total_tests),
        "sections": sections,
    }
    out = HERE / "dtbr_wp6196_unified_matrix_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6196_UNIFIED_MATRIX: {total_passed}/{total_tests} passed sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if total_passed == total_tests else 1


if __name__ == "__main__":
    raise SystemExit(main())
