#!/usr/bin/env python3
"""Tamper control tests for Heun support in BOTH C' (check_modular_cprime)
and C11+GMP (check_modular). Every tampered input MUST be rejected (exit != 0)."""
import os
import subprocess
import tempfile

BASE_FILE = "/workspace/research/heun-level7/heun_l5_l7.txt"
BINARIES = [
    ("C'", "/workspace/cprime-compiler/proofs/check_modular_cprime"),
    ("C11+GMP", "/workspace/research/cgmp-proofs/check_modular"),
]

with open(BASE_FILE) as f:
    clean_text = f.read()

# Define 10 tamper mutations
tampers = [
    ("TAMP-1: u5_G05 a1 changed (-5/2 -> -3/2)",
     lambda s: s.replace("HEUN u5_G05 -5/2 2", "HEUN u5_G05 -3/2 2", 1)),
    ("TAMP-2: u5_G05 REC_0 constant perturbed (10 -> 11)",
     lambda s: s.replace("REC_0 2 10 44 88", "REC_0 2 11 44 88", 1)),
    ("TAMP-3: u5_G05 REC_M perturbed (125 -> 126)",
     lambda s: s.replace("REC_M 2 125 -500 500", "REC_M 2 126 -500 500", 1)),
    ("TAMP-4: u5_G05 ODE accessory param perturbed (10 -> 11)",
     lambda s: s.replace("COEFF 0 1 10 125", "COEFF 0 1 11 125", 1)),
    ("TAMP-5: u7_G07 a1 changed (-7/3 -> -8/3)",
     lambda s: s.replace("HEUN u7_G07 -7/3 2", "HEUN u7_G07 -8/3 2", 1)),
    ("TAMP-6: u7_G07 REC_P perturbed (9 -> 10)",
     lambda s: s.replace("REC_P 2 9 18 9", "REC_P 2 10 18 9", 1)),
    ("TAMP-7: T12_G05_F5 ODE c0 perturbed (-6 -> -7)",
     lambda s: s.replace("COEFF 0 4 -6 -144 0 18000 93750", "COEFF 0 4 -7 -144 0 18000 93750", 1)),
    ("TAMP-8: L7_T5_E2 ODE c0 perturbed (-24 -> -25)",
     lambda s: s.replace("COEFF 0 0 -24\n", "COEFF 0 0 -25\n", 1)),
    ("TAMP-9: Degenerate Heun (p23=0, only 3 singular points)",
     lambda s: s.replace("COEFF 2 3 0 4 88 500", "COEFF 2 2 0 4 88", 1)),
    ("TAMP-10: Non-distinct finite singular points (disc=0: 4t+4t^2+t^3)",
     lambda s: s.replace("COEFF 2 3 0 4 88 500", "COEFF 2 3 0 4 4 1", 1)),
]

# Verify clean baseline passes on both
for label, bin_path in BINARIES:
    r = subprocess.run([bin_path, BASE_FILE], capture_output=True, text=True)
    assert r.returncode == 0, f"Clean baseline failed on {label}: {r.stdout} {r.stderr}"
    print(f"CLEAN BASELINE [{label}]: exit={r.returncode} OK")

total_checks = 0
rejected = 0
with tempfile.TemporaryDirectory() as td:
    for tname, mut in tampers:
        mutated = mut(clean_text)
        assert mutated != clean_text, f"Mutation had no effect: {tname}"
        tf = os.path.join(td, "tamper.txt")
        with open(tf, "w") as f:
            f.write(mutated)
        for label, bin_path in BINARIES:
            total_checks += 1
            r = subprocess.run([bin_path, tf], capture_output=True, text=True)
            assert r.returncode != 0, f"TAMPER NOT REJECTED [{label}] {tname}!"
            rejected += 1
        print(f"  REJECTED (both C' and C11+GMP): {tname}")

print(f"\nTAMPER SUMMARY: {rejected}/{total_checks} tampered runs REJECTED (10/10 controls x 2 checkers)")
