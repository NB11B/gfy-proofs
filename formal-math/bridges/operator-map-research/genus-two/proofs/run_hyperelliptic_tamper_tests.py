
import subprocess, tempfile, os, sys

CHECKER = "/workspace/research/cgmp-proofs/check_modular"
CLEAN = "/workspace/research/genus-two/proofs/genus2_l23_l31.txt"

with open(CLEAN) as f:
    clean_text = f.read()

# 1. Clean must exit 0
r = subprocess.run([CHECKER, CLEAN], capture_output=True, text=True)
assert r.returncode == 0 and "10/10 PROVED, 0 FAILED" in r.stdout, f"Clean failed: {r.returncode} {r.stdout} {r.stderr}"
print("PASS clean: 10/10 PROVED, exit 0")

# 2. Five tampers that must all exit nonzero
tampers = [
    ("T_singular_H23_square",
     # Replace H23 with (x^3 - 1)^2 = x^6 - 2x^3 + 1 (not squarefree, deg(gcd(H,H')) = 3)
     clean_text.replace("CURVE_H     6 -7 10 -11 2 2 -8 1", "CURVE_H     6 1 0 0 -2 0 0 1")),
    ("T_wrong_deg_H",
     # Replace H23 with degree-4 polynomial (wrong genus)
     clean_text.replace("CURVE_H     6 -7 10 -11 2 2 -8 1", "CURVE_H     4 -7 10 -11 2 1")),
    ("T_wrong_R23_const",
     # Perturb R23 constant term from 2 to 3
     clean_text.replace("POTENTIAL_R 4 2 0 -2 10 -2  0 1  -1  0 1", "POTENTIAL_R 4 3 0 -2 10 -2  0 1  -1  0 1")),
    ("T_wrong_L23_f2_coeff",
     # Perturb KCOEFF 1 of L23_f2 from -4 to -5
     clean_text.replace("KCOEFF 1 4 -4 0 4 -20 4", "KCOEFF 1 4 -5 0 4 -20 4")),
    ("T_wrong_L31_E2_init",
     # Perturb INIT 1 of L31_E2 from 12 to 13 (replace the last occurrence, which is in L31_E2)
     clean_text[::-1].replace("1 0  1-  1 0  21 0 1 TINI", "1 0  1-  1 0  31 0 1 TINI", 1)[::-1]),
]

all_ok = True
for name, text in tampers:
    assert text != clean_text, f"Tamper {name} did not modify text!"
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write(text)
        tpath = tf.name
    try:
        res = subprocess.run([CHECKER, tpath], capture_output=True, text=True)
        if res.returncode != 0:
            print(f"PASS tamper {name}: rejected with exit {res.returncode}")
        else:
            print(f"FAIL tamper {name}: unexpectedly exited 0!")
            all_ok = False
    finally:
        os.unlink(tpath)

sys.exit(0 if all_ok else 1)
