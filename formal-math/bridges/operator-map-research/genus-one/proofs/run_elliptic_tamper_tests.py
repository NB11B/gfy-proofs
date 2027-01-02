
import subprocess, tempfile, os, sys

CERT = "/workspace/research/genus-one/proofs/genus1_l11_l15.txt"
BIN  = "/workspace/research/cgmp-proofs/check_modular"

with open(CERT) as fp:
    base_txt = fp.read()

# Verify clean passes with exit 0
r0 = subprocess.run([BIN, CERT], capture_output=True, text=True)
assert r0.returncode == 0 and "9/9 PROVED, 0 FAILED" in r0.stdout, f"Clean failed: {r0.stdout} {r0.stderr}"
print("CLEAN: PASS (exit 0, 9/9 PROVED)")

mutations = [
    ("M1_singular_curve_Q11", "CURVE_Q     3 -79 -40 -4 4", "CURVE_Q     3 0 0 0 4"),
    ("M2_deg2_curve_Q11",     "CURVE_Q     3 -79 -40 -4 4", "CURVE_Q     2 -79 -40 -4"),
    ("M3_perturb_R11",        "POTENTIAL_R 3 175 -670 16 -2", "POTENTIAL_R 3 176 -670 16 -2"),
    ("M4_perturb_L11_f11",    "KCOEFF 0 4 -22535 -6557", "KCOEFF 0 4 -22536 -6557"),
    ("M5_zero_leading_f11",   "ELLIPTIC_ODE L11_f11 u11_G011 2 3\n  INIT 0 0 1  0 1  -1  0 1\n  KCOEFF 0", None),
    ("M6_perturb_L11_E2",     "ELLIPTIC_ODE L11_E2 u11_G011 2 3", None),
    ("M7_perturb_L11_E4",     "ELLIPTIC_ODE L11_E4 u11_G011 4 5", None),
    ("M8_perturb_L15_f15",    "ELLIPTIC_ODE L15_f15 u15_G015 2 3", None),
]

rejected = 0
for name, find, repl in mutations:
    if repl is not None:
        assert find in base_txt, f"Pattern not found for {name}"
        mut = base_txt.replace(find, repl, 1)
    elif name == "M5_zero_leading_f11":
        # Replace KCOEFF 3 of L11_f11 with 0
        idx = base_txt.index("ELLIPTIC_ODE L11_f11")
        idx3 = base_txt.index("KCOEFF 3 0 1  0 1  -1  0 1", idx)
        mut = base_txt[:idx3] + "KCOEFF 3 -1  0 1  -1  0 1" + base_txt[idx3 + len("KCOEFF 3 0 1  0 1  -1  0 1"):]
    else:
        # Perturb first integer in KCOEFF 0 of that block
        idx = base_txt.index(find)
        kc = base_txt.index("KCOEFF 0 ", idx)
        line_end = base_txt.index("\n", kc)
        line = base_txt[kc:line_end]
        toks = line.split()
        # toks[0]='KCOEFF', toks[1]='0', toks[2]=deg, toks[3]=c0
        toks[3] = str(int(toks[3]) + 1) if "/" not in toks[3] else toks[3] + "1"
        mut = base_txt[:kc] + " ".join(toks) + base_txt[line_end:]
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write(mut)
        tpath = tf.name
    try:
        r = subprocess.run([BIN, tpath], capture_output=True, text=True)
        print(f"TAMPER {name:24s}: exit={r.returncode}  summary={[l for l in r.stdout.splitlines() if 'SUMMARY' in l]}")
        assert r.returncode != 0, f"ERROR: {name} was NOT rejected!"
        rejected += 1
    finally:
        os.unlink(tpath)

print(f"ALL {rejected}/{len(mutations)} TAMPERS REJECTED")
