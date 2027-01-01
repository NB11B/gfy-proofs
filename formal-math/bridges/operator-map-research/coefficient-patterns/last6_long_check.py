#!/usr/bin/env python3
"""Long-prefix check, stage 2: GMP exact residual check of a last-6 equation on N coefficients.
Usage: last6_long_check.py WORD N
Reads the fast series saved by last6_long_series.py (which was cross-checked against plain series_ops)."""
import json, sys, time, pickle, subprocess
from math import factorial, gcd, lcm
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")
import integercheck as ic

OUT = "/workspace/research/coefficient-patterns"
word, N = sys.argv[1], int(sys.argv[2])
tag = word.replace("(", "_").replace(")", "").replace(";", "_").replace("/", "-").replace("∘", "o").replace("+", "p")
eq = next(json.loads(l) for l in open(f"{OUT}/last6_predicted.jsonl") if json.loads(l)["word"] == word)
checks = [json.loads(l) for l in open(f"{OUT}/last6_long_series_checks.jsonl")]
chk = next(c for c in checks if c["word"] == word and c["N"] == N)
assert chk["crosscheck_agree"], chk
fps = pickle.load(open(chk["series_path"], "rb"))
assert len(fps.coeffs) >= N + 16

t0 = time.monotonic()
ic.N = N
D, H, prep, scales, nz = ic.build_h(eq, fps)
t_build = time.monotonic() - t0

fac = factorial(N - 1)
den = 1
for rt in H:
    den = lcm(den, rt.denominator)
qden = den ** (N - 1)
p = subprocess.Popen([f"{OUT}/gmpconv_long"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
p.stdin.write(f"1 {N}\n{len(H)}\n")
for rt, h in H.items():
    content = 0
    for x in h:
        if x:
            content = gcd(content, x)
            if content == 1:
                break
    hh = [x // content for x in h] if content > 1 else h
    content = content if content > 1 else 1
    if rt == 0:
        ex = [fac * qden * content] + [0] * (N - 1)
    else:
        num, q = rt.numerator, rt.denominator
        rd = den // q
        fn = 1
        ex = []
        for n in range(N):
            if n: fn *= n
            ex.append((fac // fn) * (num ** n) * (q ** (N - 1 - n)) * (rd ** (N - 1)) * content)
    for arr in (hh, ex):
        p.stdin.write("\n".join(format(x, "x") for x in arr) + "\n")
p.stdin.close()
line = p.stdout.readline().strip()
rc = p.wait()
if rc != 0 or not line:
    raise RuntimeError(f"gmpconv_long failed rc={rc}")
cs, bad, width, Nout = map(int, line.split())
assert Nout == N
nzn = len(eq["terms"])
rec = dict(word=word, N=N, r=eq["r"], n_nonzero=nzn, N_minus_nonzero=N - nzn,
           held_out_beyond_nonzero_plus_20=(N >= nzn + 20),
           scales=sorted(map(str, scales)), n_exp_groups=len(H),
           prep_ok=(prep == eq["prep"]), nontrivial=bool(nz and len(scales) >= 2),
           first_nonzero=None if bad < 0 else bad,
           ok=(bad < 0 and prep == eq["prep"] and bool(nz and len(scales) >= 2)),
           series_crosscheck_terms=chk["crosscheck_terms"], series_crosscheck_agree=chk["crosscheck_agree"],
           build_s=round(t_build, 2), total_s=round(time.monotonic() - t0, 2), gmp_width_bits=width)
with open(f"{OUT}/last6_long_results.jsonl", "a") as f:
    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
print(json.dumps(rec, ensure_ascii=False), flush=True)
