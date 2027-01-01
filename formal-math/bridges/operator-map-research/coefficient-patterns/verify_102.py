#!/usr/bin/env python3
"""Stream-verify predicted open-129 equations with gmpconv in parallel (no huge temp files)."""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from math import factorial, gcd, lcm

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")

import dd_close as d
import integercheck as ic
from series_ops import make_seeds

OUT = "/workspace/research/coefficient-patterns"
N_USE = 260
_SEEDS = None


def _init_v(n_work, seeds):
    global _SEEDS
    _SEEDS = seeds
    d._init_worker(n_work, N_USE, seeds)


def _verify_one(eq):
    t0 = time.monotonic()
    fps = d.eval_word(eq["word"])
    D, H, prep, scales, nz = ic.build_h(eq, fps)
    fac = factorial(N_USE - 1)
    den = 1
    for rt in H:
        den = lcm(den, rt.denominator)
    qden = den ** (N_USE - 1)

    p = subprocess.Popen(
        ["/workspace/research/coefficient-patterns/gmpconv_big"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )
    p.stdin.write(f"1\n{len(H)}\n")
    for rt, h in H.items():
        content = 0
        for x in h:
            if x:
                content = gcd(content, x)
                if content == 1:
                    break
        if content > 1:
            hh = [x // content for x in h]
        else:
            hh = h
            content = 1
        if rt == 0:
            ex = [fac * qden * content] + [0] * (N_USE - 1)
        else:
            ex = []
            num, q = rt.numerator, rt.denominator
            rd = den // q
            fn = 1
            for n in range(N_USE):
                if n:
                    fn *= n
                ex.append((fac // fn) * (num ** n) * (q ** (N_USE - 1 - n)) * (rd ** (N_USE - 1)) * content)
        for arr in (hh, ex):
            p.stdin.write("\n".join(format(x, "x") for x in arr) + "\n")
    p.stdin.close()
    out_line = p.stdout.readline().strip()
    rc = p.wait()
    if rc != 0 or not out_line:
        raise RuntimeError(f"gmpconv failed rc={rc} on {eq['word']}")
    cs, bad, width = map(int, out_line.split())
    meta = dict(
        word=eq["word"],
        N=N_USE,
        r=eq["r"],
        dx=eq["dx"],
        n_nonzero=len(eq["terms"]),
        grid_cols=eq["grid_cols"],
        scales=sorted(map(str, scales)),
        prep_ok=(prep == eq["prep"]),
        nontrivial=bool(nz and len(scales) >= 2),
        first_nonzero=None if bad < 0 else bad,
        ok=(bad < 0 and prep == eq["prep"] and bool(nz and len(scales) >= 2)),
        elapsed_s=round(time.monotonic() - t0, 2),
    )
    return meta


def main():
    eqs = [json.loads(l) for l in open(f"{OUT}/open_129_predicted.jsonl") if l.strip()]
    max_r = max(e["r"] for e in eqs)
    n_work = N_USE + max(16, max_r + 2)
    seeds = make_seeds(n_work)
    print(f"Verifying {len(eqs)} predicted open-129 equations via streaming gmpconv (N={N_USE}, N_WORK={n_work})...", flush=True)
    t0 = time.monotonic()
    passed = 0
    failed = 0
    with open(f"{OUT}/open_129_gmp_results.jsonl", "w") as outf:
        with ProcessPoolExecutor(max_workers=8, initializer=_init_v, initargs=(n_work, seeds)) as ex:
            futs = {ex.submit(_verify_one, e): e["word"] for e in eqs}
            for i, fut in enumerate(as_completed(futs), 1):
                m = fut.result()
                outf.write(json.dumps(m, ensure_ascii=False) + "\n")
                outf.flush()
                if m["ok"]:
                    passed += 1
                else:
                    failed += 1
                    print("  FAIL:", m, flush=True)
                if i % 20 == 0 or i == len(eqs):
                    print(f"  Verified {i}/{len(eqs)}: passed={passed}, failed={failed} ({time.monotonic()-t0:.1f}s)", flush=True)
    print(f"DONE in {time.monotonic()-t0:.1f}s: passed={passed}/{len(eqs)}, failed={failed}", flush=True)


if __name__ == "__main__":
    main()
