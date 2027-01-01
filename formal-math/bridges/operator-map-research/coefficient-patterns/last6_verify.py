#!/usr/bin/env python3
"""Incrementally verify equations in last6_predicted.jsonl using gmpconv_big on N=260."""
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


def _init_v(n_work, seeds):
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
        [f"{OUT}/gmpconv_big"],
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
        hh = [x // content for x in h] if content > 1 else h
        content = content if content > 1 else 1
        if rt == 0:
            ex = [fac * qden * content] + [0] * (N_USE - 1)
        else:
            num, q = rt.numerator, rt.denominator
            rd = den // q
            fn = 1
            ex = []
            for n in range(N_USE):
                if n: fn *= n
                ex.append((fac // fn) * (num ** n) * (q ** (N_USE - 1 - n)) * (rd ** (N_USE - 1)) * content)
        for arr in (hh, ex):
            p.stdin.write("\n".join(format(x, "x") for x in arr) + "\n")
    p.stdin.close()
    out_line = p.stdout.readline().strip()
    rc = p.wait()
    if rc != 0 or not out_line:
        raise RuntimeError(f"gmpconv_big failed rc={rc} on {eq['word']}")
    cs, bad, width = map(int, out_line.split())
    return dict(
        word=eq["word"],
        N=N_USE,
        r=eq["r"],
        dx=eq["dx"],
        n_nonzero=len(eq["terms"]),
        grid_cols=eq["grid_cols"],
        scales=sorted(map(str, scales)),
        n_exp_groups=len(H),
        prep_ok=(prep == eq["prep"]),
        nontrivial=bool(nz and len(scales) >= 2),
        first_nonzero=None if bad < 0 else bad,
        ok=(bad < 0 and prep == eq["prep"] and bool(nz and len(scales) >= 2)),
        verification_mode="exact_by_derivation_plus_gmp_prefix_260",
        fitted_params=0,
        independent_checks=N_USE,
        elapsed_s=round(time.monotonic() - t0, 2),
    )


def main():
    pred_path = f"{OUT}/last6_predicted.jsonl"
    res_path = f"{OUT}/last6_gmp_results.jsonl"
    done = set()
    if os.path.exists(res_path):
        for l in open(res_path):
            if l.strip():
                done.add(json.loads(l)["word"])
    eqs = [json.loads(l) for l in open(pred_path) if l.strip()]
    todo = [e for e in eqs if e["word"] not in done]
    print(f"GMP verifying {len(todo)} equations ({len(done)} already verified)...", flush=True)
    if not todo:
        return
    max_r = max(e["r"] for e in todo)
    n_work = N_USE + max(16, max_r + 2)
    seeds = make_seeds(n_work)
    with open(res_path, "a") as outf:
        with ProcessPoolExecutor(max_workers=min(4, len(todo)), initializer=_init_v, initargs=(n_work, seeds)) as ex:
            futs = {ex.submit(_verify_one, e): e["word"] for e in todo}
            for fut in as_completed(futs):
                m = fut.result()
                outf.write(json.dumps(m, ensure_ascii=False) + "\n")
                outf.flush()
                print(f"  GMP {m['word']:42s} | ok={m['ok']} first_nz={m['first_nonzero']} N={m['N']} nz={m['n_nonzero']} ({m['elapsed_s']}s)", flush=True)


if __name__ == "__main__":
    main()
