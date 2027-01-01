#!/usr/bin/env python3
"""1. Test ore_engine.py on 100 held-out confirmed words (disjoint from corpus.jsonl).
2. Run ore_engine.py on all 129 open words, writing results incrementally.
3. Run exact GMP verification on N=260 for all predicted equations.
"""
import json
import os
import signal
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial, gcd, lcm

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")
sys.path.insert(0, "/workspace/research/coefficient-patterns")

import ore_engine as oe
import dd_close as d
from series_ops import make_seeds

OUT = "/workspace/research/coefficient-patterns"
N_USE = 260


class WordTimeout(Exception):
    pass

def _alarm(signum, frame):
    raise WordTimeout()


def _predict_worker(item):
    word, timeout_s = item
    t0 = time.monotonic()
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(timeout_s)
    try:
        eq = oe.predict_equation(word)
        signal.alarm(0)
        # Compute full rectangular grid size for comparison with bounded search
        lhs = [t for t in eq["terms"] if t["side"] == "lhs"]
        rhs = [t for t in eq["terms"] if t["side"] == "rhs"]
        r = eq["r"]
        n_sc = len(set(t["scale"] for t in lhs))
        n_el = len(set(t["exp_rate"] for t in lhs))
        n_er = len(set(t["exp_rate"] for t in rhs))
        dx = max(t["x_power"] for t in eq["terms"])
        grid_cols = (r + 1) * n_sc * n_el * (dx + 1) + (n_er * (dx + 1) if rhs else 0)
        eq["dx"] = dx
        eq["grid_cols"] = grid_cols
        eq["n_nonzero_lhs"] = len(lhs)
        eq["n_nonzero_rhs"] = len(rhs)
        eq["n_scales"] = n_sc
        eq["predict_s"] = round(time.monotonic() - t0, 3)
        return (word, eq, "ok")
    except WordTimeout:
        signal.alarm(0)
        return (word, None, f"timeout_{timeout_s}s")
    except Exception as ex:
        signal.alarm(0)
        return (word, None, f"err:{type(ex).__name__}:{ex}")


def _export_one_gmp(args):
    eq, fps = args
    import integercheck as ic
    D, H, prep, scales, nz = ic.build_h(eq, fps)
    fac = factorial(N_USE - 1)
    den = 1
    for rt in H:
        den = lcm(den, rt.denominator)
    qden = den ** (N_USE - 1)
    groups = []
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
            p, q = rt.numerator, rt.denominator
            rd = den // q
            fn = 1
            for n in range(N_USE):
                if n:
                    fn *= n
                ex.append((fac // fn) * (p ** n) * (q ** (N_USE - 1 - n)) * (rd ** (N_USE - 1)) * content)
        groups.append((hh, ex))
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
    )
    return groups, meta


def gmp_verify_batch(eqs, label):
    if not eqs:
        return []
    max_r = max(e["r"] for e in eqs)
    n_work = N_USE + max(16, max_r + 2)
    seeds = make_seeds(n_work)
    d._init_worker(n_work, N_USE, seeds)
    # Compute series in main process (fast O(N) fast_op_Fix)
    t0 = time.monotonic()
    pairs = [(e, d.eval_word(e["word"])) for e in eqs]
    print(f"[{label}] Built {len(pairs)} series (N_WORK={n_work}) in {time.monotonic()-t0:.1f}s. Exporting for GMP...", flush=True)

    # Export in parallel
    t1 = time.monotonic()
    items = [None] * len(pairs)
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(_export_one_gmp, pairs[i]): i for i in range(len(pairs))}
        for fut in as_completed(futs):
            idx = futs[fut]
            items[idx] = fut.result()
    print(f"[{label}] Exported {len(items)} cases in {time.monotonic()-t1:.1f}s. Running gmpconv...", flush=True)

    hex_path = f"{OUT}/{label}_verify.hex"
    with open(hex_path, "w") as f:
        f.write(str(len(items)) + "\n")
        for groups, _ in items:
            f.write(str(len(groups)) + "\n")
            for h, ex in groups:
                for arr in (h, ex):
                    f.write("\n".join(format(x, "x") for x in arr) + "\n")

    t2 = time.monotonic()
    results = []
    with open(hex_path) as f:
        p = subprocess.Popen(
            ["/workspace/research/close-verification-remaining/gmpconv"],
            stdin=f, stdout=subprocess.PIPE, text=True
        )
        for line in p.stdout:
            cs, bad, width = map(int, line.split())
            m = items[cs][1]
            m["first_nonzero"] = None if bad < 0 else bad
            m["ok"] = (bad < 0 and m["prep_ok"] and m["nontrivial"])
            results.append(m)
        if p.wait() != 0:
            raise RuntimeError("gmpconv failed")
    os.remove(hex_path)
    passed = sum(1 for m in results if m["ok"])
    print(f"[{label}] GMP done in {time.monotonic()-t2:.1f}s: passed={passed}/{len(results)}", flush=True)
    return results


def main():
    corpus = [json.loads(l) for l in open(f"{OUT}/corpus.jsonl") if l.strip()]
    corpus_words = {e["word"] for e in corpus}
    confirmed = json.load(open(f"{OUT}/confirmed_814.json"))
    open_129 = json.load(open(f"{OUT}/open_129.json"))

    # 1. Select 100 stratified held-out confirmed words (disjoint from corpus)
    pool = [c for c in confirmed if c["word"] not in corpus_words]
    # Stratify by (pred_class, seed)
    by_bucket = {}
    for c in sorted(pool, key=lambda x: (x["depth"], x["word"])):
        by_bucket.setdefault((c["pred_class"], c["seed"]), []).append(c)
    heldout = []
    keys = sorted(by_bucket.keys())
    while len(heldout) < 100:
        progressed = False
        for k in keys:
            if len(heldout) >= 100:
                break
            if by_bucket[k]:
                heldout.append(by_bucket[k].pop(0))
                progressed = True
        if not progressed:
            break

    print(f"=== PHASE 1: HELD-OUT CONFIRMED TEST ({len(heldout)} words) ===", flush=True)
    t0 = time.monotonic()
    ho_eqs = []
    ho_fails = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(_predict_worker, (c["word"], 30)): c["word"] for c in heldout}
        for i, fut in enumerate(as_completed(futs), 1):
            w, eq, st = fut.result()
            if eq is not None:
                ho_eqs.append(eq)
            else:
                ho_fails.append((w, st))
            if i % 25 == 0 or i == len(heldout):
                print(f"  Held-out predicted {i}/{len(heldout)}: ok={len(ho_eqs)}, fail={len(ho_fails)} ({time.monotonic()-t0:.1f}s)", flush=True)
    if ho_fails:
        print("  Held-out failures:", ho_fails[:10], flush=True)

    ho_gmp = gmp_verify_batch(ho_eqs, "heldout100")
    with open(f"{OUT}/heldout_100_results.jsonl", "w") as f:
        for m in ho_gmp:
            f.write(json.dumps(m, ensure_ascii=False) + "\n")

    # 2. Run on ALL 129 OPEN WORDS
    print(f"\n=== PHASE 2: OPEN 129 WORDS ===", flush=True)
    t1 = time.monotonic()
    open_eqs = []
    open_fails = []
    with open(f"{OUT}/open_129_predicted.jsonl", "w") as pf:
        with ProcessPoolExecutor(max_workers=8) as ex:
            futs = {ex.submit(_predict_worker, (c["word"], 45)): c["word"] for c in open_129}
            for i, fut in enumerate(as_completed(futs), 1):
                w, eq, st = fut.result()
                if eq is not None:
                    open_eqs.append(eq)
                    pf.write(json.dumps(eq, ensure_ascii=False) + "\n")
                    pf.flush()
                else:
                    open_fails.append((w, st))
                if i % 20 == 0 or i == len(open_129):
                    print(f"  Open-129 predicted {i}/{len(open_129)}: ok={len(open_eqs)}, fail={len(open_fails)} ({time.monotonic()-t1:.1f}s)", flush=True)

    print(f"Open-129 prediction summary: predicted={len(open_eqs)}/129, failed/timeout={len(open_fails)}", flush=True)
    if open_fails:
        print("Open-129 failures/timeouts:")
        for w, st in sorted(open_fails):
            print(f"  {w}: {st}")
    with open(f"{OUT}/open_129_predict_failures.json", "w") as f:
        json.dump(open_fails, f, indent=2, ensure_ascii=False)

    # 3. GMP verify all predicted open-129 equations!
    open_gmp = gmp_verify_batch(open_eqs, "open129")
    with open(f"{OUT}/open_129_gmp_results.jsonl", "w") as f:
        for m in open_gmp:
            f.write(json.dumps(m, ensure_ascii=False) + "\n")
    bad = [m for m in open_gmp if not m["ok"]]
    if bad:
        print("Open-129 GMP failures:", bad[:10])


if __name__ == "__main__":
    main()
