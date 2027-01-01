#!/usr/bin/env python3
"""Long-prefix check, stage 1: build series with the fast evaluator (eval_word / fast_op_Fix at NW=N+16)
and cross-check against plain series_ops (op_Fix + atomic ops) on the first 150 coefficients
(plain series computed at length 166, since agreement of a prefix only needs that prefix).
Usage: last6_long_series.py WORD N"""
import json, sys, time, pickle
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")
import dd_close as d
import save_close_equations as sce

OUT = "/workspace/research/coefficient-patterns"
word, N = sys.argv[1], int(sys.argv[2])
NW = N + 16
t0 = time.monotonic()
seeds = d.make_seeds(NW)
d._init_worker(NW, N, seeds)
fast = d.eval_word(word)
t_fast = time.monotonic() - t0

KP = 150
t1 = time.monotonic()
sce._init()
sce._SEEDS = sce.make_seeds(KP + 16)
plain = sce.eval_word(word)
t_plain = time.monotonic() - t1
agree = (fast.beta == plain.beta) and all(fast.coeffs[n] == plain.coeffs[n] for n in range(KP))
first_diff = next((n for n in range(KP) if fast.coeffs[n] != plain.coeffs[n]), None)
tag = word.replace("(", "_").replace(")", "").replace(";", "_").replace("/", "-").replace("∘", "o").replace("+", "p")
path = f"{OUT}/last6_long_series_{tag}_N{N}.pkl"
with open(path, "wb") as f:
    pickle.dump(fast, f)
rec = dict(word=word, N=N, NW=NW, beta=str(fast.beta), len=len(fast.coeffs),
           crosscheck_terms=KP, crosscheck_agree=agree, first_diff=first_diff,
           fast_s=round(t_fast, 2), plain_s=round(t_plain, 2), series_path=path)
with open(f"{OUT}/last6_long_series_checks.jsonl", "a") as f:
    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
print(json.dumps(rec, ensure_ascii=False), flush=True)
