#!/usr/bin/env python3
"""Generate operator certificates for:
  1) corpus.jsonl (78 equations: 24 saved_close + 1 saved_retry + 53 sampled)
  2) open_129_closed_equations.jsonl (123 equations)
"""
import json
import sys
import time
from fractions import Fraction

sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine_v2 as oe2
from cert_gen_lib import step_v2_cert, write_dil_cert

def generate_for_words(words_info, out_path, label):
    t0 = time.time()
    ok = 0
    skipped = []
    with open(out_path, "w") as out:
        for idx, (cid, word_str) in enumerate(words_info):
            try:
                seed, ops = oe2.parse_word(word_str)
                L0, R0, is_ogf, beta = oe2.seed_eq(seed)
                L, R = L0, R0
                all_steps = []
                for op in ops:
                    L, R, is_ogf, beta, st = step_v2_cert(L, R, is_ogf, beta, op)
                    all_steps.extend(st)
                write_dil_cert(out, cid, seed, L0, R0, all_steps, L, R)
                ok += 1
            except Exception as e:
                skipped.append((cid, word_str, str(e)))
                print(f"  SKIP [{label}] {cid}: {e}", flush=True)
    dt = int(time.time() - t0)
    print(f"[{label}] generated {ok}/{len(words_info)} certs ({len(skipped)} skipped) in {dt}s -> {out_path}", flush=True)
    return ok, skipped

# 1) corpus.jsonl (78)
corpus_words = []
with open("/workspace/research/coefficient-patterns/corpus.jsonl") as f:
    for i, line in enumerate(f):
        if not line.strip():
            continue
        r = json.loads(line)
        corpus_words.append((f"{r['group']}_{i:02d}__{r['word']}", r["word"]))

generate_for_words(corpus_words, "/workspace/research/cgmp-proofs/certs/corpus_78.cert", "corpus_78")

# 2) open_129_closed_equations.jsonl (123)
open123_words = []
with open("/workspace/research/coefficient-patterns/open_129_closed_equations.jsonl") as f:
    for i, line in enumerate(f):
        if not line.strip():
            continue
        r = json.loads(line)
        open123_words.append((f"open123_{i:03d}__{r['word']}", r["word"]))

generate_for_words(open123_words, "/workspace/research/cgmp-proofs/certs/open_123.cert", "open_123")
