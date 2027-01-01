#!/usr/bin/env python3
"""Parallel untrusted certificate generator with per-word timeout.
Usage: python gen_parallel_certs.py <dataset> [timeout_s] [workers]
Datasets: open_123, last6, confirmed_736
"""
import io
import json
import signal
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine_v2 as oe2
from cert_gen_lib import step_v2_cert, write_dil_cert

class WordTimeout(Exception):
    pass

def _alarm_handler(signum, frame):
    raise WordTimeout("timeout")

def worker(args):
    cid, word_str, timeout_s = args
    signal.signal(signal.SIGALRM, _alarm_handler)
    signal.alarm(timeout_s)
    t0 = time.time()
    try:
        seed, ops = oe2.parse_word(word_str)
        L0, R0, is_ogf, beta = oe2.seed_eq(seed)
        L, R = L0, R0
        all_steps = []
        for op in ops:
            L, R, is_ogf, beta, st = step_v2_cert(L, R, is_ogf, beta, op)
            all_steps.extend(st)
        buf = io.StringIO()
        write_dil_cert(buf, cid, seed, L0, R0, all_steps, L, R)
        signal.alarm(0)
        return ("ok", cid, word_str, buf.getvalue(), len(all_steps), int(time.time() - t0))
    except WordTimeout:
        signal.alarm(0)
        return ("skip", cid, word_str, f"timeout>{timeout_s}s", 0, timeout_s)
    except Exception as e:
        signal.alarm(0)
        return ("skip", cid, word_str, f"{type(e).__name__}: {e}", 0, int(time.time() - t0))

def load_dataset(name):
    if name == "open_123":
        rows = [json.loads(l) for l in open("/workspace/research/coefficient-patterns/open_129_closed_equations.jsonl") if l.strip()]
        indexed = sorted(enumerate(rows), key=lambda kv: kv[1].get("predict_s", 0))
        return [(f"open123_{i:03d}__{r['word']}", r["word"]) for i, r in indexed]
    if name == "last6":
        rows = [json.loads(l) for l in open("/workspace/research/coefficient-patterns/last6_predicted.jsonl") if l.strip()]
        indexed = sorted(enumerate(rows), key=lambda kv: kv[1].get("predict_s", 0))
        return [(f"last6_{i:02d}__{r['word']}", r["word"]) for i, r in indexed]
    if name == "confirmed_736":
        corpus_set = {json.loads(l)["word"] for l in open("/workspace/research/coefficient-patterns/corpus.jsonl") if l.strip()}
        c814 = json.load(open("/workspace/research/coefficient-patterns/confirmed_814.json"))
        rem = [r for r in c814 if r["word"] not in corpus_set]
        # Sort by depth ascending for fastest-first
        rem.sort(key=lambda r: (r.get("depth", 99), r["word"]))
        return [(f"conf_{i:03d}__{r['word']}", r["word"]) for i, r in enumerate(rem)]
    raise ValueError(f"Unknown dataset {name}")

if __name__ == "__main__":
    ds = sys.argv[1]
    timeout_s = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 4

    items = load_dataset(ds)
    out_path = f"/workspace/research/cgmp-proofs/certs/{ds}.cert"
    skip_path = f"/workspace/research/cgmp-proofs/logs/{ds}_skipped.json"

    t0 = time.time()
    ok_count = 0
    skipped = []
    tasks = [(cid, w, timeout_s) for cid, w in items]

    with open(out_path, "w") as out, ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            status, cid, w, payload, nsteps, dt = fut.result()
            if status == "ok":
                out.write(payload)
                ok_count += 1
            else:
                skipped.append({"id": cid, "word": w, "reason": payload})
            if idx % 25 == 0 or idx == len(tasks):
                print(f"[{ds}] progress {idx}/{len(tasks)} (ok={ok_count}, skip={len(skipped)}, elapsed={int(time.time()-t0)}s)", flush=True)

    with open(skip_path, "w") as sf:
        json.dump(skipped, sf, indent=2)
    print(f"[{ds}] DONE: {ok_count}/{len(items)} generated, {len(skipped)} skipped -> {out_path}", flush=True)
