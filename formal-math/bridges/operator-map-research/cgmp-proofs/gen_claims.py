#!/usr/bin/env python3
"""Independent claims-file generator.
Uses ONLY Python standard library (json, fractions, collections) and shares ZERO
code with cert_gen_lib.py, ore_engine_v2.py, or engine_general.py.
Reads the ORIGINAL source JSON/JSONL files and writes exact claims files for check_certs."""
import json
from collections import defaultdict
from fractions import Fraction

OUT = "/workspace/research/cgmp-proofs/certs"

def sanitize_token(s: str) -> str:
    return "".join(ch if (ch.isalnum() or ch in "_-./,:+^()[]") else "_" for ch in s.replace(" ", ""))

def fmt_frac(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"

def fmt_poly_dict(pdict) -> str:
    # pdict: {deg: Fraction}
    nz = {d: v for d, v in pdict.items() if v != 0}
    if not nz:
        return "-1"
    deg = max(nz)
    parts = [str(deg)]
    for i in range(deg + 1):
        parts.append(fmt_frac(nz.get(i, Fraction(0))))
    return " ".join(parts)

def fmt_er_from_rate_polys(rp) -> str:
    # rp: {Fraction(rate): {x_power: Fraction(coeff)}}
    items = []
    for rt, pdict in sorted(rp.items()):
        ps = fmt_poly_dict(pdict)
        if ps != "-1":
            items.append(f"{fmt_frac(rt)} N {ps} D 0 1")
    return f"{len(items)}" + (" " + " ".join(items) if items else "")

def fmt_terms_to_claim_LR(terms):
    """Convert original JSONL 'terms' array (representing L(g) + R_stored = 0,
    so L(g) = -R_stored) into exact CLAIM_L and CLAIM_R strings."""
    lhs = defaultdict(lambda: defaultdict(lambda: defaultdict(Fraction)))
    rhs = defaultdict(lambda: defaultdict(Fraction))
    for t in terms:
        c = Fraction(t["coeff"])
        if c == 0:
            continue
        rt = Fraction(t["exp_rate"])
        xp = int(t["x_power"])
        if t["side"] == "lhs":
            d = int(t["deriv"])
            sc = Fraction(t["scale"])
            lhs[(d, sc)][rt][xp] += c
        elif t["side"] == "rhs":
            # Stored convention is L(g) + sum(rhs) = 0 => L(g) = -sum(rhs)
            rhs[rt][xp] -= c
        else:
            raise ValueError(f"Unknown side {t['side']}")

    lhs_items = []
    for (d, sc), rp in sorted(lhs.items()):
        er_s = fmt_er_from_rate_polys(rp)
        if not er_s.startswith("0"):
            lhs_items.append(f"{d} {fmt_frac(sc)} {er_s}")
    L_str = f"{len(lhs_items)}" + (" " + " ".join(lhs_items) if lhs_items else "")
    R_str = fmt_er_from_rate_polys(rhs)
    return L_str, R_str

# 1. corpus_78.claims (from original corpus.jsonl, HAS_EQ 1)
with open("/workspace/research/coefficient-patterns/corpus.jsonl") as f, open(f"{OUT}/corpus_78.claims", "w") as out:
    n = 0
    for i, line in enumerate(f):
        if not line.strip(): continue
        r = json.loads(line)
        cid = sanitize_token(f"{r['group']}_{i:02d}__{r['word']}")
        L_s, R_s = fmt_terms_to_claim_LR(r["terms"])
        out.write(f"CLAIM {cid} DILATION {r['seed']}\n")
        out.write(f"  WORD_RAW {r['word']}\n")
        out.write(f"  HAS_EQ 1\n")
        out.write(f"  CLAIM_L {L_s}\n")
        out.write(f"  CLAIM_R {R_s}\n")
        out.write(f"END_CLAIM\n")
        n += 1
print(f"Wrote corpus_78.claims ({n} claims with equations)")

# 2. open_123.claims (from original open_129_closed_equations.jsonl, HAS_EQ 1)
with open("/workspace/research/coefficient-patterns/open_129_closed_equations.jsonl") as f, open(f"{OUT}/open_123.claims", "w") as out:
    n = 0
    for i, line in enumerate(f):
        if not line.strip(): continue
        r = json.loads(line)
        cid = sanitize_token(f"open123_{i:03d}__{r['word']}")
        L_s, R_s = fmt_terms_to_claim_LR(r["terms"])
        out.write(f"CLAIM {cid} DILATION {r['seed']}\n")
        out.write(f"  WORD_RAW {r['word']}\n")
        out.write(f"  HAS_EQ 1\n")
        out.write(f"  CLAIM_L {L_s}\n")
        out.write(f"  CLAIM_R {R_s}\n")
        out.write(f"END_CLAIM\n")
        n += 1
print(f"Wrote open_123.claims ({n} claims with equations)")

# 3. last6.claims (from original last6_predicted.jsonl, HAS_EQ 1)
with open("/workspace/research/coefficient-patterns/last6_predicted.jsonl") as f, open(f"{OUT}/last6.claims", "w") as out:
    n = 0
    for i, line in enumerate(f):
        if not line.strip(): continue
        r = json.loads(line)
        cid = sanitize_token(f"last6_{i:02d}__{r['word']}")
        L_s, R_s = fmt_terms_to_claim_LR(r["terms"])
        out.write(f"CLAIM {cid} DILATION {r['seed']}\n")
        out.write(f"  WORD_RAW {r['word']}\n")
        out.write(f"  HAS_EQ 1\n")
        out.write(f"  CLAIM_L {L_s}\n")
        out.write(f"  CLAIM_R {R_s}\n")
        out.write(f"END_CLAIM\n")
        n += 1
print(f"Wrote last6.claims ({n} claims with equations)")

# 4. confirmed_736.claims (from original confirmed_814.json minus corpus.jsonl, WORD_RAW, HAS_EQ 0)
corpus_set = {json.loads(l)["word"] for l in open("/workspace/research/coefficient-patterns/corpus.jsonl") if l.strip()}
c814 = json.load(open("/workspace/research/coefficient-patterns/confirmed_814.json"))
rem = [r for r in c814 if r["word"] not in corpus_set]
rem.sort(key=lambda r: (r.get("depth", 99), r["word"]))
with open(f"{OUT}/confirmed_736.claims", "w") as out:
    for i, r in enumerate(rem):
        cid = sanitize_token(f"conf_{i:03d}__{r['word']}")
        out.write(f"CLAIM {cid} DILATION {r['seed']}\n")
        out.write(f"  WORD_RAW {r['word']}\n")
        out.write(f"  HAS_EQ 0\n")
        out.write(f"END_CLAIM\n")
print(f"Wrote confirmed_736.claims ({len(rem)} word claims)")

# 5. universality.claims (from original structure-universality/results.jsonl, WORD_OPS, HAS_EQ 0)
with open("/workspace/research/structure-universality/results.jsonl") as f, open(f"{OUT}/universality.claims", "w") as out:
    n = 0
    for line in f:
        if not line.strip(): continue
        r = json.loads(line)
        sub = r["subfamily"]
        words = r.get("words") or []
        if not words: continue
        mode = "MAHLER 2" if r["family"] == "C" else "DILATION"
        for wrec in words:
            w = wrec["word"]
            cid = sanitize_token(f"{sub}__" + "_".join(w))
            ops_s = " ".join(sanitize_token(op) for op in w)
            out.write(f"CLAIM {cid} {mode} {sanitize_token(sub)}\n")
            out.write(f"  WORD_OPS {len(w)} {ops_s}\n")
            out.write(f"  HAS_EQ 0\n")
            out.write(f"END_CLAIM\n")
            n += 1
print(f"Wrote universality.claims ({n} word claims)")

# 6. modular_bridge.claims (from original modular-bridge/results.jsonl, WORD_OPS, HAS_EQ 0)
with open("/workspace/research/modular-bridge/results.jsonl") as f, open(f"{OUT}/modular_bridge.claims", "w") as out:
    n = 0
    for line in f:
        if not line.strip(): continue
        r = json.loads(line)
        obj = r["object"]
        for wrec in r["words"]:
            w = wrec["word"]
            cid = sanitize_token(f"{obj}__" + "_".join(w))
            ops_s = " ".join(sanitize_token(op) for op in w)
            out.write(f"CLAIM {cid} DILATION {sanitize_token(obj)}\n")
            out.write(f"  WORD_OPS {len(w)} {ops_s}\n")
            out.write(f"  HAS_EQ 0\n")
            out.write(f"END_CLAIM\n")
            n += 1
print(f"Wrote modular_bridge.claims ({n} word claims)")
