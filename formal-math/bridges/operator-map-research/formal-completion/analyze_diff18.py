#!/usr/bin/env python3
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")

from ore_engine_v2 import x, ExpRat, OreOp, frac_to_sp

def parse_frac(s):
    return Fraction(s)

class TokenStream:
    def __init__(self, tokens):
        self.toks = tokens
        self.i = 0
    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

def read_poly(ts):
    deg = int(ts.next())
    if deg < 0:
        return sp.Integer(0)
    expr = sp.Integer(0)
    for k in range(deg + 1):
        c = frac_to_sp(parse_frac(ts.next()))
        if c != 0:
            expr += c * x**k
    return sp.expand(expr)

def read_rat(ts):
    assert ts.next() == 'N'
    num = read_poly(ts)
    assert ts.next() == 'D'
    den = read_poly(ts)
    return sp.cancel(num / den)

def read_er(ts):
    n = int(ts.next())
    terms = {}
    for _ in range(n):
        r = parse_frac(ts.next())
        v = read_rat(ts)
        if v != 0:
            terms[r] = v
    return ExpRat(terms)

def read_dil_op(ts):
    n = int(ts.next())
    terms = {}
    for _ in range(n):
        d_ord = int(ts.next())
        dil = parse_frac(ts.next())
        er = read_er(ts)
        if not er.is_zero():
            terms[(d_ord, dil)] = er
    return OreOp(terms)

def load_certs(path):
    res = {}
    cur_id = None
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("CERT "):
                cur_id = s.split()[1]
                res[cur_id] = {}
            elif s.startswith("FINAL_L "):
                ts = TokenStream(s.split()[1:])
                res[cur_id]['L'] = read_dil_op(ts)
            elif s.startswith("FINAL_R "):
                ts = TokenStream(s.split()[1:])
                res[cur_id]['R'] = read_er(ts)
    return res

def load_claims(path):
    res = {}
    cur_id = None
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("CLAIM "):
                cur_id = s.split()[1]
                res[cur_id] = {}
            elif s.startswith("CLAIM_L "):
                ts = TokenStream(s.split()[1:])
                res[cur_id]['L'] = read_dil_op(ts)
            elif s.startswith("CLAIM_R "):
                ts = TokenStream(s.split()[1:])
                res[cur_id]['R'] = read_er(ts)
    return res

diff_ids = [
    "saved_close_03__Fix(cantor_ogf_J_S_2)",
    "saved_close_05__Fix(cantor_ogf_J_S_1/2)",
    "saved_close_07__Fix(cantor_ogf_J+J_S_1/2)",
    "saved_close_08__Fix(cantor_ogf_J_S_1/3)",
    "saved_close_10__Fix(cantor_ogf_J_S_2/3)",
    "saved_close_12__Fix(cantor_ogf_J+J_S_1/3)",
    "saved_close_13__Fix(cantor_ogf_Jq_1/3_S_1/3)",
    "saved_close_17__Fix(cantor_ogf_Jq_1/3_S_1/3^2)",
    "saved_close_18__Fix(takagi_egf_J2_S_1/2)",
    "saved_close_21__Fix(Fix(cantor_egf_Jq_1/3)_J)",
    "saved_close_22__Fix(cantor_ogf_Jq_1/2)",
    "sampled_33__D(cantor_ogf)",
    "sampled_52__Fix(cantor_ogf_J)",
    "sampled_55__Fix(cantor_ogf_Jq_1/3)",
    "sampled_64__D(Jq_1/3(takagi_egf))",
    "sampled_67__Fix(Fix(cantor_egf_Mx)_J)",
    "sampled_71__Fix(Fix(takagi_egf_J)_J)",
    "sampled_77__Fix(Fix(takagi_egf_J)_J_S_1/3)",
]

certs = load_certs("/workspace/research/cgmp-proofs/certs/corpus_78.cert")
claims = load_claims("/workspace/research/cgmp-proofs/certs/corpus_78.claims")

def op_info(op):
    ords = [k[0] for k in op.terms]
    dils = sorted(set(k[1] for k in op.terms))
    return (min(ords) if ords else -1, max(ords) if ords else -1, len(op.terms), [str(d) for d in dils])

for cid in diff_ids:
    pL, pR = certs[cid]['L'], certs[cid]['R']
    cL, cR = claims[cid]['L'], claims[cid]['R']
    print(f"{cid}")
    print(f"  PROVED: ord={op_info(pL)[:2]} terms={op_info(pL)[2]} dils={op_info(pL)[3]} R_zero={pR.is_zero()}")
    print(f"  STORED: ord={op_info(cL)[:2]} terms={op_info(cL)[2]} dils={op_info(cL)[3]} R_zero={cR.is_zero()}")
