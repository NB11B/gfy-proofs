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
                res[cur_id] = {'steps': []}
            elif s.startswith("FINAL_L "):
                res[cur_id]['L'] = read_dil_op(TokenStream(s.split()[1:]))
            elif s.startswith("FINAL_R "):
                res[cur_id]['R'] = read_er(TokenStream(s.split()[1:]))
            elif s.startswith("SEED_L "):
                res[cur_id]['SEED_L'] = read_dil_op(TokenStream(s.split()[1:]))
            elif s.startswith("SEED_R "):
                res[cur_id]['SEED_R'] = read_er(TokenStream(s.split()[1:]))
            elif s.startswith("STEP "):
                res[cur_id]['steps'].append({'header': s})
            elif s.startswith("B "):
                res[cur_id]['steps'][-1]['B'] = read_dil_op(TokenStream(s.split()[1:]))
            elif s.startswith("A "):
                res[cur_id]['steps'][-1]['A'] = read_dil_op(TokenStream(s.split()[1:]))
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
                res[cur_id]['L'] = read_dil_op(TokenStream(s.split()[1:]))
            elif s.startswith("CLAIM_R "):
                res[cur_id]['R'] = read_er(TokenStream(s.split()[1:]))
    return res

def apply_er(op, er):
    """Apply OreOp (sum c_{d,a} S_a D^d) to ExpRat er."""
    if er.is_zero():
        return ExpRat({})
    # Precompute D^d(er) up to max_d
    max_d = max((k[0] for k in op.terms), default=0)
    derivs = [er]
    for _ in range(max_d):
        prev = derivs[-1]
        nt = {}
        for r, v in prev.terms.items():
            dv = sp.cancel(sp.diff(v, x) + frac_to_sp(r) * v)
            if dv != 0:
                nt[r] = dv
        derivs.append(ExpRat(nt))
    acc = ExpRat({})
    for (d, a), coeff in op.terms.items():
        # S_a(D^d(er)): replace x -> a*x, r -> a*r
        dd = derivs[d]
        a_sp = frac_to_sp(a)
        dil_terms = {}
        for r, v in dd.terms.items():
            nv = sp.cancel(v.subs(x, a_sp * x))
            if nv != 0:
                dil_terms[r * a] = nv
        dil_er = ExpRat(dil_terms)
        # Multiply coeff * dil_er
        prod_terms = {}
        for r1, v1 in coeff.terms.items():
            for r2, v2 in dil_er.terms.items():
                r = r1 + r2
                prod_terms[r] = sp.cancel(prod_terms.get(r, 0) + v1 * v2)
        prod_er = ExpRat({r: v for r, v in prod_terms.items() if v != 0})
        # Add to acc
        acc_terms = dict(acc.terms)
        for r, v in prod_er.terms.items():
            acc_terms[r] = sp.cancel(acc_terms.get(r, 0) + v)
        acc = ExpRat({r: v for r, v in acc_terms.items() if v != 0})
    return acc

def er_div_if_exact(num_er, den_er):
    if num_er.is_zero():
        return ExpRat({})
    if den_er.is_zero():
        return None
    num_rates = sorted(num_er.terms.keys())
    den_rates = sorted(den_er.terms.keys())
    rem = dict(num_er.terms)
    quot = {}
    d_max = den_rates[-1]
    d_lead = den_er.terms[d_max]
    for _ in range(50):
        rem = {r: sp.cancel(v) for r, v in rem.items() if sp.cancel(v) != 0}
        if not rem:
            return ExpRat(quot)
        r_max = max(rem.keys())
        q_rate = r_max - d_max
        if q_rate < num_rates[0] - den_rates[0]:
            return None
        q_val = sp.cancel(rem[r_max] / d_lead)
        quot[q_rate] = sp.cancel(quot.get(q_rate, 0) + q_val)
        for dr, dv in den_er.terms.items():
            nr = q_rate + dr
            rem[nr] = sp.cancel(rem.get(nr, 0) - q_val * dv)
    return None

def try_left_div_D(stored_L, stored_R, proved_L, proved_R):
    p_max_d = max(k[0] for k in proved_L.terms)
    s_max_d = max(k[0] for k in stored_L.terms)
    if s_max_d < p_max_d:
        return None
    p_dils = [k[1] for k in proved_L.terms if k[0] == p_max_d]
    a_lead = Fraction(1) if Fraction(1) in p_dils else p_dils[0]
    p_lead = proved_L.terms[(p_max_d, a_lead)]

    rem_L = stored_L
    C_terms = {}
    for deg in range(s_max_d - p_max_d, -1, -1):
        target_d = p_max_d + deg
        rem_coeff = rem_L.terms.get((target_d, a_lead), ExpRat({}))
        if rem_coeff.is_zero():
            continue
        factor = ExpRat({r: sp.cancel(v * frac_to_sp(a_lead)**deg) for r, v in p_lead.terms.items()})
        c_deg = er_div_if_exact(rem_coeff, factor)
        if c_deg is None:
            return None
        C_terms[(deg, Fraction(1))] = c_deg
        monom = OreOp({(deg, Fraction(1)): c_deg})
        prod = monom.compose(proved_L)
        new_terms = dict(rem_L.terms)
        for k, v in prod.terms.items():
            nv = (new_terms[k] - v) if k in new_terms else (-v)
            if nv.is_zero():
                new_terms.pop(k, None)
            else:
                new_terms[k] = nv
        rem_L = OreOp(new_terms)
    if rem_L.terms:
        return None
    C = OreOp(C_terms)
    CR = apply_er(C, proved_R)
    diff_R = stored_R - CR
    if not diff_R.is_zero():
        return ("L_ONLY", C, diff_R)
    return ("EXACT", C)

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

exact_count = 0
remaining = []
for cid in diff_ids:
    pL, pR = certs[cid]['L'], certs[cid]['R']
    cL, cR = claims[cid]['L'], claims[cid]['R']
    res = try_left_div_D(cL, cR, pL, pR)
    if res is not None and res[0] == "EXACT":
        exact_count += 1
        C = res[1]
        print(f"[EXACT C*PROVED=STORED] {cid} | C_terms={len(C.terms)} C_ord={max(k[0] for k in C.terms)}")
    elif res is not None:
        print(f"[L_ONLY] {cid} | R_diff_nonzero")
        remaining.append(cid)
    else:
        print(f"[NOT pure K<D>] {cid}")
        remaining.append(cid)
print(f"Total exact K<D> left multiples: {exact_count}/18, remaining: {len(remaining)}")
