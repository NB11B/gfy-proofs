#!/usr/bin/env python3
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")
sys.path.insert(0, "/workspace/research/formal-completion")

from ore_engine_v2 import x, ExpRat, OreOp, frac_to_sp
from solve_diff18 import load_certs, load_claims, er_div_if_exact

certs = load_certs("/workspace/research/cgmp-proofs/certs/corpus_78.cert")
claims = load_claims("/workspace/research/cgmp-proofs/certs/corpus_78.claims")

def sub_ops(op1, op2):
    nt = dict(op1.terms)
    for k, v in op2.terms.items():
        nv = (nt[k] - v) if k in nt else (-v)
        if nv.is_zero():
            nt.pop(k, None)
        else:
            nt[k] = nv
    return OreOp(nt)

def right_div_by_A(target_L, A):
    """If target_L = L_tilde * A, solve for L_tilde by matching highest D-order terms (when A has a unique top D-order dilation a=1, or generally by linear solve over Q(x)[e^{rx}])."""
    a_max_d = max(k[0] for k in A.terms)
    t_max_d = max(k[0] for k in target_L.terms)
    if t_max_d < a_max_d:
        return None
    # Check dilations at a_max_d in A
    a_top_dils = sorted([k[1] for k in A.terms if k[0] == a_max_d])
    # If A has a single top dilation (like A = D - 1 or A = xD + 1) or multiple (like (1 - q S_q) D + ...)
    # Let's do descending D-order, and within each D-order, descending dilation!
    a_lead_dil = a_top_dils[-1]
    a_lead_er = A.terms[(a_max_d, a_lead_dil)]

    rem = target_L
    lt_terms = {}
    for d in range(t_max_d - a_max_d, -1, -1):
        # Collect dilations present in rem at D-order d + a_max_d
        # Notice: (c * S_b D^d) * (a_lead_er * S_{a_lead_dil} D^{a_max_d})
        # = c * S_b(D^d(a_lead_er * S_{a_lead_dil} ...))
        # The leading D-order term of (c * S_b D^d) * (p * S_a D^m) is:
        # c * a^d * S_b(p) * S_{b*a} D^{d+m}
        for _ in range(50):
            dils_here = sorted([k[1] for k in rem.terms if k[0] == d + a_max_d])
            if not dils_here:
                break
            t_dil = dils_here[-1]
            b = t_dil / a_lead_dil
            rem_er = rem.terms[(d + a_max_d, t_dil)]
            # S_b(a_lead_er) * a_lead_dil^d
            b_sp = frac_to_sp(b)
            a_sp = frac_to_sp(a_lead_dil)
            sb_er = ExpRat({r * b: sp.cancel(v.subs(x, b_sp * x) * a_sp**d) for r, v in a_lead_er.terms.items()})
            c_er = er_div_if_exact(rem_er, sb_er)
            if c_er is None:
                return None
            lt_terms[(d, b)] = c_er
            monom = OreOp({(d, b): c_er})
            rem = sub_ops(rem, monom.compose(A))
    if rem.terms:
        return None
    return OreOp(lt_terms)

rem6 = [
    "saved_close_13__Fix(cantor_ogf_Jq_1/3_S_1/3)",
    "saved_close_17__Fix(cantor_ogf_Jq_1/3_S_1/3^2)",
    "saved_close_21__Fix(Fix(cantor_egf_Jq_1/3)_J)",
    "saved_close_22__Fix(cantor_ogf_Jq_1/2)",
    "sampled_55__Fix(cantor_ogf_Jq_1/3)",
    "sampled_67__Fix(Fix(cantor_egf_Mx)_J)",
]

# Also load step 0 L_next from certs
def load_step0_L(path):
    res = {}
    cur_id = None
    in_step0 = False
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("CERT "):
                cur_id = s.split()[1]
                in_step0 = False
            elif s.startswith("STEP 0 "):
                in_step0 = True
            elif s.startswith("END_STEP"):
                in_step0 = False
            elif in_step0 and s.startswith("L_NEXT "):
                from solve_diff18 import read_dil_op, TokenStream
                res[cur_id] = read_dil_op(TokenStream(s.split()[1:]))
    return res

step0_Ls = load_step0_L("/workspace/research/cgmp-proofs/certs/corpus_78.cert")

for cid in rem6:
    c = certs[cid]
    cL = claims[cid]['L']
    A1 = c['steps'][1]['A']
    B1 = c['steps'][1]['B']
    L0 = step0_Ls[cid]
    lt1 = right_div_by_A(cL, A1)
    if lt1 is None:
        print(f"[NO right div by A1] {cid}")
        continue
    lhs = lt1.compose(B1)
    # Now check if lhs = Q1 * L0 (right-dividing lhs by L0!)
    q1 = right_div_by_A(lhs, L0)
    if q1 is not None:
        print(f"[DIRECT STEP-1 CERT FOUND!] {cid} | L_tilde1 terms={len(lt1.terms)}, Q1 terms={len(q1.terms)}")
    else:
        # Check if lhs = Q1 * SEED_L (maybe step 0 also differs!)
        print(f"[lt1 found ({len(lt1.terms)} terms), but lt1*B1 not right-divisible by step0 L_next] {cid}")
