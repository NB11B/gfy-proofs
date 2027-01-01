#!/usr/bin/env python3
"""Generate exact pushforward certificates for all 18 previously-DIFF corpus equations,
and a complete 78/78 matching corpus certificate file, for verification in C'."""
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")
sys.path.insert(0, "/workspace/research/formal-completion")

from ore_engine_v2 import x, ExpRat, OreOp, frac_to_sp
from cert_gen_lib import fmt_dil_op, fmt_er
from solve_diff18 import (
    load_certs, load_claims, try_left_div_D, apply_er, diff_ids, read_dil_op, read_er, TokenStream
)
from solve_rem6 import right_div_by_A

def parse_full_cert_blocks(path):
    blocks = {}
    order = []
    cur_id = None
    cur_lines = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("CERT "):
                cur_id = s.split()[1]
                cur_lines = [line.rstrip("\n")]
                order.append(cur_id)
            elif s == "END_CERT":
                cur_lines.append(line.rstrip("\n"))
                blocks[cur_id] = cur_lines
                cur_id = None
            elif cur_id is not None:
                cur_lines.append(line.rstrip("\n"))
    return order, blocks

def parse_full_claim_blocks(path):
    blocks = {}
    cur_id = None
    cur_lines = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if s.startswith("CLAIM "):
                cur_id = s.split()[1]
                cur_lines = [line.rstrip("\n")]
            elif s == "END_CLAIM":
                cur_lines.append(line.rstrip("\n"))
                blocks[cur_id] = cur_lines
                cur_id = None
            elif cur_id is not None:
                cur_lines.append(line.rstrip("\n"))
    return blocks

order, cert_blocks = parse_full_cert_blocks("/workspace/research/cgmp-proofs/certs/corpus_78.cert")
claim_blocks = parse_full_claim_blocks("/workspace/research/cgmp-proofs/certs/corpus_78.claims")
certs = load_certs("/workspace/research/cgmp-proofs/certs/corpus_78.cert")
claims = load_claims("/workspace/research/cgmp-proofs/certs/corpus_78.claims")

def rewrite_step1_block(lines, new_Q1, new_Lt1, new_L1, new_R1):
    out = []
    in_step1 = False
    for line in lines:
        s = line.strip()
        if s.startswith("STEP 1 "):
            in_step1 = True
            out.append(line)
        elif in_step1 and s == "END_STEP":
            in_step1 = False
            out.append(line)
        elif in_step1 and s.startswith("Q "):
            out.append("    Q " + fmt_dil_op(new_Q1))
        elif in_step1 and s.startswith("L_TILDE "):
            out.append("    L_TILDE " + fmt_dil_op(new_Lt1))
        elif in_step1 and s.startswith("L_NEXT "):
            out.append("    L_NEXT " + fmt_dil_op(new_L1))
        elif in_step1 and s.startswith("R_NEXT "):
            out.append("    R_NEXT " + fmt_er(new_R1))
        elif s.startswith("FINAL_L "):
            out.append("  FINAL_L " + fmt_dil_op(new_L1))
        elif s.startswith("FINAL_R "):
            out.append("  FINAL_R " + fmt_er(new_R1))
        else:
            out.append(line)
    return out

def extract_step_ops(lines):
    steps = []
    cur = None
    for line in lines:
        s = line.strip()
        if s.startswith("STEP "):
            cur = {}
            steps.append(cur)
        elif cur is not None:
            for key in ("B", "A", "Q", "L_TILDE", "L_NEXT"):
                if s.startswith(key + " "):
                    cur[key] = read_dil_op(TokenStream(s.split()[1:]))
            if s.startswith("R_NEXT "):
                cur["R_NEXT"] = read_er(TokenStream(s.split()[1:]))
    return steps

new_blocks_18 = {}
summary = []

for cid in diff_ids:
    pL, pR = certs[cid]['L'], certs[cid]['R']
    cL, cR = claims[cid]['L'], claims[cid]['R']
    steps = extract_step_ops(cert_blocks[cid])
    assert len(steps) == 2
    res = try_left_div_D(cL, cR, pL, pR)
    if res is not None and res[0] == "EXACT":
        C = res[1]
        new_Q1 = C.compose(steps[1]['Q'])
        new_Lt1 = C.compose(steps[1]['L_TILDE'])
        new_blocks_18[cid] = rewrite_step1_block(cert_blocks[cid], new_Q1, new_Lt1, cL, cR)
        summary.append((cid, "LEFT_MULTIPLE", len(C.terms), max(k[0] for k in C.terms)))
    else:
        A1 = steps[1]['A']
        B1 = steps[1]['B']
        L0 = steps[0]['L_NEXT']
        R0 = steps[0]['R_NEXT']
        new_Lt1 = right_div_by_A(cL, A1)
        assert new_Lt1 is not None, f"Failed right_div A1 for {cid}"
        new_Q1 = right_div_by_A(new_Lt1.compose(B1), L0)
        assert new_Q1 is not None, f"Failed right_div L0 for {cid}"
        # Verify R
        chk_R = apply_er(new_Q1, R0)
        assert (cR - chk_R).is_zero(), f"R mismatch for {cid}"
        new_blocks_18[cid] = rewrite_step1_block(cert_blocks[cid], new_Q1, new_Lt1, cL, cR)
        summary.append((cid, "DIRECT_ORE_STEP1", len(new_Q1.terms), max(k[0] for k in new_Q1.terms)))

# Write corpus_18_proved.cert and .claims
with open("/workspace/research/formal-completion/corpus_18_proved.cert", "w") as f:
    for cid in diff_ids:
        f.write("\n".join(new_blocks_18[cid]) + "\n")

with open("/workspace/research/formal-completion/corpus_18_proved.claims", "w") as f:
    for cid in diff_ids:
        f.write("\n".join(claim_blocks[cid]) + "\n")

# Write corpus_78_all_match.cert
with open("/workspace/research/formal-completion/corpus_78_all_match.cert", "w") as f:
    for cid in order:
        blk = new_blocks_18.get(cid, cert_blocks[cid])
        f.write("\n".join(blk) + "\n")

for row in summary:
    print(f"  {row[1]:16s} | {row[0]} (terms={row[2]}, ord={row[3]})")
print(f"Generated 18/18 certificates.")
