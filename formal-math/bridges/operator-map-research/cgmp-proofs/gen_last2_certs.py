#!/usr/bin/env python3
"""Generate operator certificates for the final 2 last6 words using one-shot D^2 elimination
(B = D^2, A = D^2 - 1) and modular/CRT nullspace."""
import json
import sys
import time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")
import ore_engine_v2 as oe2
import last6_solver as l6
import cert_gen_lib as cgl
import gen_retry27_certs as gr

cgl.left_nullvector_sympy = l6.modular_left_nullvector
cgl.elim_right_one_minus_Sq_cert = gr.elim_right_one_minus_Sq_mixed_cert

def elim_right_D2_cert(L: oe2.OreOp, R: oe2.ExpRat):
    scales01 = sorted({a for (i, a) in L.terms if i <= 1})
    cols = [(0, a) for a in scales01] + [(1, a) for a in scales01]
    E_sym = sp.Symbol("E")
    br = oe2.base_exp_rate(L.rates() | R.rates())
    L_list = [L]
    R_list = [R]
    rows = [[L.terms.get((i, a), oe2.ExpRat.zero()).to_sympy(E_sym, br) for (i, a) in cols]]
    for m in range(1, len(cols) + 2):
        L_list.append(L_list[-1].left_mul_D())
        R_list.append(R_list[-1].deriv())
        rows.append([L_list[-1].terms.get((i, a), oe2.ExpRat.zero()).to_sympy(E_sym, br) for (i, a) in cols])
        if len(rows) >= 3:
            nv = l6.modular_left_nullvector(rows, E_sym)
            if nv is not None:
                Q_terms = {}
                QL = oe2.OreOp()
                QR = oe2.ExpRat.zero()
                for k, qk in enumerate(nv):
                    if qk != 0:
                        q_er = oe2.ExpRat.from_sympy(qk, E_sym, br)
                        Q_terms[(k, Fraction(1))] = q_er
                        QL = QL + L_list[k].left_mul_expr(q_er)
                        QR = QR + (q_er * R_list[k])
                assert all(i >= 2 for (i, _) in QL.terms)
                L_tilde = oe2.OreOp({(i - 2, a): c for (i, a), c in QL.terms.items()})
                return oe2.OreOp(Q_terms), L_tilde, QR
    raise RuntimeError("elim_right_D2_cert failed")

skips = json.load(open("/workspace/research/cgmp-proofs/logs/last6_skipped.json"))
D2_op = oe2.OreOp({(2, Fraction(1)): oe2.ExpRat.const(1)})
D2m1_op = oe2.OreOp({(2, Fraction(1)): oe2.ExpRat.const(1), (0, Fraction(1)): oe2.ExpRat.const(-1)})

with open("/workspace/research/cgmp-proofs/certs/last6.cert", "a") as out:
    for r in skips:
        t0 = time.time()
        cid, word_str = r["id"], r["word"]
        seed, ops = oe2.parse_word(word_str)
        L0, R0, is_ogf, beta = oe2.seed_eq(seed)
        assert len(ops) == 2 and ops[1] == "Fix:J2" and not is_ogf and beta == 0
        L1, R1, is_ogf, beta, st1 = cgl.step_v2_cert(L0, R0, is_ogf, beta, ops[0])
        Q2, Lt2, R2 = elim_right_D2_cert(L1, R1)
        Lf = Lt2.compose(D2m1_op)
        all_steps = st1 + [("Fix:J2_D2", D2_op, D2m1_op, Q2, Lt2, Lf, R2)]
        cgl.write_dil_cert(out, cid, seed, L0, R0, all_steps, Lf, R2)
        print(f"Generated {cid} ({word_str}) in {int(time.time()-t0)}s", flush=True)

json.dump([], open("/workspace/research/cgmp-proofs/logs/last6_skipped.json", "w"), indent=2)
print("ALL 6/6 last6 certificates complete!")
