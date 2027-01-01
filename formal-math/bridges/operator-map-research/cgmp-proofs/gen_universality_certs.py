#!/usr/bin/env python3
"""Generate operator certificates for all 352 structure-universality words (Families A-E)."""
import json
from fractions import Fraction
import sympy as sp
from cert_gen_lib import (
    x, ExpRat, OreOp, MahlerOreOp,
    step_v2_cert, step_mahler_cert, write_dil_cert, write_mah_cert,
)

q = Fraction(1, 2)
sq = sp.Rational(1, 2)

def make_euler_op(primes):
    L = OreOp({(0, Fraction(1)): ExpRat.const(1)})
    for p in primes:
        fac = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, Fraction(1, p)): ExpRat.const(sp.Rational(-1, p * p))})
        L = L.compose(fac)
    Dm1 = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)})
    return Dm1.compose(L)

DIL_SEEDS = {
    # Family A
    "A1_unequal_cantor_p1_3": (
        OreOp({
            (0, Fraction(1)): ExpRat.const(1),
            (0, Fraction(1, 3)): ExpRat({Fraction(0): sp.Rational(-1, 3), Fraction(2, 3): sp.Rational(-2, 3)}),
        }),
        ExpRat.zero(),
    ),
    "A2_incommensurate_IFS_1_2_and_1_3": (
        OreOp({
            (0, Fraction(1)): ExpRat.const(1),
            (0, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 2)),
            (0, Fraction(1, 3)): ExpRat({Fraction(2, 3): sp.Rational(-1, 2)}),
        }),
        ExpRat.zero(),
    ),
    "A3_weierstrass_ps_analog": (
        OreOp({
            (2, Fraction(1)): ExpRat.const(1),
            (0, Fraction(1)): ExpRat.const(1),
            (2, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 8)),
            (0, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 2)),
        }),
        ExpRat.zero(),
    ),
    "A4_derham_lebesgue_p1_3": (
        OreOp({
            (0, Fraction(1)): ExpRat.const(1),
            (0, Fraction(1, 2)): ExpRat({Fraction(0): sp.Rational(-1, 3), Fraction(1, 2): sp.Rational(-2, 3)}),
        }),
        ExpRat.zero(),
    ),
    # Family B
    "B1_bivariate_partition_P_x_q": (
        OreOp({(0, Fraction(1)): ExpRat.const(1 - sq * x), (0, q): ExpRat.const(-1)}),
        ExpRat.zero(),
    ),
    "B2_partial_jacobi_theta": (
        OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-x)}),
        ExpRat.const(1),
    ),
    "B3a_rogers_ramanujan_G": (
        OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1), (0, q * q): ExpRat.const(-sq * x)}),
        ExpRat.zero(),
    ),
    "B3b_rogers_ramanujan_H": (
        OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1), (0, q * q): ExpRat.const(-(sq ** 2) * x)}),
        ExpRat.zero(),
    ),
    "B4a_q_exp_little_eq": (
        OreOp({(0, Fraction(1)): ExpRat.const(1 - x), (0, q): ExpRat.const(-1)}),
        ExpRat.zero(),
    ),
    "B4b_q_exp_big_Eq": (
        OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-(1 + x))}),
        ExpRat.zero(),
    ),
    # Family D
    "D1_exp": (
        OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)}),
        ExpRat.zero(),
    ),
    "D2_bessel_J0": (
        OreOp({(2, Fraction(1)): ExpRat.const(x), (1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(x)}),
        ExpRat.zero(),
    ),
    "D3_airy_Ai1": (
        OreOp({(2, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-x)}),
        ExpRat.zero(),
    ),
    "D4_hypergeom_2F1_half": (
        OreOp({(2, Fraction(1)): ExpRat.const(x * (1 - x)), (1, Fraction(1)): ExpRat.const(1 - 2 * x), (0, Fraction(1)): ExpRat.const(sp.Rational(-1, 4))}),
        ExpRat.zero(),
    ),
    "D5_legendre_nu_1_2": (
        OreOp({(2, Fraction(1)): ExpRat.const(1 - x ** 2), (1, Fraction(1)): ExpRat.const(-2 * x), (0, Fraction(1)): ExpRat.const(sp.Rational(3, 4))}),
        ExpRat.zero(),
    ),
    "D6a_central_binomial": (
        OreOp({(1, Fraction(1)): ExpRat.const(1 - 4 * x), (0, Fraction(1)): ExpRat.const(-2)}),
        ExpRat.zero(),
    ),
    "D6b_catalan": (
        OreOp({(1, Fraction(1)): ExpRat.const(x * (1 - 4 * x)), (0, Fraction(1)): ExpRat.const(1 - 2 * x)}),
        ExpRat.const(1),
    ),
    # Family E
    "E1a_smooth_2_3": (make_euler_op([2, 3]), ExpRat.zero()),
    "E1b_smooth_2_3_5": (make_euler_op([2, 3, 5]), ExpRat.zero()),
}

MAH_SEEDS = {
    "C1_thue_morse":        (MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 - x)}), sp.Integer(0)),
    "C2_lacunary_sum_x_2n": (MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): sp.Integer(-1)}), x),
    "C3_stern_diatomic":    (MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 + x + x ** 2)}), sp.Integer(0)),
    "C4_baum_sweet":        (MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -x, (0, 2): sp.Integer(-1)}), sp.Integer(0)),
    "C5_rudin_shapiro":     (MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 - x), (0, 2): -2 * x}), sp.Integer(0)),
}

out_path = "/workspace/research/cgmp-proofs/certs/universality.cert"
count_dil = 0
count_mah = 0
with open("/workspace/research/structure-universality/results.jsonl") as f, open(out_path, "w") as out:
    for line in f:
        rec = json.loads(line)
        sub = rec["subfamily"]
        words = rec.get("words") or []
        if not words:
            continue
        if sub in DIL_SEEDS:
            L0, R0 = DIL_SEEDS[sub]
            for wrec in words:
                word = wrec["word"]
                L, R = L0, R0
                all_steps = []
                for op in word:
                    L, R, _, _, st = step_v2_cert(L, R, False, Fraction(0), op)
                    all_steps.extend(st)
                cid = f"{sub}__" + "_".join(word)
                write_dil_cert(out, cid, sub, L0, R0, all_steps, L, R)
                count_dil += 1
        elif sub in MAH_SEEDS:
            L0, R0 = MAH_SEEDS[sub]
            for wrec in words:
                word = wrec["word"]
                L, R = L0, R0
                all_steps = []
                for op in word:
                    L, R, st = step_mahler_cert(L, R, op)
                    all_steps.extend(st)
                cid = f"{sub}__" + "_".join(word)
                write_mah_cert(out, cid, 2, sub, L0, R0, all_steps, L, R)
                count_mah += 1
        else:
            raise KeyError(f"Unknown subfamily {sub}")

print(f"Generated {count_dil} DILATION + {count_mah} MAHLER = {count_dil + count_mah} universality certs -> {out_path}")
