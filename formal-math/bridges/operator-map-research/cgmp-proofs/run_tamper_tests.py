#!/usr/bin/env python3
"""Tamper control suite (17 tests) for check_modular and soundness-hardened check_certs.
Every tampered input MUST be rejected with a non-zero exit code."""
import os
import re
import subprocess
import sys
import tempfile

BASE = "/workspace/research/cgmp-proofs"
CHECK_MOD = os.path.join(BASE, "check_modular")
CHECK_CERTS = os.path.join(BASE, "check_certs")

def read_text(rel):
    with open(os.path.join(BASE, rel)) as f:
        return f.read()

def extract_block(text, start_kw, end_kw, match_substr):
    blocks = text.split(end_kw + "\n")
    for b in blocks:
        if match_substr in b and (start_kw + " ") in b:
            idx = b.index(start_kw + " ")
            return b[idx:].strip() + "\n" + end_kw + "\n"
    raise RuntimeError(f"Could not find {start_kw} matching {match_substr}")

def bump_first_int_after(text, marker):
    idx = text.find(marker)
    assert idx >= 0, f"Marker not found: {marker}"
    head = text[:idx + len(marker)]
    tail = text[idx + len(marker):]
    m = re.search(r'(N \d+ )(-?\d+)', tail)
    assert m, f"No poly coeff found after {marker}"
    old_val = int(m.group(2))
    new_val = old_val + 1 if old_val != -1 else 1
    new_tail = tail[:m.start(2)] + str(new_val) + tail[m.end(2):]
    return head + new_tail, f"{old_val} -> {new_val}"

def run_mod_test(tmpdir, name, content, desc):
    p = os.path.join(tmpdir, f"{name}.txt")
    with open(p, "w") as f:
        f.write(content)
    proc = subprocess.run([CHECK_MOD, p], capture_output=True, text=True)
    rejected = (proc.returncode != 0)
    reason = proc.stderr.strip().splitlines()[0] if proc.stderr.strip() else "no stderr"
    print(f"[{'PASS (REJECTED)' if rejected else 'FAIL (ACCEPTED!)'}] {name:36s} rc={proc.returncode} | {desc} | {reason}")
    return rejected

def run_cert_test(tmpdir, name, cert_txt, claim_txt, desc, extra_args=None):
    pc = os.path.join(tmpdir, f"{name}.cert")
    pl = os.path.join(tmpdir, f"{name}.claims")
    with open(pc, "w") as f: f.write(cert_txt)
    with open(pl, "w") as f: f.write(claim_txt)
    cmd = [CHECK_CERTS] + (extra_args or []) + [pc, pl]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    rejected = (proc.returncode != 0)
    reason = proc.stderr.strip().splitlines()[0] if proc.stderr.strip() else "no stderr"
    print(f"[{'PASS (REJECTED)' if rejected else 'FAIL (ACCEPTED!)'}] {name:36s} rc={proc.returncode} | {desc} | {reason}")
    return rejected

mod_txt = read_text("certs/modular_odes.txt")
corpus_cert = read_text("certs/corpus_78.cert")
corpus_clm  = read_text("certs/corpus_78.claims")
open_cert   = read_text("certs/open_123.cert")
open_clm    = read_text("certs/open_123.claims")
univ_cert   = read_text("certs/universality.cert")
univ_clm    = read_text("certs/universality.claims")
modbr_cert  = read_text("certs/modular_bridge.cert")
modbr_clm   = read_text("certs/modular_bridge.claims")

passed = 0
total = 0

with tempfile.TemporaryDirectory(prefix="cgmp_tamper_") as tmpdir:
    # ---- Part 1 (check_modular): 6 tests ----
    t01 = mod_txt.replace("COEFF 0 0 5\n", "COEFF 0 0 6\n", 1)
    t02 = mod_txt.replace("COEFF 0 1 -90 320\n", "COEFF 0 1 -91 320\n", 1)
    idx_e2 = mod_txt.index("MODULE_ODE E2 ")
    t03 = mod_txt[:idx_e2] + mod_txt[idx_e2:].replace("GAUGE NUM 0 1 DEN 1 -2 2", "GAUGE NUM 0 -1 DEN 1 -2 2", 1)
    t04 = mod_txt.replace("-3359232 1399680", "-3359231 1399680", 1)
    t05 = mod_txt.replace("INHOM_RHS 0 1/24", "INHOM_RHS 0 1/23", 1)
    t06 = mod_txt.replace("HOM_COEFF 1 1 -249 320", "HOM_COEFF 1 1 -250 320", 1)

    for nm, txt, dsc in [
        ("T01_hypergeom_y_coeff_off_by_1", t01, "y_E4_quarter c0: 5 -> 6"),
        ("T02_E4_wrong_but_plausible_ode", t02, "E4 c0: -90+320t -> -91+320t"),
        ("T03_E2_gauge_sign_flip",         t03, "E2 gauge: -1/(2(1-t)) -> +1/(2(1-t))"),
        ("T04_Delta_order13_coeff_bump",   t04, "Delta c0: -3359232 -> -3359231"),
        ("T05_Sigma1_inhom_rhs_wrong",     t05, "Sigma1 RHS: 1/24 -> 1/23"),
        ("T06_Sigma1_hom_coeff_wrong",     t06, "Sigma1_hom c1: -249 -> -250"),
    ]:
        total += 1
        if run_mod_test(tmpdir, nm, txt, dsc): passed += 1

    # ---- Part 2 (check_certs): 11 tests ----
    c_elim = extract_block(corpus_cert, "CERT", "END_CERT", "sampled_26__D(cantor_egf)")
    l_elim = extract_block(corpus_clm,  "CLAIM", "END_CLAIM", "sampled_26__D(cantor_egf)")

    c_tak  = extract_block(corpus_cert, "CERT", "END_CERT", "saved_close_00__J(Mx(J12(takagi_ogf)))")
    l_tak  = extract_block(corpus_clm,  "CLAIM", "END_CLAIM", "saved_close_00__J(Mx(J12(takagi_ogf)))")

    c_mbr  = extract_block(modbr_cert, "CERT", "END_CERT", "M2_E4__D ")
    l_mbr  = extract_block(modbr_clm,  "CLAIM", "END_CLAIM", "M2_E4__D ")

    c_mah_d = extract_block(univ_cert, "CERT", "END_CERT", "C1_thue_morse__D ")
    l_mah_d = extract_block(univ_clm,  "CLAIM", "END_CLAIM", "C1_thue_morse__D ")

    c_mah_s = extract_block(univ_cert, "CERT", "END_CERT", "C2_lacunary_sum_x_2n__sigma ")
    l_mah_s = extract_block(univ_clm,  "CLAIM", "END_CLAIM", "C2_lacunary_sum_x_2n__sigma ")

    t07, ch07 = bump_first_int_after(c_elim, "    Q ")
    t08, ch08 = bump_first_int_after(c_elim, "    L_TILDE ")
    t09, ch09 = bump_first_int_after(c_elim, "    L_NEXT ")
    t10, ch10 = bump_first_int_after(c_tak,  "    R_NEXT ")
    t11, ch11 = bump_first_int_after(c_mbr,  "  FINAL_L ")
    t12, ch12 = bump_first_int_after(c_mah_d, "    Q ")
    t13, ch13 = bump_first_int_after(c_mah_s, "    L_NEXT ")
    t14 = re.sub(r'    Q [^\n]+', '    Q 0', c_elim, count=1)
    t14 = re.sub(r'    L_TILDE [^\n]+', '    L_TILDE 0', t14, count=1)

    for nm, ct, cl, dsc, ex in [
        ("T07_dil_corpus_flip_Q",          t07, l_elim, f"DILATION Q coeff {ch07}", None),
        ("T08_dil_corpus_flip_L_TILDE",    t08, l_elim, f"DILATION L_TILDE coeff {ch08}", None),
        ("T09_dil_corpus_flip_L_NEXT",     t09, l_elim, f"DILATION L_NEXT coeff {ch09}", None),
        ("T10_dil_takagi_flip_R_NEXT",     t10, l_tak,  f"Takagi R_NEXT coeff {ch10}", None),
        ("T11_dil_modbridge_flip_FINAL_L", t11, l_mbr,  f"E4 D FINAL_L coeff {ch11}", None),
        ("T12_mahler_flip_Q",              t12, l_mah_d, f"Thue-Morse MAHLER Q coeff {ch12}", None),
        ("T13_mahler_flip_L_NEXT",         t13, l_mah_s, f"Lacunary MAHLER sigma L_NEXT {ch13}", None),
        ("T14_zero_Q_forgery",             t14, l_elim,  "Q=0, L_TILDE=0 trivial forgery", None),
    ]:
        total += 1
        if run_cert_test(tmpdir, nm, ct, cl, dsc, ex): passed += 1

    # ---- NEW Soundness Tamper Tests (a), (b), (c) ----
    # T15 (a): Forged seed that STILL satisfies every algebraic step identity!
    # Take D1_exp__J (L0 = D - 1, R0 = 0, step J: B=1, A=D, Q=1, L_tilde=L0, L_next=L0*D)
    # Replace L0 = D - 1 with forged L0' = D - 2, and update L_tilde, L_next, FINAL_L accordingly!
    c_exp_j = extract_block(univ_cert, "CERT", "END_CERT", "D1_exp__J ")
    l_exp_j = extract_block(univ_clm,  "CLAIM", "END_CLAIM", "D1_exp__J ")
    t15 = c_exp_j.replace("N 0 -1 D 0 1", "N 0 -2 D 0 1")  # updates SEED_L, L_TILDE, L_NEXT, FINAL_L consistently!
    assert t15 != c_exp_j
    total += 1
    if run_cert_test(tmpdir, "T15_forged_seed_consistent_steps", t15, l_exp_j,
                     "D1_exp seed forged (D-1 -> D-2) with all steps valid"):
        passed += 1

    # T16 (b): Swapped B/A that STILL satisfy Q*L == L_tilde*B, L_next == L_tilde*A, R_next == Q(R)
    # Take D1_exp__J (claimed word is J, so A should be D), replace A=D with A=1 (identity!)
    # and set L_NEXT = L_TILDE = SEED_L, FINAL_L = SEED_L! Every algebraic identity holds,
    # ONLY C-derived step semantics (steps.c) catches that A != D for J!
    m_seed = re.search(r'  SEED_L ([^\n]+)', c_exp_j)
    seed_op_s = m_seed.group(1)
    id_op_s = "1 0 1 1 0 N 0 1 D 0 1"
    t16 = (
        "CERT D1_exp__J DILATION D1_exp 1\n"
        f"  SEED_L {seed_op_s}\n"
        "  SEED_R 0\n"
        "  STEP 0 J\n"
        f"    B {id_op_s}\n"
        f"    A {id_op_s}\n"
        f"    Q {id_op_s}\n"
        f"    L_TILDE {seed_op_s}\n"
        f"    L_NEXT {seed_op_s}\n"
        "    R_NEXT 0\n"
        "  END_STEP\n"
        f"  FINAL_L {seed_op_s}\n"
        "  FINAL_R 0\n"
        "END_CERT\n"
    )
    total += 1
    if run_cert_test(tmpdir, "T16_swapped_BA_valid_identities", t16, l_exp_j,
                     "J step swapped to A=1 with all Ore identities valid"):
        passed += 1

    # T17 (c): Valid proof whose FINAL_L differs from stored CLAIM_L (--require-claim-match rejects!)
    c_o0 = extract_block(open_cert, "CERT", "END_CERT", "open123_000__")
    l_o0 = extract_block(open_clm,  "CLAIM", "END_CLAIM", "open123_000__")
    l_o0_tampered, ch17 = bump_first_int_after(l_o0, "  CLAIM_L ")
    total += 1
    if run_cert_test(tmpdir, "T17_final_differs_from_claim", c_o0, l_o0_tampered,
                     f"CLAIM_L perturbed ({ch17}), --require-claim-match", ["--require-claim-match"]):
        passed += 1

print(f"TAMPER SUMMARY: {passed}/{total} REJECTED AS EXPECTED")
sys.exit(0 if passed == total else 1)
