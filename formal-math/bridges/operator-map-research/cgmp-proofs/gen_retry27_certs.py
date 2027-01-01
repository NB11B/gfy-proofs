#!/usr/bin/env python3
"""Retry the 27 skipped large words (21 open_123 + 6 last6) using last6_solver's
modular/CRT Cramer nullspace and mixed (D^m S_q^n) left-elimination.
At most 3 workers in parallel, 900s timeout per word."""
import io
import json
import signal
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")
import ore_engine_v2 as oe2
import last6_solver as l6
import cert_gen_lib as cgl

# Monkey-patch cert_gen_lib and ore_engine_v2 to use modular_left_nullvector (exact CRT!)
cgl.left_nullvector_sympy = l6.modular_left_nullvector
oe2.left_nullvector_sympy = l6.modular_left_nullvector

def elim_right_one_minus_Sq_mixed_cert(L: oe2.OreOp, R: oe2.ExpRat, q: Fraction, weight_q_pow: int = 0):
    """Mixed (D^m S_q^n) left-elimination returning (Q, L_tilde, R_tilde) with
    Q * L = L_tilde * (1 - q^{weight_q_pow} S_q) and R_tilde = Q(R)."""
    base_orbits = sorted({oe2._q_orbit_key(a, q)[0] for (_, a) in L.terms})
    K = len(base_orbits)
    r0 = max(i for (i, _) in L.terms)
    E_sym = sp.Symbol("E")

    S_L = [L]
    S_R = [R]
    for _ in range(K):
        S_L.append(S_L[-1].left_mul_S(q))
        S_R.append(S_R[-1].dilate(q))

    all_rts = set()
    for Ln in S_L:
        all_rts |= Ln.rates()
    for Rn in S_R:
        all_rts |= Rn.rates()
    br = oe2.base_exp_rate(all_rts)

    ops_list = []
    cur_L = list(S_L)
    cur_R = list(S_R)

    for m in range(K * r0 + 3):
        if m > 0:
            cur_L = [Op.left_mul_D() for Op in cur_L]
            cur_R = [Ro.deriv() for Ro in cur_R]
        for n in range(K + 1):
            ops_list.append((m, n, cur_L[n], cur_R[n]))

        max_r = r0 + m
        n_constraints = K * (max_r + 1)
        if len(ops_list) <= n_constraints:
            continue

        cols = [(i, b) for i in range(max_r + 1) for b in base_orbits]
        rows = []
        for _, _, Op, _ in ops_list:
            row = []
            for (i, base) in cols:
                s = sp.Integer(0)
                for (ii, a), er in Op.terms.items():
                    if ii != i:
                        continue
                    b, k_orb = oe2._q_orbit_key(a, q)
                    if b == base:
                        fac = oe2.frac_to_sp(q ** (-(i + weight_q_pow) * k_orb))
                        s += fac * er.to_sympy(E_sym, br)
                row.append(sp.cancel(s))
            rows.append(row)

        nv = l6.modular_left_nullvector(rows, E_sym)
        if nv is not None:
            # D^m S_q^n = (q^n)^m * S_{q^n} * D^m
            Q_terms = {}
            QL = oe2.OreOp()
            QR = oe2.ExpRat.zero()
            for idx, qk in enumerate(nv):
                if qk != 0:
                    m_i, n_i, Op_i, R_i = ops_list[idx]
                    q_er = oe2.ExpRat.from_sympy(qk, E_sym, br)
                    scale_fac = oe2.frac_to_sp((q ** n_i) ** m_i)
                    key = (m_i, q ** n_i)
                    term_er = q_er * scale_fac
                    if key in Q_terms:
                        Q_terms[key] = Q_terms[key] + term_er
                    else:
                        Q_terms[key] = term_er
                    QL = QL + Op_i.left_mul_expr(q_er)
                    QR = QR + (q_er * R_i)

            L_tilde_terms = {}
            by_orb = defaultdict(dict)
            for (i, a), er in QL.terms.items():
                b, k_orb = oe2._q_orbit_key(a, q)
                by_orb[(i, b)][k_orb] = er
            for (i, b), kmap in by_orb.items():
                kmin, kmax = min(kmap), max(kmap)
                cq = oe2.frac_to_sp(q ** (i + weight_q_pow))
                B_prev = oe2.ExpRat.zero()
                for k_orb in range(kmin, kmax + 1):
                    Ck = kmap.get(k_orb, oe2.ExpRat.zero())
                    Bk = Ck + (B_prev * cq)
                    if k_orb < kmax:
                        if not Bk.is_zero():
                            L_tilde_terms[(i, b * (q ** k_orb))] = Bk
                    else:
                        assert Bk.is_zero(), f"Right division remainder nonzero at k={k_orb}!"
                    B_prev = Bk
            return oe2.OreOp(Q_terms), oe2.OreOp(L_tilde_terms), QR

    raise RuntimeError("elim_right_one_minus_Sq_mixed_cert did not find nullvector")

class WordTimeout(Exception):
    pass

def _alarm(signum, frame):
    raise WordTimeout("timeout")

def worker(args):
    ds, cid, word_str, use_mixed, timeout_s = args
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(timeout_s)
    orig_elim = cgl.elim_right_one_minus_Sq_cert
    if use_mixed:
        cgl.elim_right_one_minus_Sq_cert = elim_right_one_minus_Sq_mixed_cert
    t0 = time.time()
    try:
        seed, ops = oe2.parse_word(word_str)
        L0, R0, is_ogf, beta = oe2.seed_eq(seed)
        L, R = L0, R0
        all_steps = []
        for op in ops:
            L, R, is_ogf, beta, st = cgl.step_v2_cert(L, R, is_ogf, beta, op)
            all_steps.extend(st)
        buf = io.StringIO()
        cgl.write_dil_cert(buf, cid, seed, L0, R0, all_steps, L, R)
        signal.alarm(0)
        cgl.elim_right_one_minus_Sq_cert = orig_elim
        return ("ok", ds, cid, word_str, buf.getvalue(), int(time.time() - t0))
    except WordTimeout:
        signal.alarm(0)
        cgl.elim_right_one_minus_Sq_cert = orig_elim
        return ("skip", ds, cid, word_str, f"timeout>{timeout_s}s", timeout_s)
    except Exception as e:
        signal.alarm(0)
        cgl.elim_right_one_minus_Sq_cert = orig_elim
        return ("skip", ds, cid, word_str, f"{type(e).__name__}: {e}", int(time.time() - t0))

if __name__ == "__main__":
    timeout_s = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 3

    open_skips = json.load(open("/workspace/research/cgmp-proofs/logs/open_123_skipped.json"))
    last6_skips = json.load(open("/workspace/research/cgmp-proofs/logs/last6_skipped.json"))

    # Use modular_left_nullvector with pure S_q for open_123 (matches stored open_129_closed_equations!),
    # and mixed (D^m S_q^n) for last6 (matches last6_predicted.jsonl!).
    tasks = []
    for r in open_skips:
        tasks.append(("open_123", r["id"], r["word"], False, timeout_s))
    for r in last6_skips:
        tasks.append(("last6", r["id"], r["word"], True, timeout_s))

    print(f"Retrying {len(tasks)} skipped words (21 open_123 + 6 last6), workers={workers}, timeout={timeout_s}s", flush=True)
    t0 = time.time()
    open_new = []
    last6_new = []
    open_rem_skip = []
    last6_rem_skip = []

    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker, t) for t in tasks]
        for fut in as_completed(futs):
            status, ds, cid, w, payload, dt = fut.result()
            if status == "ok":
                print(f"  OK   [{ds}] {w:44s} ({dt}s, {len(payload)} bytes)", flush=True)
                if ds == "open_123": open_new.append((cid, payload))
                else: last6_new.append((cid, payload))
            else:
                print(f"  SKIP [{ds}] {w:44s} ({payload})", flush=True)
                if ds == "open_123": open_rem_skip.append({"id": cid, "word": w, "reason": payload})
                else: last6_rem_skip.append({"id": cid, "word": w, "reason": payload})

    # Append newly generated open_123 certs to open_123.cert
    if open_new:
        with open("/workspace/research/cgmp-proofs/certs/open_123.cert", "a") as out:
            for _, payload in open_new:
                out.write(payload)
    # Write last6.cert
    with open("/workspace/research/cgmp-proofs/certs/last6.cert", "w") as out:
        for _, payload in last6_new:
            out.write(payload)

    json.dump(open_rem_skip, open("/workspace/research/cgmp-proofs/logs/open_123_skipped.json", "w"), indent=2)
    json.dump(last6_rem_skip, open("/workspace/research/cgmp-proofs/logs/last6_skipped.json", "w"), indent=2)
    print(f"DONE in {int(time.time()-t0)}s: open_123 +{len(open_new)} (rem skip={len(open_rem_skip)}), last6 +{len(last6_new)} (rem skip={len(last6_rem_skip)})", flush=True)
