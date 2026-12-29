#!/usr/bin/env python3
"""Numerical checks for ClassicalShadows.lean: random Pauli classical shadows on 1-3 qubits."""
import itertools, math, sys
import numpy as np

SEED = 20261229
rng = np.random.default_rng(SEED)
I2 = np.eye(2, dtype=complex)
P = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
AX = "XYZ"
fails = []

def check(name, ok, detail=""):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f": {detail}" if detail else ""))
    if not ok:
        fails.append(name)

def kron(ms):
    out = np.ones((1, 1), complex)
    for m in ms:
        out = np.kron(out, m)
    return out

# Single-qubit projectors and snapshots, index (axis, bit); bit 0 -> +1, bit 1 -> -1.
PROJ = np.array([[(I2 + s * P[a]) / 2 for s in (1, -1)] for a in range(3)])
SNAP = 3 * PROJ - I2
SIGN = np.array([1.0, -1.0])

def rand_state(n, mixed):
    d = 2 ** n
    if mixed:
        G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        r = G @ G.conj().T
        return r / np.trace(r).real
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    v /= np.linalg.norm(v)
    return np.outer(v, v.conj())

def ghz(n):
    v = np.zeros(2 ** n, complex); v[0] = v[-1] = 1 / math.sqrt(2)
    return np.outer(v, v.conj())

def table(n):
    """All 6^n records: bases, bits, joint projector, snapshot."""
    recs = list(itertools.product(range(6), repeat=n))
    b = np.array([[r // 2 for r in rec] for rec in recs])
    o = np.array([[r % 2 for r in rec] for rec in recs])
    pj = np.array([kron([PROJ[b[i, q], o[i, q]] for q in range(n)]) for i in range(len(recs))])
    sn = np.array([kron([SNAP[b[i, q], o[i, q]] for q in range(n)]) for i in range(len(recs))])
    return b, o, pj, sn

def law(rho, pj, n):
    p = np.einsum('rij,ji->r', pj, rho).real / 3 ** n
    assert p.min() > -1e-12 and abs(p.sum() - 1) < 1e-10
    p = np.clip(p, 0, None)
    return p / p.sum()

def strings(n):
    return [s for s in itertools.product([None, 0, 1, 2], repeat=n) if any(x is not None for x in s)]

def name(s):
    return "".join("I" if x is None else AX[x] for x in s)

def op(s):
    return kron([I2 if x is None else P[x] for x in s])

def est(s, b, o):
    e = np.ones(len(b))
    for q, x in enumerate(s):
        if x is not None:
            e = e * np.where(b[:, q] == x, 3 * SIGN[o[:, q]], 0.0)
    return e

print(f"Classical shadows numerical check (seed {SEED}, numpy {np.__version__})")
print("\n== 1. Single-qubit identities (exact enumeration) ==")
worst = [0.0] * 4
for _ in range(200):
    rho = rand_state(1, _ % 2 == 0)
    w = np.einsum('abij,ji->ab', PROJ, rho).real / 3
    M = np.einsum('ab,abij->ij', w, PROJ)
    R = np.einsum('ab,abij->ij', w, SNAP)
    worst[0] = max(worst[0], abs(M - (rho + I2) / 3).max())
    worst[1] = max(worst[1], abs(R - rho).max())
    for a in range(3):
        e = np.zeros((3, 2)); e[a] = 3 * SIGN
        mu = np.trace(P[a] @ rho).real
        worst[2] = max(worst[2], abs((w * e).sum() - mu))
        worst[3] = max(worst[3], abs((w * (e - mu) ** 2).sum() - (3 - mu ** 2)))
check("channel M(rho) = (rho + I)/3", worst[0] < 1e-12, f"max err {worst[0]:.1e}")
check("E[rho_hat] = rho", worst[1] < 1e-12, f"max err {worst[1]:.1e}")
check("E[est_a] = <sigma_a>", worst[2] < 1e-12, f"max err {worst[2]:.1e}")
check("Var[est_a] = 3 - <sigma_a>^2", worst[3] < 1e-12, f"max err {worst[3]:.1e}")
ev = np.linalg.eigvalsh(SNAP.reshape(6, 2, 2))
check("snapshot eigenvalues are (-1, 2)", np.allclose(ev, [-1, 2]))

print("\n== 2. Exact unbiasedness and variance, 1-3 qubits, all Pauli strings ==")
TAB = {n: table(n) for n in (1, 2, 3)}
for n in (1, 2, 3):
    b, o, pj, sn = TAB[n]
    e1 = e2 = e3 = 0.0; vmax = {}
    states = [ghz(n)] + [rand_state(n, i % 2 == 0) for i in range(10)]
    ss = strings(n)
    E = np.array([est(s, b, o) for s in ss])
    O = np.array([op(s) for s in ss])
    k = np.array([sum(x is not None for x in s) for s in ss])
    # matrix estimator agrees with the integer estimator
    Em = np.einsum('sij,rji->sr', O, sn).real
    for rho in states:
        p = law(rho, pj, n)
        e1 = max(e1, abs(np.einsum('r,rij->ij', p, sn) - rho).max())
        mu = np.einsum('sij,ji->s', O, rho).real
        e2 = max(e2, abs(E @ p - mu).max())
        var = (E ** 2) @ p - mu ** 2
        e3 = max(e3, abs(var - (3.0 ** k - mu ** 2)).max())
        for kk in range(1, n + 1):
            vmax[kk] = max(vmax.get(kk, 0), var[k == kk].max())
    check(f"n={n}: matrix and integer estimators agree", np.allclose(Em, E))
    check(f"n={n}: E[rho_hat] = rho over {len(states)} states", e1 < 1e-10, f"max err {e1:.1e}")
    check(f"n={n}: E[est] exact for {len(ss)} strings", e2 < 1e-10, f"max err {e2:.1e}")
    check(f"n={n}: Var = 3^k - mu^2 <= 3^k", e3 < 1e-9 and all(v <= 3 ** kk + 1e-9 for kk, v in vmax.items()),
          ", ".join(f"k={kk}: max {v:.3f} <= {3 ** kk}" for kk, v in vmax.items()))

print("\n== 3. Monte Carlo: bias and variance of the sample mean ==")
N, R = 2000, 5000
zmax, rmin, rmax, cnt, bmax = 0.0, 9.0, 0.0, 0, 0.0
for n in (1, 2, 3):
    b, o, pj, sn = TAB[n]
    for label, rho in (("GHZ" if n > 1 else "|+>", ghz(n)), ("random pure", rand_state(n, False)), ("random mixed", rand_state(n, True))):
        p = law(rho, pj, n)
        ss = strings(n)
        E = np.array([est(s, b, o) for s in ss])
        mu = np.array([np.trace(op(s) @ rho).real for s in ss])
        k = np.array([sum(x is not None for x in s) for s in ss])
        counts = rng.multinomial(N, p, size=R)
        means = counts @ E.T / N
        var1 = 3.0 ** k - mu ** 2
        z = np.abs(means.mean(0) - mu) / np.sqrt(var1 / (N * R))
        ratio = means.var(0, ddof=1) * N / var1
        if z.max() > zmax:
            j = int(z.argmax()); worstcase = (f"n={n} {label} {name(ss[j])}", p, E[j], mu[j], var1[j])
        bmax = max(bmax, (means.var(0, ddof=1) * N / 3.0 ** k).max()); zmax = max(zmax, z.max()); rmin = min(rmin, ratio.min()); rmax = max(rmax, ratio.max()); cnt += len(ss)
        print(f"  n={n} {label:12s} strings={len(ss):2d}  max |bias|/se={z.max():.2f}  "
              f"emp/theory var in [{ratio.min():.2f}, {ratio.max():.2f}]  "
              + " ".join(f"k={kk}:{(means.var(0, ddof=1) * N)[k == kk].max():.2f}/{3 ** kk}" for kk in range(1, n + 1)))
check(f"no detectable bias over {cnt} estimates ({R} runs x {N} shots)", zmax < 4.5, f"max |z| = {zmax:.2f}")
lab, p, e, m0, v0 = worstcase
rep = np.random.default_rng(SEED + 1).multinomial(N, p, size=4 * R) @ e / N
zr = abs(rep.mean() - m0) / math.sqrt(v0 / (4 * N * R))
check(f"independent replication of the largest deviation ({lab})", zr < 4, f"|z| = {zr:.2f} over {4 * R} runs")
check("empirical variance matches 3^k - mu^2 within 10%", 0.9 < rmin and rmax < 1.1, f"ratio in [{rmin:.3f}, {rmax:.3f}]")
check("empirical variance <= 3^k bound (10% sampling tolerance)", bmax <= 1.1, f"max emp var / 3^k = {bmax:.3f}")

print("\n== 4. Median of means with HKP's sample sizes ==")
n, eps, delta = 3, 0.2, 0.1
b, o, pj, sn = TAB[n]
rho = ghz(n)
p = law(rho, pj, n)
ss = strings(n)
E = np.array([est(s, b, o) for s in ss]); mu = np.array([np.trace(op(s) @ rho).real for s in ss])
K = math.ceil(2 * math.log(2 * len(ss) / delta)); Nb = math.ceil(34 / eps ** 2 * 27)
trials, worst_err, bad = 50, 0.0, 0
for _ in range(trials):
    c = rng.multinomial(Nb, p, size=K)
    med = np.median(c @ E.T / Nb, axis=0)
    err = np.abs(med - mu).max(); worst_err = max(worst_err, err); bad += err > eps
check(f"all {len(ss)} strings within eps={eps} (K={K}, N={Nb} per block, {trials} trials)", bad / trials <= delta,
      f"failures {bad}, worst error {worst_err:.4f}")

print("\n== 5. Signed-lane tally ==")
b, o, pj, sn = TAB[1]
rho = rand_state(1, True); p = law(rho, pj, 1)
idx = rng.choice(6, size=5000, p=p)
for a in range(3):
    pos = int(((b[idx, 0] == a) & (o[idx, 0] == 0)).sum()); neg = int(((b[idx, 0] == a) & (o[idx, 0] == 1)).sum())
    mat = np.trace(P[a] @ sn[idx].mean(0)).real
    check(f"axis {AX[a]}: 3(|P|-|N|)/N equals matrix average", abs(3 * (pos - neg) / 5000 - mat) < 1e-12,
          f"|P|={pos}, |N|={neg}, estimate {3 * (pos - neg) / 5000:+.4f}, true {np.trace(P[a] @ rho).real:+.4f}")

print("\n== 6. Information in the six-eigenstate model ==")
joint = np.array([law(pj[s], pj, 1) for s in range(6)]) / 6
def H(x):
    x = x[x > 1e-15]; return float(-(x * np.log(x)).sum())
Hs, Hr = H(joint.sum(1)), H(joint.sum(0)); MI = Hs + Hr - H(joint)
post = np.zeros((6, 3))
for r in range(6):
    post[:, int(est((0,), b, o)[r] // 3) + 1] += joint[:, r]
MI2 = Hs + H(post.sum(0)) - H(post)
check("I(state; record) < H(state)", 0 < MI < Hs, f"{MI:.4f} < {Hs:.4f} nats")
check("I(state; est_X) <= I(state; record)", MI2 <= MI, f"{MI2:.4f} <= {MI:.4f} nats")

print("\n== 7. Flip noise and NGC's C_sign ==")
rho = PROJ[2, 0]; p = law(rho, pj, 1); e = est((2,), b, o)
for k in range(4):
    leak = (2 ** (k + 1) - 1) / 2 ** (k + 2)
    q = (1 - leak) * p + leak * p[[1, 0, 3, 2, 5, 4]]
    val = q @ e; m2 = q @ (2 ** (k + 1) * e) ** 2
    check(f"k={k}: attenuation 1/2^{k + 1}, corrected second moment 3*4^{k + 1}",
          abs(val - 2 ** -(k + 1)) < 1e-12 and abs(m2 - 3 * 4 ** (k + 1)) < 1e-8, f"{val:.4f}, {m2:.0f}")

print(f"\n{'ALL CHECKS PASSED' if not fails else str(len(fails)) + ' CHECK(S) FAILED'}")
sys.exit(1 if fails else 0)
