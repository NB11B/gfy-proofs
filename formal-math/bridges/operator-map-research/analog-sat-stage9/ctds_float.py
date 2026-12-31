"""Floating-point Ercsey-Ravasz & Toroczkai CTDS for k-SAT, adaptive RK45 (Dormand-Prince).

Equations (arXiv:1208.0526, eqs. (1)-(2), (8)):
  c_mi = +1 if x_i appears positive in clause m, -1 if negated, 0 if absent
  K_m(s)  = 2^-k prod_i (1 - c_mi s_i)            in [0,1], 0 iff clause m satisfied
  K_mi(s) = K_m / (1 - c_mi s_i)
  ds_i/dt = sum_m 2 a_m c_mi K_mi K_m
  da_m/dt = a_m K_m(s)
  s_i in [-1,1], a_m(0) = 1 > 0.
Solved iff the orthant assignment x_i = sign(s_i) satisfies all clauses.
"""
import numpy as np
from scipy.integrate import RK45

def build(n, clauses):
    m = len(clauses)
    var = np.zeros((m, 3), dtype=int)
    c = np.zeros((m, 3))
    for j, cl in enumerate(clauses):
        for q, l in enumerate(cl):
            var[j, q] = abs(l) - 1
            c[j, q] = 1.0 if l > 0 else -1.0
    return var, c

def make_rhs(n, var, c):
    m = var.shape[0]
    rows = np.arange(m)
    def rhs(t, y):
        s = y[:n]
        a = y[n:]
        f = 1.0 - c * s[var]                  # (m,3)
        K = f[:, 0] * f[:, 1] * f[:, 2] / 8.0
        # K_mi = prod of the other two factors / 8
        Kmi = np.stack([f[:, 1] * f[:, 2], f[:, 0] * f[:, 2], f[:, 0] * f[:, 1]], axis=1) / 8.0
        contrib = 2.0 * a[:, None] * c * Kmi * K[:, None]
        ds = np.zeros(n)
        for q in range(3):
            ds += np.bincount(var[:, q], weights=contrib[:, q], minlength=n)
        da = a * K
        return np.concatenate([ds, da])
    return rhs

def unsat_count(n, var, c, s):
    x = np.where(s >= 0, 1.0, -1.0)
    lit_true = (c * x[var]) > 0
    return int(np.sum(~lit_true.any(axis=1)))

def run_ctds(n, clauses, seed, tmax=2000.0, rtol=1e-6, atol=1e-9, max_steps=2_000_000,
             init="random", check_every=1):
    var, c = build(n, clauses)
    m = len(clauses)
    rng = np.random.default_rng(seed)
    s0 = rng.uniform(-1, 1, n) if init == "random" else np.zeros(n)
    y0 = np.concatenate([s0, np.ones(m)])
    rhs = make_rhs(n, var, c)
    solver = RK45(rhs, 0.0, y0, tmax, rtol=rtol, atol=atol, max_step=np.inf)
    steps = 0
    max_a = 1.0
    max_abs_s = float(np.max(np.abs(s0)))
    solved = unsat_count(n, var, c, s0) == 0
    t_sol = 0.0 if solved else None
    status = "solved" if solved else "running"
    min_unsat = unsat_count(n, var, c, s0)
    while status == "running":
        msg = solver.step()
        steps += 1
        if msg is not None:
            status = "integrator_failed"
            break
        y = solver.y
        s = y[:n]
        a = y[n:]
        max_a = max(max_a, float(np.max(a)))
        max_abs_s = max(max_abs_s, float(np.max(np.abs(s))))
        u = unsat_count(n, var, c, s)
        min_unsat = min(min_unsat, u)
        if u == 0:
            status = "solved"
            t_sol = float(solver.t)
            break
        if solver.t >= tmax:
            status = "tmax"
            break
        if steps >= max_steps:
            status = "max_steps"
            break
    return dict(status=status, t=t_sol, t_end=float(solver.t), steps=steps, nfev=int(solver.nfev),
                max_a=max_a, log2_max_a=float(np.log2(max_a)), max_abs_s=max_abs_s,
                min_unsat=min_unsat, m=m)
