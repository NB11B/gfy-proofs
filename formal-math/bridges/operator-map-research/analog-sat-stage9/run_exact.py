"""Exact-fraction runs on the first 5 satisfiable instances per n, with per-step bit trace.
Caps: bit length > 100000, 60 steps, or 150 s wall per run."""
import json, sys, time
from fractions import Fraction
import ctds_exact as E

data = json.load(open("instances.json"))
ns = [int(x) for x in sys.argv[1].split(",")]
out = sys.argv[2]
configs = [("euler", Fraction(1, 2)), ("euler", Fraction(1)), ("heun", Fraction(1))]

def trace_run(n, clauses, seed, h, method, bit_cap=15_000, max_steps=60, time_cap=150.0):
    t0 = time.time()
    var, c = E.build(n, clauses)
    m = len(var)
    s = E.lcg_initial(n, seed)
    a = [Fraction(1)] * m
    trace = []
    def mb():
        return max(max(E.bits(v) for v in s), max(E.bits(v) for v in a))
    trace.append(mb())
    status = "solved" if E.unsat(n, var, c, s) == 0 else "running"
    steps = 0
    max_a = Fraction(1)
    while status == "running":
        ds, da = E.deriv(n, var, c, s, a)
        if method == "euler":
            s2 = [s[i] + h * ds[i] for i in range(n)]
            a2 = [a[j] + h * da[j] for j in range(m)]
        else:
            sp = [s[i] + h * ds[i] for i in range(n)]
            ap = [a[j] + h * da[j] for j in range(m)]
            sp = [max(Fraction(-1), min(Fraction(1), v)) for v in sp]
            dsp, dap = E.deriv(n, var, c, sp, ap)
            s2 = [s[i] + h * (ds[i] + dsp[i]) / 2 for i in range(n)]
            a2 = [a[j] + h * (da[j] + dap[j]) / 2 for j in range(m)]
        s2 = [max(Fraction(-1), min(Fraction(1), v)) for v in s2]
        s, a = s2, a2
        steps += 1
        b = mb()
        trace.append(b)
        max_a = max(max_a, max(a))
        if E.unsat(n, var, c, s) == 0:
            status = "solved"
        elif b > bit_cap:
            status = "bit_cap"
        elif steps >= max_steps:
            status = "max_steps"
        elif time.time() - t0 > time_cap:
            status = "time_cap"
        elif any(v <= 0 for v in a):
            status = "diverged"
    return dict(status=status, steps=steps, t=str(h * steps), trace=trace, maxbits=max(trace),
                max_a_bits=max_a.numerator.bit_length()-max_a.denominator.bit_length()+1, wall=time.time() - t0)

with open(out, "w") as f:
    for n in ns:
        for inst in data[str(n)]["instances"][:5]:
            cl = [tuple(x) for x in inst["clauses"]]
            for method, h in configs:
                r = trace_run(n, cl, inst["ic_seed"], h, method)
                r.update(n=n, seed=inst["seed"], method=method, h=str(h))
                f.write(json.dumps(r) + "\n"); f.flush()
                print(n, inst["seed"], method, h, r["status"], "steps", r["steps"], "bits", r["maxbits"], "trace", r["trace"], "wall %.1f" % r["wall"], flush=True)
