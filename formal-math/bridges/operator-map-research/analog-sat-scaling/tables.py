from analyze import *
import math

def fr(x, d=1000):
    if x != x: return "n/a"
    f = F(x).limit_denominator(d)
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)

def wallfmt(x):
    f = F(str(round(x, 2))) if isinstance(x, float) else F(x)
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)

def cellw(v):
    if not v: return "-"
    m, q1, q3, mx = quart(v)
    m, q1, q3, mx = [F(str(round(float(x) + 1e-9, 2))) for x in (m, q1, q3, mx)]
    g = lambda x: wallfmt(x) if not isinstance(x, F) else (f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator))
    return f"{g(m)} [{g(q1)}, {g(q3)}] ({g(mx)})"

def summarize(fn, ns, label):
    R = load(fn)
    lines = [f"### {label}", "",
             "Each cell: median [Q1, Q3] (max). Step, precision and node statistics are over solved runs only; the last precision column is over all runs.", "",
             "| n | solved | steps to certified solution | peak certification precision (bits) | live graph nodes | wall time (s) | float Euler steps, same rule | peak precision, all runs |",
             "|---|---|---|---|---|---|---|---|"]
    summ = {}
    for n in ns:
        q = [r for r in R if r["n"] == n]
        s = [r for r in q if r["status"] == "solved"]
        lines.append(f"| {n} | {len(s)}/{len(q)} | {cell([r['steps'] for r in s])} | {cell([r['peak_precision'] for r in s])} | {cell([r['live_nodes'] for r in s])} | {cellw([r['wall_s'] for r in s])} | {cell([r['float_steps'] for r in s])} | {cell([r['peak_precision'] for r in q])} |")
        summ[n] = dict(solved=len(s), total=len(q))
    return R, lines

def fitblock(R, ns, label):
    out = [f"#### Fits, {label}", ""]
    S = [r for r in R if r["status"] == "solved"]
    res = {}
    metrics = {
        "median steps (solved)": lambda q: float(quart([r["steps"] for r in q])[0]),
        "max steps (solved)": lambda q: max(r["steps"] for r in q),
        "median peak precision bits (solved)": lambda q: float(quart([r["peak_precision"] for r in q])[0]),
        "max peak precision bits (solved)": lambda q: max(r["peak_precision"] for r in q),
        "median live nodes (solved)": lambda q: float(quart([r["live_nodes"] for r in q])[0]),
        "median wall seconds (solved)": lambda q: float(quart([r["wall_s"] for r in q])[0]),
        "median nodes per step (solved)": lambda q: float(quart([F(r["live_nodes"] - r["trace"][0][1], r["steps"]) for r in q if r["steps"] > 0])[0]),
    }
    out.append("| cost | points | power fit: exponent b in c·n^b | R² (power) | exponential fit: base per variable | R² (exponential) |")
    out.append("|---|---|---|---|---|---|")
    for name, f in metrics.items():
        pts = []
        for n in ns:
            q = [r for r in S if r["n"] == n]
            if q: pts.append((n, f(q)))
        ft = fits(pts)
        res[name] = dict(points=[(n, str(v)) for n, v in pts], fit=ft)
        if ft:
            out.append(f"| {name} | {ft['k']} | {fr(ft['power_exponent'])} | {fr(ft['power_r2'])} | {fr(ft['exp_base_per_var'])} | {fr(ft['exp_r2'])} |")
    # per-run fits (every solved run is a point)
    out.append("")
    out.append("Per-run fits (each solved run is one point):")
    out.append("")
    out.append("| cost | runs | power exponent | R² (power) | base per variable | R² (exponential) |")
    out.append("|---|---|---|---|---|---|")
    for name, key in [("steps", "steps"), ("peak precision bits", "peak_precision"), ("live nodes", "live_nodes"), ("wall seconds", "wall_s")]:
        pts = [(r["n"], r[key]) for r in S if r[key] > 0]
        ft = fits(pts)
        res["per-run " + name] = dict(fit=ft)
        out.append(f"| {name} | {ft['k']} | {fr(ft['power_exponent'])} | {fr(ft['power_r2'])} | {fr(ft['exp_base_per_var'])} | {fr(ft['exp_r2'])} |")
    # linear fits in n for precision bits and log2 precision
    xs = [r["n"] for r in S]
    a, b, r2 = linfit(xs, [r["peak_precision"] for r in S]);
    out.append("")
    out.append(f"Linear fit, peak precision bits vs n (per solved run): slope {fr(b)} bits per variable, R² {fr(r2)}.")
    a, b, r2 = linfit([r["steps"] for r in S], [math.log2(r["peak_precision"]) for r in S])
    out.append(f"Linear fit, log2(peak precision) vs steps (per solved run): slope {fr(b)} per step, R² {fr(r2)}.")
    a, b, r2 = linfit([r["steps"] for r in S], [r["peak_precision"] for r in S])
    out.append(f"Linear fit, peak precision bits vs steps (per solved run): slope {fr(b)} bits per step, R² {fr(r2)}.")
    res["linear"] = "see text"
    return out, res

if __name__ == "__main__":
    allres = {}
    txt = []
    R, lines = summarize("results_h14.jsonl", [8,12,16,20,24,28,32,40], "Euler h = 1/4, 10 instances per n, step limit 400, wall cap 150 s")
    txt += lines + [""]
    fl, res = fitblock(R, [8,12,16,20,24,28,32,40], "h = 1/4")
    txt += fl + [""]
    allres["h14"] = res
    R2, lines = summarize("results_h12.jsonl", [8,16,24,32,40], "Euler h = 1/2, first 8 instances per n, step limit 400, wall cap 150 s")
    txt += lines + [""]
    fl, res = fitblock(R2, [8,16,24,32,40], "h = 1/2")
    txt += fl + [""]
    allres["h12"] = res
    open("tables.md", "w").write("\n".join(txt))
    json.dump(allres, open("fits.json", "w"), indent=1, default=str)
    print("\n".join(txt))
