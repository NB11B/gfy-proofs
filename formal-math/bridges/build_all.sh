#!/usr/bin/env bash
# Build every Lean bridge from clean oleans, compile All.lean, audit axioms,
# run every Python check, and write a summary to build_all.out.
#
# Environment:
#   GLN_REPO        checkout of constantterm/gln (required; see README.md)
#   BUILD_JOBS      parallel Lean jobs (default 3)
#   BUILD_GLN_DEPS  set to 1 to let this script build missing gln/Mathlib
#                   modules, one targeted module at a time. Never a full build.
#   KEEP_OLEANS     set to 1 to keep the fresh olean directory afterwards.
set -u
export PATH="$HOME/.elan/bin:$PATH"
export BRIDGE_DIR="$(cd "$(dirname "$0")" && pwd)"
[ -n "$(printenv GLN_REPO || true)" ] || { echo "Set GLN_REPO to a checkout of constantterm/gln (see README.md)" >&2; exit 2; }
export GLN_REPO
exec python3 - "$@" <<'PYEOF'
import os, re, sys, shutil, subprocess, tempfile, time, json
from concurrent.futures import ThreadPoolExecutor

D = os.environ["BRIDGE_DIR"]
G = os.path.abspath(os.environ["GLN_REPO"])
JOBS = int(os.environ.get("BUILD_JOBS", "3"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
GLN_REV = "9924a353b78b2920c20fdf585ae0e302d6206451"

# Lean module -> Python check that exercises it.
CHECKS = {
    "ReadoutHistory": None,
    "ShortestRoute": "route_check.py",
    "ShortestRouteBlockers": "route_check2.py",
    "UnifiedRoute": "route_check3.py",
    "FanForestKnowsAt": "fanforest_check.py",
    "ReturnDuality": "returnduality_check.py",
    "ClassicalShadows": "shadows_check.py",
    "ComparatorModel": "comparator_check.py",
    "FrontierTriple": None,
    "FrontierMultOne": None,
    "FrontierBIncrement": "frontier2_check.py",
    "FrontierBUnique": "frontier2_check.py",
    "FrontierBTiling": "frontier2_check.py",
    "FrontierB": "frontier2_check.py",
    "ComparatorReverse": "comparator_reverse.py",
    "AssumedProduct": "assumed_check.py",
    "AssumedDoubling": "assumed_check.py",
    "AssumedShadow": "assumed_check.py",
    "AssumedBond": "assumed_check.py",
    "AssumedCert": "assumed_check.py",
    "AssumedLadder": "assumed_check.py",
    "AssumedCircuit": "assumed_check.py",
    "AssumedLinks": "assumed_check.py",
    "Prereg001Graph": None,
    "Prereg001Other": None,
    "DeterminationMap": "detmap_check.py",
    "DetMapGeneral": None,
    "DetMapConnect": None,
    "DetMapCoupling": None,
    "DetMapProbe": None,
    "DetMapReturn": None,
    "DetMapNormal": None,
}
# Umbrella modules that only import other bridges.
UMBRELLAS = {"FrontierB", "AssumedLinks"}

lines = []
failed = False
def out(s=""):
    print(s, flush=True); lines.append(s)
def fail(s):
    global failed
    failed = True; out("FAIL: " + s)
def finish(work=None):
    out(); out("RESULT: " + ("FAIL" if failed else "PASS"))
    with open(os.path.join(D, "build_all.out"), "w") as f:
        f.write("\n".join(lines) + "\n")
    if work:
        if os.environ.get("KEEP_OLEANS") == "1" or failed:
            print("Work directory kept at " + work)
        else:
            shutil.rmtree(work, ignore_errors=True)
    sys.exit(1 if failed else 0)

def strip(src):
    """Remove Lean comments (nested block comments and line comments)."""
    res, i, depth, n = [], 0, 0, len(src)
    while i < n:
        two = src[i:i+2]
        if two == "/-": depth += 1; i += 2; continue
        if depth:
            if two == "-/": depth -= 1; i += 2; continue
            if src[i] == "\n": res.append("\n")
            i += 1; continue
        if two == "--":
            j = src.find("\n", i); i = n if j < 0 else j; continue
        res.append(src[i]); i += 1
    return "".join(res)

THM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma)\s", re.M)
# Applied to comment-stripped source, so words like "admit" in comments do not count.
SORRY = re.compile(r"\b(?:sorry|admit|sorryAx)\b")

out("Bridge build and test summary")
out("Started: " + time.strftime("%Y-%m-%d %H:%M:%S %Z"))

# ---- environment checks
if not os.path.isfile(os.path.join(G, "lean-toolchain")):
    fail("no gln checkout at %s (set GLN_REPO)" % G); finish()
tc = open(os.path.join(G, "lean-toolchain")).read().strip()
if tc != TOOLCHAIN:
    fail("gln toolchain is %s, expected %s" % (tc, TOOLCHAIN)); finish()
man = json.load(open(os.path.join(G, "lake-manifest.json")))
mrev = next((p["rev"] for p in man["packages"] if p["name"] == "mathlib"), None)
if mrev != MATHLIB:
    fail("Mathlib revision is %s, expected %s" % (mrev, MATHLIB)); finish()
rev = subprocess.run(["git", "-C", G, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
out("Lean: %s   Mathlib: %s   gln: %s" % (tc, mrev[:7], rev[:12] or "unknown"))
if rev != GLN_REV:
    out("WARNING: gln revision differs from the tested %s" % GLN_REV[:12])

# ---- dependency order
src = {}
for f in sorted(os.listdir(D)):
    if f.endswith(".lean"):
        src[f[:-5]] = strip(open(os.path.join(D, f)).read())
for m in list(CHECKS) + ["All"]:
    if m not in src: fail("missing %s.lean" % m)
if failed: finish()
imports = {m: re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", s, re.M) for m, s in src.items()}
bridges = list(CHECKS) + [m for m in src if m not in CHECKS and m != "All"]
for m in bridges:
    if m not in imports["All"]: fail("All.lean does not import " + m)
order, seen = [], set()
def visit(m, stack=()):
    if m in seen: return
    if m in stack: fail("import cycle at " + m); finish()
    for d in imports[m]:
        if d in src: visit(d, stack + (m,))
    seen.add(m); order.append(m)
for m in bridges + ["All"]: visit(m)

# ---- external dependencies
r = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=G, capture_output=True, text=True)
if r.returncode: fail("lake env failed: " + r.stderr); finish()
base = [p for p in r.stdout.strip().split(":") if p]
def have(mod):
    return any(os.path.exists(os.path.join(p, *mod.split(".")) + ".olean") for p in base)
ext = sorted({d for m in order for d in imports[m] if d not in src})
missing = [d for d in ext if not have(d)]
if missing:
    if os.environ.get("BUILD_GLN_DEPS") != "1":
        fail("external modules not built: %s (rerun with BUILD_GLN_DEPS=1 for a targeted build)" % " ".join(missing)); finish()
    for d in missing:
        if subprocess.run(["lake", "build", "+" + d], cwd=G).returncode:
            fail("targeted build of %s failed" % d); finish()

# ---- fresh output directory
work = tempfile.mkdtemp(prefix="bridges-build-")
olean = os.path.join(work, "oleans"); logs = os.path.join(work, "logs")
os.mkdir(olean); os.mkdir(logs)
env = dict(os.environ, LEAN_PATH=":".join([olean] + base))
prefix = subprocess.run(["lean", "--print-prefix"], cwd=G, capture_output=True, text=True).stdout.strip()
LEAN = os.path.join(prefix, "bin", "lean")

def compile_mod(m):
    t = time.time()
    r = subprocess.run([LEAN, "-R", D, "-o", os.path.join(olean, m + ".olean"), os.path.join(D, m + ".lean")],
                       cwd=G, env=env, capture_output=True, text=True)
    text = r.stdout + r.stderr
    open(os.path.join(logs, m + ".log"), "w").write(text)
    return r.returncode, text, time.time() - t

# Python checks run alongside the Lean build.
def run_py(c):
    e = dict(os.environ); e.pop("PYTHONOPTIMIZE", None); e["PYTHONDONTWRITEBYTECODE"] = "1"
    r = subprocess.run([sys.executable, os.path.join(D, c)], cwd=D, env=e, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr
checks = sorted({f for f in os.listdir(D) if re.fullmatch(r".*_check\d*\.py", f)}
                | {c for c in CHECKS.values() if c and os.path.isfile(os.path.join(D, c))})
pypool = ThreadPoolExecutor(max_workers=3)
pyfut = {c: pypool.submit(run_py, c) for c in checks}

res = {}
pending = list(order)
with ThreadPoolExecutor(max_workers=JOBS) as pool:
    while pending:
        wave = [m for m in pending if all(d in res for d in imports[m] if d in src)]
        todo = []
        for m in wave:
            pending.remove(m)
            if any(res[d][0] for d in imports[m] if d in src):
                res[m] = (1, "skipped: a dependency failed", 0.0)
            else:
                todo.append(m)
        for m, rr in zip(todo, pool.map(compile_mod, todo)):
            res[m] = rr
            print("compiled %-24s exit %d (%.0fs)" % (m, rr[0], rr[2]), flush=True)

# ---- axiom audit over every constant each module declares
axioms, nconst = {}, {}
if all(res[m][0] == 0 for m in order):
    audit = os.path.join(work, "BridgeAxiomAudit.lean")
    names = ", ".join('"%s".toName' % m for m in order)
    open(audit, "w").write("""import Lean
import All
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mods : List Name := [%s]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} not loaded"
    let data := env.header.moduleData[idx.toNat]!
    let mut acc : NameSet := {}
    for c in data.constNames do
      for a in (← collectAxioms c) do
        acc := acc.insert a
    let axs := " ".intercalate (acc.toList.map toString)
    IO.println s!"AUDIT {m} {data.constNames.size} [{axs}]"
""" % names)
    r = subprocess.run([LEAN, "-R", work, audit], cwd=G, env=env, capture_output=True, text=True)
    open(os.path.join(logs, "audit.log"), "w").write(r.stdout + r.stderr)
    for m, k, a in re.findall(r"^AUDIT (\S+) (\d+) \[(.*)\]$", r.stdout, re.M):
        axioms[m] = set(a.split()); nconst[m] = int(k)
    if r.returncode or len(axioms) != len(order):
        fail("axiom audit failed:\n" + (r.stdout + r.stderr)[-3000:])

# ---- parse Python results
def ints(pat, text):
    return [int(x) for x in re.findall(pat, text, re.M)]
def one(pat, text):
    v = re.search(pat, text, re.M)
    if not v: raise ValueError("summary line not found: " + pat)
    return [int(x) for x in v.groups()]

def parse(c, t):
    if c == "route_check.py":
        N, = one(r"Plain leaf-count graph, n = 1\.\.(\d+)", t)
        rows = ints(r"^\s*\d+\s+\d+\s+(?:True|False)\s+(\d+)\s+\d+\s+\d+$", t)
        b = re.findall(r"(\d+) reachable targets;.*stuck (\d+), longer (\d+)", t)
        if not rows or not b or "Unit costs: Dijkstra length" not in t: raise ValueError("incomplete output")
        return N * (len(rows) + 1) + sum(int(x[0]) for x in b), sum(rows) + sum(int(x[1]) + int(x[2]) for x in b)
    if c == "route_check2.py":
        N, = one(r"Blocked counts, n = 1\.\.(\d+)", t)
        rows = re.findall(r"^\s*[a-z][a-z ]*?\s+[\d.]+\s+(\d+)\s+(\d+)\s+\d+\s+\d+\s+\d+\s+\d+\s+\d+\s+\d+\s+\d+$", t, re.M)
        many = re.findall(r"layouts, reachable (\d+), unreachable (\d+)", t)
        L, M = one(r"Exhaustive: all (\d+) layouts on 2\.\.(\d+)", t)
        lit, = one(r"Literal router on every target 1\.\.(\d+)", t)
        tolls = len(re.findall(r"tolls on \d+% of counts|independent random cost per edge", t))
        pairs, = one(r"no tolls vs closed form, (\d+) cost pairs", t)
        gen = re.findall(r"literal-pull mismatches \(n<=(\d+)\)", t)
        bounds = len(re.findall(r"violations \d+", t))
        if not (rows and many and tolls and gen and bounds): raise ValueError("incomplete output")
        n = sum(int(a) + int(b) for a, b in rows + many) + lit + L * M + N * (tolls + pairs + bounds)
        n += sum(N + int(k) for k in gen) + 3
        return n, one(r"^TOTAL MISMATCHES: (\d+)", t)[0]
    if c == "route_check3.py":
        return one(r"^Total targets: (\d+)", t)[0], one(r"^TOTAL MISMATCHES (\d+)", t)[0]
    if c == "comparator_reverse.py":
        return one(r"^TOTAL CHECKS (\d+)", t)[0], one(r"^TOTAL MISMATCHES (\d+)", t)[0]
    if c in ("returnduality_check.py", "frontier2_check.py", "assumed_check.py", "detmap_check.py"):
        return tuple(one(r"^TOTAL checks: (\d+), mismatches: (\d+)", t))
    if c == "shadows_check.py":
        p = len(re.findall(r"^\[PASS\]", t, re.M)); f = len(re.findall(r"^\[FAIL\]", t, re.M))
        if not p: raise ValueError("no checks found")
        return p + f, f
    if c in ("fanforest_check.py", "comparator_check.py"):
        body = [l for l in t.splitlines() if not l.startswith("exhaustive universe:")]
        n = sum(int(x) for l in body for x in re.findall(r"(\d+)(?: (?:\(placement, point\) )?[a-z/ ]+)?, \d+ mismatches", l))
        if not n: raise ValueError("no checks found")
        return n, one(r"^TOTAL MISMATCHES (\d+)", t)[0]
    raise ValueError("no parser for this check")

py = {}
for c in checks:
    rc, so, se = pyfut[c].result()
    open(os.path.join(logs, c + ".log"), "w").write(so + se)
    try:
        n, mm = parse(c, so)
    except ValueError as e:
        n, mm = 0, 0; rc = rc or 1; se += "\n" + str(e)
    py[c] = (rc, n, mm, se)

# ---- report
out("Oleans: built from source in a fresh temporary directory; no earlier oleans used.")
out()
out("Lean files (dependency order)")
out("%-27s %8s %5s  %-36s %10s" % ("file", "theorems", "sorry", "axioms", "mismatches"))
T = S = 0; U = set()
for m in order:
    th = len(THM.findall(src[m])); so = len(SORRY.findall(src[m]))
    T += th; S += so
    ax = axioms.get(m); U |= ax or set()
    axs = ",".join(sorted(ax)) if ax else ("none" if ax is not None else "unknown")
    c = CHECKS.get(m)
    mm = str(py[c][2]) if c in py else "n/a"
    out("%-27s %8d %5d  %-36s %10s" % (m + ".lean", th, so, axs, mm))
    if res[m][0]: fail("%s.lean did not compile:\n%s" % (m, res[m][1][-3000:]))
    if so: fail("%s.lean contains sorry" % m)
    if ax and ax - ALLOWED: fail("%s.lean uses disallowed axioms: %s" % (m, " ".join(sorted(ax - ALLOWED))))
    if c and c not in py: fail("missing " + c)
out("All.lean: " + ("compiled; all bridges load together without clashes" if res["All"][0] == 0 else "FAILED"))
out("Axiom audit covers every constant declared by each module (%d constants)." % sum(nconst.values()))
out()
out("Python checks")
out("%-27s %10s %10s  %s" % ("script", "checks", "mismatches", "status"))
N_ = M_ = 0
for c in checks:
    rc, n, mm, se = py[c]; N_ += n; M_ += mm
    out("%-27s %10d %10d  %s" % (c, n, mm, "ok" if rc == 0 and mm == 0 else "FAIL"))
    if rc or mm: fail("%s (exit %d, %d mismatches)\n%s" % (c, rc, mm, se[-2000:]))
out("Counting: one check per target, case or assertion that a script compares against an")
out("expected result. Exploratory runs and deliberate counterexamples are not counted.")
out("Units differ between scripts (shadows_check counts aggregate assertions).")
out()
# ---- operator-map subdirectory Lean build & axiom audit
OPMAP_DIR = os.path.join(D, "operator-map")
OPMAP_MODS = ["OperatorMap", "OperatorMapStage2", "OperatorMapStage3", "OperatorMapDomains", "HigherOperators", "WiringDiscoveries", "OperatorMapAll"]
op_res = {}
op_axioms = {}
op_nconst = {}
op_src = {}
if os.path.isdir(OPMAP_DIR):
    olean_op = os.path.join(work, "oleans_opmap")
    os.mkdir(olean_op)
    env_op = dict(os.environ, LEAN_PATH=":".join([olean_op] + base))
    for m in OPMAP_MODS:
        p = os.path.join(OPMAP_DIR, m + ".lean")
        if not os.path.isfile(p):
            fail("missing operator-map/%s.lean" % m)
            continue
        op_src[m] = strip(open(p).read())
        t0 = time.time()
        rr = subprocess.run([LEAN, "-R", OPMAP_DIR, "-o", os.path.join(olean_op, m + ".olean"), p],
                            cwd=G, env=env_op, capture_output=True, text=True)
        op_res[m] = (rr.returncode, rr.stdout + rr.stderr, time.time() - t0)
        print("compiled operator-map/%-18s exit %d (%.0fs)" % (m, rr.returncode, op_res[m][2]), flush=True)
    if all(op_res.get(m, (1,))[0] == 0 for m in OPMAP_MODS):
        op_audit = os.path.join(work, "OpMapAxiomAudit.lean")
        op_names = ", ".join('"%s".toName' % m for m in OPMAP_MODS)
        open(op_audit, "w").write("""import Lean
import OperatorMapAll
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mods : List Name := [%s]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} not loaded"
    let data := env.header.moduleData[idx.toNat]!
    let mut acc : NameSet := {}
    for c in data.constNames do
      for a in (← collectAxioms c) do
        acc := acc.insert a
    let axs := " ".intercalate (acc.toList.map toString)
    IO.println s!"AUDIT {m} {data.constNames.size} [{axs}]"
""" % op_names)
        rr = subprocess.run([LEAN, "-R", work, op_audit], cwd=G, env=env_op, capture_output=True, text=True)
        for m, k, a in re.findall(r"^AUDIT (\S+) (\d+) \[(.*)\]$", rr.stdout, re.M):
            op_axioms[m] = set(a.split()); op_nconst[m] = int(k)
        if rr.returncode or len(op_axioms) != len(OPMAP_MODS):
            fail("operator-map axiom audit failed:\n" + (rr.stdout + rr.stderr)[-2000:])
    out()
    out("Operator-map Lean files (operator-map/)")
    out("%-27s %8s %5s  %-36s" % ("file", "theorems", "sorry", "axioms"))
    for m in OPMAP_MODS:
        if m not in op_src: continue
        th = len(THM.findall(op_src[m])); so = len(SORRY.findall(op_src[m]))
        T += th; S += so
        ax = op_axioms.get(m); U |= ax or set()
        axs = ",".join(sorted(ax)) if ax else ("none" if ax is not None else "unknown")
        out("%-27s %8d %5d  %-36s" % (m + ".lean", th, so, axs))
        if op_res[m][0]: fail("operator-map/%s.lean did not compile:\n%s" % (m, op_res[m][1][-3000:]))
        if so: fail("operator-map/%s.lean contains sorry" % m)
        if ax and ax - ALLOWED: fail("operator-map/%s.lean uses disallowed axioms: %s" % (m, " ".join(sorted(ax - ALLOWED))))
    out("OperatorMapAll.lean: " + ("compiled; all operator-map modules load together without clashes" if op_res.get("OperatorMapAll", (1,))[0] == 0 else "FAILED"))
    out("Operator-map axiom audit covers every constant declared (%d constants)." % sum(op_nconst.values()))
    out()


# ---- recursion and subspace-bridge Lean builds, axiom audits, and checks
def compile_extra(label, root, mods, umbrella):
    global T, S
    res_e = {}
    ax_e = {}
    nconst_e = {}
    src_e = {}
    olean_e = os.path.join(work, "oleans_" + label)
    os.makedirs(olean_e, exist_ok=True)
    extra_e = []
    if label == "operator-map-stage5-recheck":
        extra_e = [os.path.join(work, "oleans_operator-map-stage5"), os.path.join(work, "oleans_operator-map-stage4")]
    if label == "operator-map-stage6":
        extra_e = [os.path.join(work, "oleans_operator-map-stage5"), os.path.join(work, "oleans_operator-map-stage4")]
    env_e = dict(os.environ, LEAN_PATH=":".join([olean_e] + extra_e + base))
    for m in mods:
        rel = m.replace(".", "/") + ".lean"
        pth = os.path.join(root, rel)
        if not os.path.isfile(pth):
            fail("missing %s/%s" % (label, rel))
            continue
        src_e[m] = strip(open(pth).read())
        out_olean = os.path.join(olean_e, *m.split(".")) + ".olean"
        os.makedirs(os.path.dirname(out_olean), exist_ok=True)
        t0 = time.time()
        rr = subprocess.run([LEAN, "-R", root, "-o", out_olean, pth],
                            cwd=G, env=env_e, capture_output=True, text=True)
        res_e[m] = (rr.returncode, rr.stdout + rr.stderr, time.time() - t0)
        print("compiled %s/%s exit %d (%.0fs)" % (label, m, rr.returncode, res_e[m][2]), flush=True)
    if all(res_e.get(m, (1,))[0] == 0 for m in mods):
        audit = os.path.join(work, label + "AxiomAudit.lean")
        names = ", ".join('"%s".toName' % m for m in mods)
        open(audit, "w").write("""import Lean
import %s
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mods : List Name := [%s]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} not loaded"
    let data := env.header.moduleData[idx.toNat]!
    let mut acc : NameSet := {}
    for c in data.constNames do
      for a in (← collectAxioms c) do
        acc := acc.insert a
    let axs := " ".intercalate (acc.toList.map toString)
    IO.println s!"AUDIT {m} {data.constNames.size} [{axs}]"
""" % (umbrella, names))
        rr = subprocess.run([LEAN, "-R", work, audit], cwd=G, env=env_e, capture_output=True, text=True)
        for m, k, a in re.findall(r"^AUDIT (\S+) (\d+) \[(.*)\]$", rr.stdout, re.M):
            ax_e[m] = set(a.split()); nconst_e[m] = int(k)
        if rr.returncode or len(ax_e) != len(mods):
            fail("%s axiom audit failed:\n%s" % (label, (rr.stdout + rr.stderr)[-2000:]))
    out()
    out("%s Lean files" % label)
    out("%-36s %8s %5s  %-36s" % ("file", "theorems", "sorry", "axioms"))
    for m in mods:
        if m not in src_e: continue
        th = len(THM.findall(src_e[m])); so = len(SORRY.findall(src_e[m]))
        T += th; S += so
        ax = ax_e.get(m); U.update(ax or set())
        axs = ",".join(sorted(ax)) if ax else ("none" if ax is not None else "unknown")
        out("%-36s %8d %5d  %-36s" % (m + ".lean", th, so, axs))
        if res_e[m][0]: fail("%s/%s.lean did not compile:\n%s" % (label, m, res_e[m][1][-3000:]))
        if so: fail("%s/%s.lean contains sorry" % (label, m))
        if ax and ax - ALLOWED: fail("%s/%s.lean uses disallowed axioms: %s" % (label, m, " ".join(sorted(ax - ALLOWED))))
    out("%s axiom audit covers every constant declared (%d constants)." % (label, sum(nconst_e.values())))
    return len(src_e)

extra_files = 0
REC_DIR = os.path.join(D, "operator-map-recursion")
SUB_DIR = os.path.join(D, "subspace-bridge")
if os.path.isdir(REC_DIR):
    extra_files += compile_extra("operator-map-recursion", REC_DIR, ["OperatorMapRecursion"], "OperatorMapRecursion")
if os.path.isdir(SUB_DIR):
    extra_files += compile_extra(
        "subspace-bridge", SUB_DIR,
        ["SubspaceBridge.Core", "SubspaceBridge.Tightenings", "SubspaceBridge.DTBRBridge", "SubspaceBridge.Expansions", "SubspaceBridge"],
        "SubspaceBridge",
    )

S4_DIR = os.path.join(D, "operator-map-stage4")
S5_DIR = os.path.join(D, "operator-map-stage5")
SUB2_DIR = os.path.join(D, "subspace-bridge-2")
if os.path.isdir(S4_DIR):
    extra_files += compile_extra("operator-map-stage4", S4_DIR, ["OperatorMapStage4"], "OperatorMapStage4")
if os.path.isdir(S5_DIR):
    extra_files += compile_extra("operator-map-stage5", S5_DIR, ["OperatorMapStage5"], "OperatorMapStage5")
RC_DIR = os.path.join(S5_DIR, "recheck")
if os.path.isdir(RC_DIR):
    extra_files += compile_extra("operator-map-stage5-recheck", RC_DIR, ["RecheckStage5"], "RecheckStage5")
S6_DIR = os.path.join(D, "operator-map-stage6")
if os.path.isdir(S6_DIR):
    extra_files += compile_extra(
        "operator-map-stage6", S6_DIR,
        ["OperatorMapStage6", "OperatorMapStage6b", "OperatorMapStage6c", "OperatorMapStage6d",
         "OperatorMapStage6e", "OperatorMapStage6f", "OperatorMapStage6g", "OperatorMapStage6h",
         "AuditStage6", "AuditStage6b", "AuditStage6c", "AuditStage6d",
         "AuditStage6e", "AuditStage6f", "AuditStage6g", "AuditStage6h", "OperatorMapStage6All"],
        "OperatorMapStage6All",
    )
if os.path.isdir(SUB2_DIR):
    extra_files += compile_extra(
        "subspace-bridge-2", SUB2_DIR,
        ["SubspaceBridge2.Base", "SubspaceBridge2.PowerSubspaceIter", "SubspaceBridge2.Perturbation", "SubspaceBridge2.GeometricPhase", "SubspaceBridge2.ComplexShadows", "SubspaceBridge2"],
        "SubspaceBridge2",
    )

def run_named(label, script, cwd, extra_env=None):
    e = dict(os.environ)
    e.pop("PYTHONOPTIMIZE", None)
    e["PYTHONDONTWRITEBYTECODE"] = "1"
    e["GLN_REPO"] = G
    if extra_env:
        e.update(extra_env)
    rr = subprocess.run([sys.executable, script], cwd=cwd, env=e, capture_output=True, text=True)
    ok = rr.returncode == 0
    out("%-36s %s" % (label, "ok" if ok else "FAIL"))
    if not ok:
        fail("%s (exit %d)\n%s" % (label, rr.returncode, (rr.stdout + rr.stderr)[-2500:]))
    else:
        tail = [ln for ln in (rr.stdout + rr.stderr).splitlines() if ln.strip()][-3:]
        for ln in tail:
            out("  " + ln)

out()
out("Operator-map, recursion, and subspace checks")
if os.path.isfile(os.path.join(OPMAP_DIR, "audit_stage2_edges.py")):
    run_named("audit_stage2_edges.py", os.path.join(OPMAP_DIR, "audit_stage2_edges.py"), OPMAP_DIR)
if os.path.isfile(os.path.join(REC_DIR, "verify_recursion_map.py")):
    run_named("verify_recursion_map.py", os.path.join(REC_DIR, "verify_recursion_map.py"), REC_DIR)
if os.path.isfile(os.path.join(SUB_DIR, "verify_bridge.py")):
    run_named("verify_bridge.py", os.path.join(SUB_DIR, "verify_bridge.py"), SUB_DIR)
if os.path.isfile(os.path.join(S4_DIR, "verify_stage4.py")):
    run_named("verify_stage4.py", os.path.join(S4_DIR, "verify_stage4.py"), S4_DIR)
if os.path.isfile(os.path.join(S5_DIR, "verify_stage5.py")):
    s5_lp = ":".join([
        os.path.join(work, "oleans_operator-map-stage5"),
        os.path.join(work, "oleans_operator-map-stage4"),
        os.path.join(work, "oleans_opmap"),
    ])
    run_named("verify_stage5.py", os.path.join(S5_DIR, "verify_stage5.py"), S5_DIR,
              extra_env={"STAGE5_EXTRA_LEAN_PATH": s5_lp})
if os.path.isfile(os.path.join(SUB2_DIR, "verify_bridge.py")):
    run_named("subspace-bridge-2/verify_bridge.py", os.path.join(SUB2_DIR, "verify_bridge.py"), SUB2_DIR)
if os.path.isfile(os.path.join(D, "verify_all_connections.py")):
    run_named("verify_all_connections.py", os.path.join(D, "verify_all_connections.py"), D)
out()

out("Totals")
nu = sum(1 for m in bridges if m in UMBRELLAS)
out("  Lean files:   %d (%d bridges + %d umbrella modules + All.lean + %d operator-map files + %d recursion/subspace files)" % (len(order) + len(op_src) + extra_files, len(bridges) - nu, nu, len(op_src), extra_files))
out("  theorems:     %d" % T)
out("  sorry:        %d" % S)
out("  axioms:       %s" % (", ".join(sorted(U)) or "none"))
out("  test scripts: %d" % len(checks))
out("  test checks:  %d" % N_)
out("  mismatches:   %d" % M_)
finish(work)
PYEOF
