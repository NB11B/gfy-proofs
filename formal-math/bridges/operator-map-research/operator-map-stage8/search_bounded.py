"""Stage 8 bounded enumerator.

Semantics are symbolic (sympy). Every sympy call that can hang (integrate, lambdify,
numeric evaluation, resolvent solving) runs inside a worker process that is killed and
restarted if it exceeds a per-call time limit. Numeric signatures (mpmath, 25 digits,
rounded to 18 digits) are used only to group expressions by value; every reported witness
is re-verified separately (verify.py).

Expression nodes and sizes: see SUMMARY.md.
"""
import sys, time, json, pickle
import multiprocessing as mp_proc
import sympy as sp
import mpmath as mp
from catalog import *
from engine import size, show

X, Y, T = sp.symbols("x y _t", real=True)

LEVEL = int(sys.argv[1]) if len(sys.argv) > 1 else 0
ARITY = sys.argv[2] if len(sys.argv) > 2 else "unary"
MAXS = int(sys.argv[3]) if len(sys.argv) > 3 else 1
TIME_BUDGET = float(sys.argv[4]) if len(sys.argv) > 4 else 60
CALL_LIMIT = float(sys.argv[5]) if len(sys.argv) > 5 else 2.0
mp.mp.dps = 25

POINTS = [(mpf(p), None) for p in U_POINTS] if ARITY == "unary" else [(mpf(a), mpf(b)) for a, b in B_POINTS]

# ---------------------------------------------------------------- worker
def _sig_of_expr(e):
    if e is None: return None
    if e.has(sp.oo, -sp.oo, sp.zoo, sp.nan): return None
    f = sp.lambdify((X, Y), e, modules="mpmath")
    vals = []; ok = 0
    for x, y in POINTS:
        try:
            v = f(x, y if y is not None else mp.mpf(0))
            if isinstance(v, mp.mpc):
                if abs(v.imag) > mp.mpf(10)**(-15): v = None
                else: v = v.real
        except Exception:
            v = None
        r = rnd(v)
        if r is not None: ok += 1
        vals.append(r)
    if ok < 3: return None
    return tuple(vals)

def _worker(conn):
    mp.mp.dps = 25
    while True:
        try:
            msg = conn.recv()
        except EOFError:
            return
        kind = msg[0]
        try:
            if kind == "J":
                e = msg[1]
                r = sp.integrate(e.subs(X, T), (T, 0, X))
                conn.send(("ok", r, _sig_of_expr(r)))
            elif kind == "sig":
                conn.send(("ok", None, _sig_of_expr(msg[1])))
            elif kind == "FIX":
                g, desc = msg[1], msg[2]
                r = op_apply_symbolic(("res", desc), g)
                if r is not None:
                    r = sp.simplify(r) if sp.count_ops(r) < 80 else r
                conn.send(("ok", r, _sig_of_expr(r) if r is not None else None))
            elif kind == "APP":
                desc, g = msg[1], msg[2]
                r = op_apply_symbolic(desc, g)
                if r is not None and sp.count_ops(r) < 80:
                    r = sp.simplify(r)
                conn.send(("ok", r, _sig_of_expr(r) if r is not None else None))
            elif kind == "expr":
                # generic: msg[1] is a callable built below by name
                r = OPS[msg[1]](*msg[2])
                conn.send(("ok", r, _sig_of_expr(r)))
            else:
                conn.send(("err", None, None))
        except Exception as ex:
            conn.send(("err", None, None))

class Worker:
    def __init__(self):
        self.p = None; self.timeouts = 0; self.calls = 0
        self.start()
    def start(self):
        ctx = mp_proc.get_context("fork")
        self.conn, child = ctx.Pipe()
        self.p = ctx.Process(target=_worker, args=(child,), daemon=True)
        self.p.start()
    def call(self, msg, limit=None):
        limit = CALL_LIMIT if limit is None else limit
        self.calls += 1
        try:
            self.conn.send(msg)
        except Exception:
            self.restart(); return None
        if self.conn.poll(limit):
            try:
                st, r, sig = self.conn.recv()
            except Exception:
                self.restart(); return None
            if st != "ok": return None
            return (r, sig)
        self.timeouts += 1
        self.restart()
        return None
    def restart(self):
        try:
            self.p.kill(); self.p.join()
        except Exception:
            pass
        self.start()

W = Worker()

# ---------------------------------------------------------------- classes
classes = {}   # sig -> (size, tree, expr)
by_size = {}

def add_class(t, e, s, sig="compute"):
    if sig == "compute":
        res = W.call(("sig", e))
        if res is None: return False
        sig = res[1]
    if sig is None or sig in classes: return False
    classes[sig] = (s, t, e)
    by_size.setdefault(s, []).append(sig)
    return True

def target_sigs():
    out = {}
    names = UNARY if ARITY == "unary" else BINARY
    for n in names:
        out[n] = tuple(rnd(catalog_value(n, x, y)) for x, y in POINTS)
    return out

def matches(sig, ts):
    good = 0
    for a, b in zip(sig, ts):
        if b is None: continue
        if a is None or a != b: return False
        good += 1
    return good >= 3

def match_targets(tsigs, found):
    for n, ts in tsigs.items():
        if n in found: continue
        for s in sorted(by_size):
            hit = None
            for sig in by_size[s]:
                if matches(sig, ts):
                    hit = classes[sig]; break
            if hit:
                found[n] = hit; break

# ---------------------------------------------------------------- operators
# Operator trees are represented by an action descriptor:
#   ('sum', [(coeff, kind, param), ...])  kind 'int' power of J, or 'frac'
#   ('comp', A, B)  apply B then A
#   ('exp', c)      e^{cJ}
#   ('res', A)      (I - A)^{-1}
# For L2 only 'sum' with integer powers is generated.

def is_const_expr(e):
    return not (e.has(X) or e.has(Y))

def op_apply_symbolic(desc, g):
    """Return sympy expression for desc applied to function g(x) (y parameter)."""
    k = desc[0]
    if k == "sum":
        out = 0
        for c, kind, p in desc[1]:
            if kind == "int":
                # J^p g = 1/(p-1)! int_0^x (x-t)^{p-1} g(t) dt
                integ = sp.integrate(((X - T)**(p-1) * g.subs(X, T)), (T, 0, X)) / sp.factorial(p-1)
            else:
                a = sp.Rational(p[0], p[1])
                integ = sp.integrate(((X - T)**(a-1) * g.subs(X, T)), (T, 0, X)) / sp.gamma(a)
            out = out + c * integ
        return out
    if k == "comp":
        inner = op_apply_symbolic(desc[2], g)
        return op_apply_symbolic(desc[1], inner)
    if k == "exp":
        c = desc[1]
        # e^{cJ} g = g + int_0^x c * I0? use series kernel: d/dx ...
        # e^{cJ} g (x) = g(x) + ∫_0^x c * hyper/bessel kernel. Use: solution of u' = g' + c u? 
        # Simpler: e^{cJ} g = sum c^n J^n g / n!. Closed form:
        # (e^{cJ} g)(x) = g(x) + ∫_0^x c * besselI(0?) ...
        # Use the formula: u = e^{cJ} g solves u' - c u = g' , u(0)=g(0)  (since d/dx J = identity on the right, check)
        # Check: d/dx e^{cJ} g = e^{cJ} g' + ? No. d/dx J h = h. d/dx J^n h = J^{n-1} h.
        # d/dx e^{cJ} g = sum_{n>=1} c^n J^{n-1} g / n!  != c e^{cJ} g + ...
        # Actually d/dx (J^n g) = J^{n-1} g, so d/dx e^{cJ} g = c e^{cJ} (??) Let's derive:
        # d/dx sum c^n/n! J^n g = sum_{n>=1} c^n/n! J^{n-1} g = c sum_{m>=0} c^m/(m+1)! J^m g. Not proportional.
        # Kernel form: J^n g(x) = ∫_0^x (x-t)^{n-1}/(n-1)! g(t) dt
        # sum_{n>=1} c^n/n! (x-t)^{n-1}/(n-1)! = c * sum_{m>=0} c^m (x-t)^m / ((m+1)! m!)
        # = c * (I_1(2 sqrt(c (x-t))) / sqrt(c (x-t)))  (modified Bessel)
        xv = X
        ker = sp.sqrt(c / (X - T)) * sp.besseli(1, 2*sp.sqrt(c*(X - T)))
        return g + sp.integrate(ker * g.subs(X, T), (T, 0, X))
    if k == "res":
        A = desc[1]
        # solve f = g + A f. Only implemented when A is a sum of J powers (integer), via ODE.
        return resolvent_sum(A, g)
    raise ValueError(k)

def resolvent_sum(A, g):
    """f = g + A f, A = sum c_k J^k (integer k). Differentiate m = max k times:
    f^{(m)} - sum c_k f^{(m-k)} = g^{(m)}, with initial conditions from the equation."""
    if A[0] != "sum" or any(kind != "int" for _, kind, _ in A[1]):
        return resolvent_generic(A, g)
    terms = A[1]
    if not terms:
        return g
    m = max(p for _, _, p in terms)
    f = sp.Function("f")
    lhs = sp.diff(f(X), X, m)
    for c, _, p in terms:
        lhs = lhs - c * sp.diff(f(X), X, m - p)
    rhs = sp.diff(g, X, m)
    ode = sp.Eq(lhs, rhs)
    # initial conditions: f^{(j)}(0) determined by differentiating the equation j times, j < m
    # f = g + sum c_k J^k f ; J^k f vanishes to order k at 0.
    ics = {}
    # Build jet: compute derivatives of f at 0 iteratively.
    # f^{(j)} = g^{(j)} + sum c_k D^j J^k f. D^j J^k f = J^{k-j} f if k > j; f^{(j-k)} if k <= j; and J^r f (0) = 0.
    # For k <= j, D^j J^k f (0) = f^{(j-k)}(0).
    vals = {}
    for j in range(m):
        val = sp.diff(g, X, j).subs(X, 0)
        for c, _, p in terms:
            if p <= j:
                val = val + c * vals[j - p]
        vals[j] = sp.simplify(val)
        ics[sp.diff(f(X), X, j).subs(X, 0)] = vals[j]
    sol = sp.dsolve(ode, f(X), ics=ics)
    return sol.rhs

def resolvent_generic(A, g):
    # Picard iteration in symbolic form, truncated; then identify closed form if series stabilizes? 
    # Not reliable. Return None to skip.
    return None

def op_desc_from_tree(t, consts):
    """Convert operator tree to descriptor. consts maps nothing; coefficients are sympy."""
    h = t[0]
    if h == "Jp":
        return ("sum", [(sp.Integer(1), "int", t[1])])
    if h == "Ja":
        return ("sum", [(sp.Integer(1), "frac", (t[1], t[2]))])
    if h == "scale":
        c = consts[t[1]]
        d = op_desc_from_tree(t[2], consts)
        return scale_desc(c, d)
    if h in ("oadd", "osub"):
        a = op_desc_from_tree(t[1], consts); b = op_desc_from_tree(t[2], consts)
        return add_desc(a, b, -1 if h == "osub" else 1)
    if h == "ocomp":
        return ("comp", op_desc_from_tree(t[1], consts), op_desc_from_tree(t[2], consts))
    if h == "oexp":
        return ("exp", consts[t[1]])
    if h == "Res":
        return ("res", op_desc_from_tree(t[1], consts))
    raise ValueError(h)

def scale_desc(c, d):
    if d[0] == "sum":
        return ("sum", [(c*cc, kind, p) for cc, kind, p in d[1]])
    return ("comp", ("sum", [(c, "int", 0)]), d)  # placeholder, handled specially

def add_desc(a, b, sgn):
    if a[0] == "sum" and b[0] == "sum":
        return ("sum", list(a[1]) + [(sgn*cc, kind, p) for cc, kind, p in b[1]])
    return ("linsum", a, b, sgn)
