# Two-Variable Rational Rules and $e^x$: Exact Impossibility, $n$-Dependent Closure, and the Operator Resolvent

**Workspace:** `/workspace/research/exp-two-variable/`  
**Verification script:** `verify_exp_rule.py` (all checks passed with exact `Fraction` / SymPy arithmetic)  
**Prior stages referenced:** Stages 1–6h (`/workspace/research/operator-map-stage6/STAGE6.md`–`STAGE6H.md`), Stage 7 (`STAGE7.md`), and `/workspace/research/emergence-engine/GENERATORS.md`.  
**Notation rule:** Exact fractions and exact symbols only (no decimals). Every claim is labeled `[symbolic-verified]`, `[numerical]`, or `[informal]`.

---

## Executive Summary

Revisiting the open question from Stages 1–6h (where a search over $32{,}045{,}818$ autonomous two-variable coupled rational rules found $0$ hits for $e^x$) alongside the user's three guiding ideas — *(i) a running tally of the previous product times the starting value*, *(ii) two remembered numbers*, and *(iii) `exp` as the byproduct of an operator acting on an operator* — yields a sharp separation:

1. **Finite iteration cannot equal $e^x$** (at any $x \in \mathbb{Q} \setminus \{0\}$ or as a function in $\mathbb{Q}[[x]]$): finitely many rational updates from rational data always yield a rational function $u_N(x) \in \mathbb{Q}(x)$, whereas $e^x$ is transcendental over $\mathbb{Q}(x)$ (and transcendental at every nonzero rational $x$ by Hermite / Lindemann–Weierstrass). Exactness for $e^x$ is therefore possible only as a **limit** ($n \to \infty$ in $\mathbb{R}$ or in the $(x)$-adic topology of $\mathbb{Q}[[x]]$). `[symbolic-verified]`
2. **With $n$-dependence allowed, two variables suffice — and realize the user's exact running-tally rule:**
   $$(t_0, s_0) = (1, 1), \qquad t_{n+1} = t_n \cdot \frac{x}{n+1}, \qquad s_{n+1} = s_n + t_{n+1}.$$
   Here $s_n(x) = \sum_{k=0}^{n} \frac{x^k}{k!} \to e^x$ both pointwise on $\mathbb{R}$ and $(x)$-adically in $\mathbb{Q}[[x]]$. Without the $\frac{1}{n+1}$ factor (which is the integration operator $J$), the exact same rule produces $s_n(x) = \frac{1 - x^{n+1}}{1 - x} \to \frac{1}{1-x}$ (rational). `[symbolic-verified]`
3. **Without $n$-dependence (autonomous maps over $\mathbb{Q}(x)$):**
   - **Autonomous affine / linear maps in ANY finite number of variables $m \ge 1$** (even if $m-1$ auxiliary coordinates diverge!) produce C-finite sequences in $n$ whose every convergent coordinate limit is a **rational function** $L(x) \in \mathbb{Q}(x)$, and therefore **can never converge to $e^x$** on any nonempty open interval (proved below via Cayley–Hamilton). `[symbolic-verified]`
   - **Autonomous general nonlinear 2-variable rational maps:**
     - Jointly convergent orbits $(u_n, v_n) \to (L_1, L_2)$ with nonzero denominators at the limit satisfy polynomial fixed-point equations (Stage 6h, Lean-proved); whenever the fixed-point locus is $0$-dimensional over $\mathbb{Q}(x)$, $L_1(x)$ is algebraic over $\mathbb{Q}(x)$ and cannot equal $e^x$. `[symbolic-verified]`
     - Skew-product counter-driven additive ($a' = a + r(x,b),\, b' = b + 1$), halving ($a' = a\,P(b)/Q(b),\, b' = b/2$), and multiplicative ($a' = a\,r(x,b),\, b' = b + 1$) classes are all excluded for $e^x$ (Stages 6d, 6f: Lean-proved for additive and halving; unconditional via Baker's theorem for multiplicative, which reaches all $(p/q)^x$ instead). `[symbolic-verified]`
     - An autonomous 2-variable rational map **can** generate the individual Taylor terms $u_n = \frac{x^n}{n!}$ via $(u', v') = \left(\frac{u \cdot x}{v},\, v + 1\right)$ from $(1, 1)$, **or** the running tally of $x^n$ via $(t', s') = (t \cdot x,\, s + t \cdot x)$, **but not both simultaneously** in the standard Taylor / Padé schemes: keeping track of *(running term $t_n$, running sum $s_n$, clock $n$ or $c_n = \frac{1}{n+1}$)* requires **three** state slots ($m = 3$, proved strict in Stages 5–6). Whether an exotic mutually coupled nonlinear 2-variable map with one diverging coordinate can bypass this 3-slot bottleneck remains open theoretically (with $0 / 32{,}045{,}818$ hits in Stage 6h). `[symbolic-verified + numerical + informal]`
4. **Operator view (resolving the 3-slot bottleneck without more scalar steps):** In Stage 7 and `GENERATORS.md`, $e^x = \operatorname{Fix}(1; J) = (I - J)^{-1}(1) = \sum_{k=0}^{\infty} J^k(1)$, where the Neumann resolvent $\mathcal{R}(A) := (I - A)^{-1}$ is literally **an operator acting on an operator**, and $J$ is one of the exact generators ($J, H, D$) that **injects $n$** into the coefficient ring ($R \mapsto R[n]$). Replacing $M_x$ by $J$ inside $\mathcal{R}(\cdot)(1)$ lifts $\frac{1}{1-x}$ directly to $e^x$. `[symbolic-verified]`

---

## 1. Question (1): Impossibility of Exact Finite Rational Iteration for $e^x$

### Theorem 1.1 (No Finite Rational Iteration Gives $e^x$) `[symbolic-verified]`
Let $(u_0, v_0) \in \mathbb{Q}(x)^2$ be rational initial data, and let
$$(u_{n+1}, v_{n+1}) = R(u_n, v_n, x, n)$$
be any recurrence whose update $R = (R_1, R_2)$ consists of rational functions in $\mathbb{Q}(u, v, x, n)$. Then for every finite integer $N \ge 0$ (assuming no denominator vanishes along the first $N$ steps):
1. **As a function / formal power series:** $u_N(x) \in \mathbb{Q}(x)$, so $u_N(x) \neq e^x$ in $\mathbb{Q}[[x]]$ and on every nonempty open interval $I \subseteq \mathbb{R}$.
2. **At any nonzero rational point:** For every $x_0 \in \mathbb{Q} \setminus \{0\}$ where the first $N$ steps are defined, $u_N(x_0) \in \mathbb{Q}$, whereas $e^{x_0}$ is transcendental (hence $u_N(x_0) \neq e^{x_0}$).

**Proof.**
1. By induction on $N$: $(u_0, v_0) \in \mathbb{Q}(x)^2$, and since $\mathbb{Q}(x)$ is a field closed under rational operations and substitution of $n \in \mathbb{Z} \subset \mathbb{Q}(x)$, $(u_N, v_N) \in \mathbb{Q}(x)^2$ for every finite $N$. To see $e^x \notin \mathbb{Q}(x)$ elementarily (without invoking Hermite's theorem): suppose $e^x = P(x)/Q(x)$ with coprime polynomials $P, Q \in \mathbb{Q}[x]$, $Q \neq 0$. Differentiating $e^x = (e^x)'$ yields $P/Q = (P'Q - PQ')/Q^2$, i.e. $PQ = P'Q - PQ'$, so $Q \mid PQ'$. Since $\gcd(P, Q) = 1$, $Q \mid Q'$, which forces $\deg Q = 0$ (so $Q$ is a nonzero constant). Then $P = P'$, which forces $\deg P = \deg P' = \deg P - 1$ if $\deg P \ge 1$, impossible; and if $P$ is constant then $P' = 0 \implies P = 0$, contradicting $e^0 = 1$. Thus $e^x \notin \mathbb{Q}(x)$ (in fact $e^x$ is transcendental over $\mathbb{Q}(x)$).
2. Evaluating $u_N \in \mathbb{Q}(x)$ at $x_0 \in \mathbb{Q} \setminus \{0\}$ yields $u_N(x_0) \in \mathbb{Q}$. By the Hermite (1873) / Lindemann–Weierstrass theorem, $e^{x_0}$ is transcendental for every nonzero algebraic (hence rational) $x_0$, so $e^{x_0} \notin \mathbb{Q}$. $\square$

### Which Notion of "Exact" Is Possible? `[symbolic-verified]`
Because finite iteration can only produce rational functions $u_N(x) \in \mathbb{Q}(x)$, producing $e^x$ "exactly" from rational rules must mean one of two limit notions:
- **Analytic limit:** $\lim_{n \to \infty} u_n(x) = e^x$ pointwise (or uniformly on compact subsets of $\mathbb{R}$ or $\mathbb{C}$).
- **Formal power series / $(x)$-adic limit:** $u_n(x) \equiv e^x \pmod{x^{d(n)}}$ with $d(n) \to \infty$ in $\mathbb{Q}[[x]]$, so $\lim_{n \to \infty} u_n = e^x$ in the $(x)$-adic topology.

Both notions are achieved simultaneously by the Taylor partial sums $s_n(x) = \sum_{k=0}^{n} \frac{x^k}{k!}$ (and by the diagonal Padé / Lambert continued-fraction convergents $r_n(x) = \frac{B_n(x) + A_n(x)}{B_n(x) - A_n(x)} \equiv e^x \pmod{x^{2n+1}}$).

---

## 2. Question (2): The $n$-Dependent Two-Variable Rule vs. Autonomous Rational Maps

### 2.1 The Exact $n$-Dependent Two-Variable Rule (The User's Running Tally) `[symbolic-verified]`
Allowing $n$ in the rational update rule, the exact two-variable system is:
$$(t_0, s_0) = (1, 1), \qquad t_{n+1} = t_n \cdot \frac{x}{n+1}, \qquad s_{n+1} = s_n + t_{n+1}.$$
By immediate induction on $n$:
$$t_n(x) = \frac{x^n}{n!}, \qquad s_n(x) = \sum_{k=0}^{n} \frac{x^k}{k!}.$$
- **Exact checks (`verify_exp_rule.py`):** Verified symbolically for all $n \le 12$, with exact rational values e.g. at $x = 1$, $s_9(1) = \frac{98641}{36288}$, and at $x = \frac{1}{2}$, $s_9\!\left(\frac{1}{2}\right) = \frac{306323443}{185794560}$.
- **Match to the user's description:** $s_n$ is the *running tally* of the *previous product* $t_n$ *times the starting value* $x$, with one additional ingredient: division by $n + 1$.

### 2.2 Why $\frac{1}{n+1}$ (Integration $J$) Is Indispensable `[symbolic-verified]`
Strip out the factor $\frac{1}{n+1}$ from the exact same two-variable rule:
$$(t_0, s_0) = (1, 1), \qquad t_{n+1} = t_n \cdot x, \qquad s_{n+1} = s_n + t_{n+1}.$$
Then $t_n = x^n$ and $s_n = \sum_{k=0}^{n} x^k = \frac{1 - x^{n+1}}{1 - x}$, which converges (for $|x| < 1$, and $(x)$-adically in $\mathbb{Q}[[x]]$) to the **rational function** $\frac{1}{1 - x}$.
- The factor $\frac{1}{n+1}$ is literally the action of the integration operator $J$ on monomials: $J(x^n) = \frac{x^{n+1}}{n+1}$, so $t_{n+1} = J(t_n)$ for $t_n = \frac{x^n}{n!}$.
- Without $n$-dependence, every monomial step multiplies by a constant independent of $n$, keeping the sequence C-finite and its generating function rational.

### 2.3 Theorem 2.1 (Autonomous Linear / Affine Maps in Any $m \ge 1$ Variables Never Reach $e^x$) `[symbolic-verified]`
Let $m \ge 1$ be any finite dimension, and consider an autonomous affine map over $\mathbb{Q}(x)$:
$$s_{n+1} = A(x)\, s_n + b(x), \qquad A(x) \in M_m(\mathbb{Q}(x)), \quad b(x) \in \mathbb{Q}(x)^m, \quad s_0(x) \in \mathbb{Q}(x)^m.$$
Let $u_n(x) = e_1^T s_n(x)$ be the first coordinate. Then:
1. **C-finite sequence:** For fixed $x$ (away from finitely many poles), the sequence $(u_n(x))_{n \ge 0}$ satisfies a constant-coefficient linear recurrence of order at most $m + 1$ with coefficients in $\mathbb{Q}(x)$, so its generating function $\sum_{n \ge 0} u_n(x) z^n \in \mathbb{Q}(x)(z)$ is rational in $z$.
2. **Rational limit (even if the other $m - 1$ coordinates diverge!):** If $\lim_{n \to \infty} u_n(x) = L(x)$ exists finitely for all $x$ in a nonempty open interval $I \subseteq \mathbb{R}$, then $L(x)$ agrees on a cofinite subset of $I$ with a **rational function** in $\mathbb{Q}(x)$.
3. **Impossibility of $e^x$:** Consequently, no autonomous linear or affine map over $\mathbb{Q}(x)$ in any finite number of variables $m$ can have a coordinate converge to $e^x$ on any nonempty open interval.

**Proof.**
Augment the state to $\tilde{s}_n = \begin{pmatrix} s_n \\ 1 \end{pmatrix} \in \mathbb{Q}(x)^{m+1}$, which satisfies the homogeneous linear iteration $\tilde{s}_{n+1} = \tilde{A}(x)\,\tilde{s}_n$ with
$$\tilde{A}(x) = \begin{pmatrix} A(x) & b(x) \\ 0 & 1 \end{pmatrix} \in M_{m+1}(\mathbb{Q}(x)).$$
Let $P(E) = \det(E I_{m+1} - \tilde{A}(x)) \in \mathbb{Q}(x)[E]$ be the characteristic polynomial of $\tilde{A}(x)$ (monic of degree $m + 1$; for $m = 2$, verified symbolically in `verify_exp_rule.py` as $(E - 1)(E^2 - \operatorname{tr}(A)\,E + \det(A))$). By the Cayley–Hamilton theorem over the field $\mathbb{Q}(x)$, $P(\tilde{A}) = 0$, so applying $e_1^T (\cdot) \tilde{s}_n$ gives the homogeneous recurrence
$$P(E)\, u_n(x) = 0 \qquad \forall n \ge 0,$$
where $(E u)_n = u_{n+1}$. This establishes (1).

For (2), factor out all powers of $(E - 1)$ in the UFD $\mathbb{Q}(x)[E]$:
$$P(E) = (E - 1)^k\, Q(E), \qquad k \ge 0, \quad Q(E) = \sum_{j=0}^{d} q_j(x)\,E^j \in \mathbb{Q}(x)[E], \quad Q(1)(x) \not\equiv 0.$$
Define $w_n(x) := (Q(E)\,u)_n(x) = \sum_{j=0}^{d} q_j(x)\, u_{n+j}(x)$. Then $(E - 1)^k w_n(x) = P(E)\, u_n(x) = 0$ for all $n \ge 0$. Let $I' \subseteq I$ be the cofinite subset obtained by deleting the finitely many poles of $s_0, A, b, q_j$ and the finitely many roots of $Q(1)(x) \in \mathbb{Q}(x) \setminus \{0\}$. For every fixed $x \in I'$:
- Since $(E - 1)^k w_n(x) = 0$ for all $n \ge 0$, the map $n \mapsto w_n(x)$ is a polynomial in $n$ of degree at most $k - 1$ (identically $0$ if $k = 0$).
- Since $u_n(x) \to L(x)$ finitely as $n \to \infty$, we have $\lim_{n \to \infty} w_n(x) = \sum_{j=0}^{d} q_j(x) L(x) = Q(1)(x)\, L(x) \in \mathbb{R}$.
- A polynomial in $n$ that approaches a finite limit as $n \to \infty$ must be constant in $n$. Hence $w_n(x) = w_0(x)$ for all $n \ge 0$, so $Q(1)(x)\, L(x) = w_0(x)$.

Therefore, for all $x \in I'$,
$$L(x) = \frac{w_0(x)}{Q(1)(x)} \in \mathbb{Q}(x),$$
where $w_0(x) = \sum_{j=0}^{d} q_j(x)\, u_j(x) \in \mathbb{Q}(x)$. Finally, (3) follows because $e^x \notin \mathbb{Q}(x)$ (Theorem 1.1). $\square$

### 2.4 Beyond Linear: General Autonomous Two-Variable Rational Maps & The 3-Slot Bottleneck
What happens when $(u_{n+1}, v_{n+1}) = R(u_n, v_n, x)$ is **nonlinear** and autonomous?

| Regime of Autonomous 2-Variable Rational Map $(u', v') = R(u, v, x)$ | Class of Limits / Behavior | Can It Reach $e^x$? | Evidence Tier |
|---|---|---|---|
| **Affine / Linear** (any $m \ge 1$, even with diverging aux vars) | Rational functions $\mathbb{Q}(x)$ (C-finite in $n$) | **No** | `[symbolic-verified]` (Theorem 2.1 above) |
| **Nonlinear, jointly convergent** $(u_n, v_n) \to (L_1, L_2)$ (nonzero denoms, $0$-dim fixed-point locus) | Algebraic functions over $\mathbb{Q}(x)$ | **No** | `[symbolic-verified]` (Stage 6h Lean fixed-point theorem + resultant elimination) |
| **Skew-product additive** $(u + r(x,v),\, v + 1)$ | Rational / digamma-type sums (no exponential) | **No** | `[symbolic-verified]` (Stage 6d Lean-proved) |
| **Skew-product halving** $(u\,P(v)/Q(v),\, v/2)$ | $q$-Pochhammer products $\prod (1 + \cdots/2^k)$ | **No** | `[symbolic-verified]` (Stage 6f Lean-proved) |
| **Skew-product multiplicative** $(u\,r(x,v),\, v + 1)$ | Gamma ratios; reaches all $(p/q)^x$ | **No** | `[symbolic-verified]` (Stage 6f: Baker's theorem) |
| **Mutually coupled nonlinear, one coord diverging** | Open class | **Not found** ($0 / 32{,}045{,}818$ rules) | `[numerical]` (Stage 6h search; theoretical impossibility still open) |

**The 3-Slot Bottleneck `[symbolic-verified + informal]`:**
Notice *why* $m = 2$ autonomous variables fall one slot short while $m = 3$ succeeds cleanly:
- **Two autonomous variables can produce the individual Taylor terms** $u_n = \frac{x^n}{n!}$ via $(u', v') = \left(\frac{u \cdot x}{v},\, v + 1\right)$ from $(1, 1)$ (verified in `verify_exp_rule.py`).
- **Two autonomous variables can produce the running tally of powers** $s_n = \sum_{k=0}^n x^k$ via $(t', s') = (t \cdot x,\, s + t \cdot x)$ from $(1, 1)$ (giving $\frac{1}{1-x}$).
- **Three autonomous variables produce $e^x$ strictly** via $(t', s', c') = \left(t x c,\, s + t x c,\, \frac{c}{1+c}\right)$ from $(1, 1, 1)$, where $c_n = \frac{1}{n+1}$ is the rational self-clock (verified in `verify_exp_rule.py`, matching Stages 5–6).
- **Even continued fractions / Padé approximants need 3 slots:** Lambert's continued fraction for $\tanh(x/2) = \frac{e^x - 1}{e^x + 1}$ generates the diagonal $[n/n]$ Padé approximants $r_n(x) = \frac{B_n + A_n}{B_n - A_n} \equiv e^x \pmod{x^{2n+1}}$ via the 3-term recurrence $A_n = (2n-1) A_{n-1} + \frac{x^2}{4} A_{n-2}$ (verified in `verify_exp_rule.py` through $n = 6$, matching $e^x$ to $x^{12}$). Because the partial quotients $2n - 1$ grow linearly in $n$, turning this into an autonomous rational map still requires storing *(current convergent, previous convergent, and the clock $n$)* — again **3** state variables.

---

## 3. Question (3): The Operator View — $e^x = \operatorname{Fix}(1; J)$ and Why $J$ Is the Shortcut

In Stage 7 (`STAGE7.md`) and `GENERATORS.md`, the exponential function appears in a completely clock-free way at the **operator level**:
$$e^x = \operatorname{Fix}(1; J) = (I - J)^{-1}(1) = \sum_{k=0}^{\infty} J^k(1), \qquad (Jf)(x) = \int_0^x f(t)\,dt.$$
This directly vindicates the user's third idea (*"`exp` may be the byproduct of an operator acting on an operator"*):

1. **Higher-order operator acting on an operator:** The Neumann resolvent $\mathcal{R}(A) := (I - A)^{-1} = \sum_{k=0}^{\infty} A^k$ is a fixed higher-order operator taking a contraction operator $A$ to its fixed-point map $g \mapsto \operatorname{Fix}(g; A)$.
2. **$J$ is the exact operator that injects $n$:** From `GENERATORS.md` (§1, Ore-algebra pushforward table), the atomic operators partition cleanly by what they inject into the coefficient recurrence ring $R$:
   - $M_x$ ($b_n = c_{n-1}$) and $S_a$ ($b_n = a^n c_n$) keep $R$ invariant ($R \mapsto R$); they inject **no $n$**.
   - $J$ ($b_n = \frac{1}{n} c_{n-1}$), $H$ ($b_n = \frac{1}{n+\beta} c_n$), and $D$ ($b_n = (n+1) c_{n+1}$) **inject $n$** ($R \mapsto R[n]$).
   - $J_q$ ($b_n = \frac{1-q}{1-q^n} c_{n-1}$) **injects $q^n$** ($R \mapsto R[Q_q]$).
3. **One single resolvent $\mathcal{R}(\cdot)(1)$ spans three worlds (`verify_exp_rule.py`, verified to $N = 20$):** `[symbolic-verified]`
   - $\mathcal{R}(M_x)(1) = (I - M_x)^{-1}(1) = \frac{1}{1-x}$ — rational (C-finite, $c_n = 1$).
   - $\mathcal{R}(J)(1) = (I - J)^{-1}(1) = e^x$ — holonomic / D-finite ($c_n = \frac{1}{n!}$; $J$ supplies the $\frac{1}{n+1}$ factor automatically!).
   - $\mathcal{R}(J_{1/2})(1) = (I - J_{1/2})^{-1}(1) = e_{1/2}(x)$ — $q$-holonomic ($c_0, \dots, c_5 = 1, 1, \frac{2}{3}, \frac{8}{21}, \frac{64}{315}, \frac{1024}{9765}$).

**Takeaway:** The shortcut to $e^x$ is not adding more scalar rational steps inside an autonomous 2-variable loop — it is **lifting one level to the operator $J$** (which carries the $\frac{1}{n+1}$ clock intrinsically in its action on degrees) and applying the resolvent $(I - J)^{-1}$ to $1$.
