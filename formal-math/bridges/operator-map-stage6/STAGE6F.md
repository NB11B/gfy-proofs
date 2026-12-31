# Stage 6f: Systematic Test of 2-Variable Autonomous Rational Systems over $\mathbb{Q}$ for $e^x$

All Stage 6f artifacts reside in `/workspace/research/operator-map-stage6/`:
- `OperatorMapStage6f.lean` — Lean 4.34 formalization (zero `sorry`, zero `native_decide`, zero warnings).
- `AuditStage6f.lean` and `audit6f.out` — Axiom audit confirming `[propext, Classical.choice, Quot.sound]` only.
- `search6f.c`, `search6f.out`, `search6f_wide.c`, `search6f_wide.out` — Fast exhaustive C search scripts and full outputs (134,600 systems tested).
- `STAGE6F.md` — This report.

All Lean denominator hypotheses are **orbit-only**.

---

## 1. Per-Family Verdict Summary

| Family ($b' = b + 1$ unless noted) | Positive results over $\mathbb{Q}$ | Verdict for $e^x$ over $\mathbb{Q}$ | Evidence tier |
|---|---|---|---|
| **1. Multiplicative** $a' = r(x,b)\,a$ | **All $(p/q)^x$** ($p,q \in \mathbb{Z}_{>0}$) and rational powers $(p/q)^{a/c}$ (e.g. $2^x, 3^x, (\sqrt{2})^x$) | **Excluded** ($e^x$ impossible even over $\overline{\mathbb{Q}}[x][b]$) | Positive bases: **Lean-proved** (`6f`). Exclusion of $e^x$: **Unconditional by Baker's Theorem (1966)** (via Gauss/Stirling growth rate). |
| **2. Additive** $a' = a + r(x,b)$ | None ($B^x$ impossible even over $\mathbb{R}[x][b]$) | **Excluded** | **Lean-proved** (Stage 6d, `coupled2_additive_arbitrary_rat_cannot_reach_exp`). |
| **3. Affine** $a' = \alpha(x,b)\,a + \beta(x,b)$ | Inherits all Class 1 bases via $\beta = 0$ | **Not found** (22,680 tested); Taylor running-tally obstruction | **Not found** in bounded search; structural obstruction informal. |
| **4. Forward Möbius** $a' = \frac{Aa+B}{Ca+D}$ | Inherits Class 1 via $C = B = 0$ | **Not found** (29,052 tested) | **Not found** in bounded search; open theoretically. |
| **5. Nonlinear in $a$** ($b'=b+1$) | — | **Not found** (1,848 tested) | **Not found** in bounded search; open theoretically. |
| **6. Non-counter halving** $a' = a\frac{P(b)}{Q(b)},\; b' = \frac{b}{2}$ | — | **Excluded** (even over $\mathbb{R}[X]$) | **Lean-proved** (`halving_mult_cannot_reach_exp`). |
| **7. Merging $\ln 2$ + $2^{x/\ln 2}$** | — | **Fails** in 2 variables (and fails naively even in 3) | Concrete structural analysis (§4). |

---

## 2. Theoretical Analysis by Family ($b' = b + 1$, Rational Coefficients)

### 2.1 Family 1: Multiplicative $a' = a \cdot P(x, b) / Q(x, b)$ over $\mathbb{Q}[x][b]$

- **What bases $B^x$ DO occur (Lean-proved):**
  For any integer $r \ge 1$, the $\mathbb{Q}$-rational multiplier
  $$\text{gaussFactor}(r, x, b) = \frac{\prod_{i=0}^{r-1} (rb - i + x)}{r(b + x)\prod_{i=1}^{r-1} (rb - i)}$$
  telescopes identically to $a_m(x) = \prod_{j=m}^{rm-1} \bigl(1 + \frac{x}{j+1}\bigr) \to r^x$ for all $x > -1$ (`coupled2_mult_reaches_rpow_nat`).
  Taking ratios $\text{gaussFactor}(p, x, b) / \text{gaussFactor}(q, x, b)$ reaches **every positive rational base** $(p/q)^x$ on $(-1, \infty)$ (`coupled2_mult_reaches_rpow_pos_rat`). Replacing $x \mapsto \frac{a}{c} x$ ($a \in \mathbb{Z}$, $c \in \mathbb{Z}_{>0}$) reaches every rational power $(p/q)^{a/c}$ (such as $(\sqrt{2})^x$).

- **Why $e^x$ is excluded over $\mathbb{Q}[x][b]$ (Unconditional by Baker's Theorem, 1966 — informal proof):**
  Suppose $G(x) = a_0(x)\prod_{k=1}^\infty P(x, k)/Q(x, k) = e^{cx}$ on $(u, v)$ with $P, Q \in \overline{\mathbb{Q}}[x, k]$.
  1. Convergence forces $\deg_k P = \deg_k Q = d$ and $\deg_k(P - Q) \le d - 2$, and analytic continuation gives $G(z) = e^{cz}$ on $\mathbb{C} \setminus S$.
  2. Factoring over $\overline{\mathbb{Q}(z)}$, $P(z, k)/Q(z, k) = \prod_{i=1}^d \frac{k - \alpha_i(z)}{k - \beta_i(z)}$ with $\sum \alpha_i(z) = \sum \beta_i(z)$, Gauss's product formula gives
     $$G(z) = a_0(z)\prod_{i=1}^d \frac{\Gamma(1 - \beta_i(z))}{\Gamma(1 - \alpha_i(z))}.$$
  3. Along a generic ray $z = R e^{i\theta}$ avoiding poles and branch cuts, Stirling's asymptotic $\log\Gamma(1 - w) = (-w + \tfrac{1}{2})\log(-w) + w + O(1)$ applied to the Puiseux expansions of $\alpha_i(z), \beta_i(z)$ at $\infty$ forces all superlinear terms $|z|^\rho \log|z|$ ($\rho > 1$) and the $z \log z$ term $\sum (u_i - v_i) z \log z$ to cancel. The remaining linear coefficient of $z$ in $\log G(z)$ is determined purely by the linear slopes $u_i, v_i \in \overline{\mathbb{Q}}$ (roots of the top homogeneous parts of $P, Q$):
     $$c = \sum_{i=1}^d u_i \log(-u_i) - \sum_{i=1}^d v_i \log(-v_i).$$
     (For $2^x$, $u_1 = u_2 = -\tfrac{1}{2}$, $v_1 = -1$, $v_2 = 0$, giving $c = 2(-\tfrac{1}{2})\ln\tfrac{1}{2} - (-1)\ln 1 = \ln 2$.)
  4. Since every $u_i, v_i \in \overline{\mathbb{Q}}$, $c$ is a $\overline{\mathbb{Q}}$-linear combination of logarithms of algebraic numbers. By **Baker's Theorem (1966)**, if $\beta_0, \beta_1, \dots, \beta_n \in \overline{\mathbb{Q}}$ with $\beta_0 \neq 0$ and $\gamma_1, \dots, \gamma_n \in \overline{\mathbb{Q}}^\times$, then $\beta_0 + \sum_{j=1}^n \beta_j \log \gamma_j \neq 0$. Setting $\beta_0 = -1$ gives $c \neq 1$ **unconditionally**. Hence $B = e$ ($c = 1$) cannot occur for any $P, Q \in \overline{\mathbb{Q}}[x, b]$.
  *(Remark: In the simpler special case where all $u_i, v_i \in \mathbb{Q}$, $B = \prod (-u_i)^{u_i} / \prod (-v_i)^{v_i}$ is algebraic, so $B \neq e$ already follows from **Hermite's theorem (1873)** / Lindemann–Weierstrass.)*

### 2.2 Family 2: Affine $a' = \alpha(x, b)\,a + \beta(x, b)$, $b' = b + 1$

Unrolling yields $a_n = a_0 \prod_{k=1}^n \alpha_k + \sum_{k=1}^n \beta_k \prod_{j=k+1}^n \alpha_j$:
- When $\beta = 0$, this reduces to Family 1 (all $(p/q)^x$, no $e^x$).
- When $\alpha_k = 1 + O(1/k^2)$ and $\beta_k = O(1/k^2)$, the limit is $\Pi(x)\bigl(a_0(x) + \sum_{k=1}^\infty \beta_k(x)/\prod_{j=1}^k \alpha_j(x)\bigr)$, a Class 1 product times a slowly convergent series (not a hypergeometric $x^k/k!$ series).
- Classical hypergeometric/Newton representations of $e^x$ (such as $\sum x^k/k!$, or $\,_1F_1(a; b; x)$ at $a = b$) require *two* dynamic accumulators $(s_k, t_k)$ alongside $k$ (3 variables total) because $S_n = \sum_{k=0}^n x^k/k!$ satisfies a *second-order* recurrence $S_{n+1} - S_n = \frac{x}{n+1}(S_n - S_{n-1})$. Forward Horner evaluation $a_{k+1} = 1 + \frac{x}{N-k} a_k$ is non-autonomous (requires knowing $N$ in advance), while autonomous $\alpha_k = x/k, \beta_k = 1$ converges to $1$, and $\alpha_k = k/x, \beta_k = -1$ is repelling (diverges for every rational start $a_0(x) \neq e^x$).
- **Status:** No $e^x$ hit found in 22,680 bounded systems; full impossibility for general $\alpha, \beta \in \mathbb{Q}(x, b)$ (including delicate cancellations where $\prod \alpha_k$ grows algebraically like $k^c$ while $\sum \beta_k/\prod \alpha_j$ cancels) remains **open**.

### 2.3 Family 3: Forward Möbius $a' = (A(x,b)\,a + B(x,b))/(C(x,b)\,a + D(x,b))$, $b' = b + 1$

- Forward iteration computes the *left* projective matrix product $M_n \cdots M_1(a_0)$, unlike Euler's continued fraction for $e^x$ which is a *right* product $M_1 \cdots M_n(a_0)$ (requiring 3 variables $(p_n, p_{n-1}, n)$ for the convergent recurrence).
- For $M_n \cdots M_1(a_0)$ to converge to a non-algebraic limit, $M(x, k)$ must approach a scalar multiple of $I$ as $k \to \infty$, i.e. $M(x, k) = I + U(x)/k + V(x)/k^2 + \cdots$.
- **Status:** 0 hits in 29,052 bounded systems (both $O(1/k)$ and $O(1/k^2)$ perturbations); full impossibility remains **open**.

### 2.4 Non-Counter Halving $a' = a \cdot P(b)/Q(b)$, $b' = b/2$ (Lean-Proved Obstruction)

**Theorem** (`OperatorMapStage6f.halving_mult_cannot_reach_exp`): No rational halving multiplicative system $(a', b') = \bigl(a \cdot P(b)/Q(b),\; b/2\bigr)$ starting at $(1, x)$ ($P, Q \in \mathbb{R}[X]$, $Q \neq 0$) can converge to $\exp(x)$ on $(0, v)$ ($v > 0$), because the 1-step shift forces $\exp(2y) = \frac{P(2y)}{Q(2y)}\exp(y)$, i.e. $\exp(y) = P(2y)/Q(2y)$, contradicting `no_alg_exp`.

---

## 3. Exhaustive C Search Results (134,600 Systems Tested)

Detector validation: every candidate is screened at $x \in \{0, 0.25, 0.5, 1.0\}$ (250–400 steps) and rechecked at $x \in \{0, 0.25, 0.5, 0.75, 1.0\}$ in `long double` ($N = 20{,}000$–$50{,}000$ with Richardson extrapolation $2a_N - a_{N/2}$) for $L(0)=1$, $L(0.5)=L(0.25)^2$, $L(0.75)=L(0.25)L(0.5)$, $L(1)=L(0.5)^2$.

1. **Family 1 — Factored degree-2 multiplicative (`search6f.c`)**:
   - Space: $p_1, q_1, r_1, s_1 \in \{1,2,3\}$ ($p_1 \le q_1, r_1 \le s_1, p_1 q_1 = r_1 s_1$); $p_0, q_0, r_0, s_0, p_2, q_2, r_2, s_2 \in \{-2..2\}$ with matched $b^1$ coefficients.
   - Tested: **21,956** valid degree-matched pairs.
   - Hits: **10** hits, **4 distinct rates** (all exact powers of $2$):
     - $B = 2$ ($\text{rate} = +\ln 2 \approx +0.6931471802$): rediscovered Stage 6e's $2^x$!
     - $B = 1/2$ ($\text{rate} = -\ln 2 \approx -0.6931471804$)
     - $B = 4$ ($\text{rate} = +2\ln 2 \approx +1.3862943587$)
     - $B = 1/4$ ($\text{rate} = -2\ln 2 \approx -1.3862943605$)
2. **Family 1B — Unfactored degree-2 multiplicative (`search6f_wide.c`, includes irreducible quadratics)**:
   - Space: $Q = c b^2 + (q_1 + q_2 x) b + (q_3 + q_4 x + q_5 x^2)$, $P - Q = r_0 + r_1 x + r_2 x^2$, $c \in \{1, 4\}$, coeffs in $\{-2..2\}$.
   - Tested: **58,440** systems.
   - Hits: **2** hits ($B = 2$ and $B = 1/2$).
3. **Family 1C — Gauss-multiplication check ($r = 2, 3, 4, 5$)**:
   - Confirmed $2^x$ ($\text{rate} = 0.6931471794$), $3^x$ ($1.0986122872$), $4^x$ ($1.3862943595$), $5^x$ ($1.6094379107$).
4. **Family 2 — Affine (`search6f.c`)**:
   - Tested: **22,680** systems ($\alpha, \beta$ degree-1/degree-2 rational, coeffs in $\{-1, 0, 1\}$, $\beta \neq 0$).
   - Hits: **0**.
5. **Family 3 + 3B — Forward Möbius (`search6f.c` + `search6f_wide.c`)**:
   - Tested: **11,556 + 17,496 = 29,052** systems ($O(1/b)$ and $O(1/b^2)$ perturbations of $I$, $C \neq 0$).
   - Hits: **0**.
6. **Family 4 — Nonlinear in $a$ and halving $b' = b/2$ (`search6f_wide.c`)**:
   - Tested: **2,472** systems (1,848 quadratic-in-$a$ with $b'=b+1$; 624 halving $b'=b/2$).
   - Hits: **0**.

---

## 4. Merging the Two-Stage Chain ($\ln 2$ Sum + $2^{x/\ln 2}$) into One System

Consider the two $\mathbb{Q}$-rational stages:
- Stage 1: $s' = s + \frac{1}{(2k-1)(2k)}$, $k' = k + 1$, $(s_0, k_0) = (0, 1) \implies s_m \to \ln 2$.
- Stage 2: $a' = a \cdot \frac{(2k-1+y)(2k+y)}{2(k+y)(2k-1)}$, $k' = k + 1$, $(a_0, k_0) = (1, 1) \implies a_m \to 2^y$.

Can these be merged into one autonomous 2-variable rational system? **No, for three independent reasons:**
1. **State-count bottleneck (interleaving / single expression):** With 2 variables $(a, b)$, once $b = k$ is the counter, only one accumulator $a$ remains — there is no state slot for $s$. Dropping the counter $k$ to store $(a, s)$ fails because $s_k = \sum_{j=1}^k \frac{1}{(2j-1)(2j)}$ is a transcendental function of $k$ (digamma difference), so $k$ cannot be recovered rationally from $s_k$.
2. **Early-factor contamination (even in 3 variables $(a, s, k)$):** Feeding the running estimate $y_k = x / s_k$ into Stage 2 breaks the telescoping identity $\prod_{k=1}^m (\cdots) = \prod_{j=m+1}^{2m}(1 + y/j)$, which requires $y$ to be *constant* across all $k$. Because every early factor ($k = 1, 2, 3, \dots$) multiplies the infinite product permanently, replacing $x/\ln 2$ by $x/s_1 = 2x$ at $k=1$ alters the limit by an $O(1)$ non-exponential factor.
3. **Why exact rational digit packing fails:** Over $\mathbb{Q}$, denominators of $s_k$ grow like $\operatorname{lcm}(1, \dots, 2k) \approx e^{2k}$ (not fixed-width integers), and extracting two independent rational numbers $(a, s)$ from a single rational coordinate $u$ requires discontinuous operations ($\lfloor \cdot \rfloor$, $\bmod$) which are not rational functions.

---

## 5. Verification Summary

- `OperatorMapStage6f.lean` compiles cleanly under `compile.sh` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`).
- `AuditStage6f.lean` (`audit6f.out`) confirms all 6 lemmas/theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Both C search binaries compiled cleanly with `gcc -O3 -lm` and saved outputs to `search6f.out` and `search6f_wide.out`.
