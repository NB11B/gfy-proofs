# Stage 6e: Disproof of Class B over $\mathbb{R}[x][b]$ and Explicit 2-Variable Multiplicative Systems for $2^x$ (over $\mathbb{Q}$) and $\exp(x)$ (over $\mathbb{R}$)

All new files for Stage 6e reside in `/workspace/research/operator-map-stage6/`:
- `OperatorMapStage6e.lean` — Lean 4.34 formalization (zero `sorry`, zero `native_decide`, zero warnings).
- `AuditStage6e.lean` and `audit6e.out` — Axiom audit confirming `[propext, Classical.choice, Quot.sound]` only.
- `STAGE6E.md` — This report.

All denominator nonvanishing hypotheses are **orbit-only** (asserted only along actual orbits $(x, k + 1)$ for $k \in \mathbb{N}$).

---

## 1. The Gap in the Stage 6d Informal Sketch for Class B

The Stage 6d informal sketch claimed that no counter-driven multiplicative system
$$(a', b') = \left(a \cdot \frac{P(x, b)}{Q(x, b)},\; b + 1\right), \qquad (a_0, b_0) = \left(\frac{N_0(x)}{D_0(x)},\; 1\right)$$
with $P, Q \in \mathbb{R}[x][b]$ ($Q \neq 0$) could converge to $\exp(x)$ on an open interval, arguing that zero/pole cancellation of
$$\prod_{k=1}^\infty \frac{P(z, k)}{Q(z, k)} = \prod_{i=1}^d \frac{\Gamma(1 - \beta_i(z))}{\Gamma(1 - \alpha_i(z))}$$
would pair each non-constant algebraic branch $\alpha_i(z)$ with a single branch $\beta_{\sigma(i)}(z)$ up to an integer shift $\beta_{\sigma(i)}(z) - \alpha_i(z) \equiv s_i \in \mathbb{Z}$.

**That pairing step is false.** Several branches of $P(z, k) = 0$ can conspire to cancel a *single* branch of $Q(z, k) = 0$ via **Legendre's duplication formula** (and more generally Gauss's multiplication formula):
$$\Gamma(w)\,\Gamma\!\left(w + \tfrac{1}{2}\right) = 2^{1 - 2w}\sqrt{\pi}\,\Gamma(2w).$$
Concretely, the two numerator branches $k = \frac{1 - x}{2}$ and $k = -\frac{x}{2}$ of
$$P(x, k) = (2k - 1 + x)(2k + x)$$
together vanish at $x = -1, -2, -3, \dots$ (each with multiplicity $1$), matching the single denominator branch $k = -x$ of
$$Q(x, k) = 2(k + x)(2k - 1) = 4(k + x)\!\left(k - \tfrac{1}{2}\right).$$
Their ratio satisfies $\deg_k P = \deg_k Q = 2$, $\operatorname{lc}_k P = \operatorname{lc}_k Q = 4$, and $\deg_k(P - Q) = 0 \le 2 - 2$, and the finite partial product telescopes identically to
$$\prod_{k=1}^m \frac{(2k - 1 + x)(2k + x)}{2(k + x)(2k - 1)} = \prod_{j=m+1}^{2m} \left(1 + \frac{x}{j}\right) \xrightarrow{m \to \infty} \exp(x \ln 2) = 2^x.$$
Over $\mathbb{R}[x][b]$, rescaling $x \mapsto x / \ln 2$ therefore produces $\exp(x)$ directly, **disproving** the conjectured impossibility of Class B over $\mathbb{R}[x][b]$.

---

## 2. Settled in Lean 4.34 (Machine-Verified, Standard Axioms Only)

### 2.1 Explicit $\mathbb{Q}$-Rational 2-Variable System for $2^x$

**Theorem** (`OperatorMapStage6e.coupled2_mult_reaches_rpow_two`):
For every real $x > -1$, the autonomous 2-variable counter-driven multiplicative rational system
$$(a', b') = \left(a \cdot \frac{(2b - 1 + x)(2b + x)}{2(b + x)(2b - 1)},\; b + 1\right), \qquad (a_0, b_0) = (1, 1)$$
(using only $\{+, -, \times, \div\}$ and integer constants $1, 2$):
1. has nonzero denominators $2((k + 1) + x)(2(k + 1) - 1) \neq 0$ along every step $k \in \mathbb{N}$ of the orbit, and
2. satisfies $\lim_{m \to \infty} a_m(x) = 2^x$.

**Proof structure:**
1. **Exact finite telescoping** (`legendre_orbit_eq`): By induction on $m$,
   $$a_m(x) = \prod_{j=m}^{2m-1} \left(1 + \frac{x}{j + 1}\right)$$
   for every $x > -1$ and $m \in \mathbb{N}$.
2. **Harmonic block limit** (`tendsto_harmonic_block`): Using $\frac{1}{j+2} \le \ln\frac{j+2}{j+1} \le \frac{1}{j+1}$ and telescoping, $\sum_{j=m}^{2m-1} \frac{1}{j+1} \to \ln 2$.
3. **Log-linearization** (`abs_log_one_add_sub_le`, `tendsto_prod_block`): Using $|\ln(1 + t) - t| \le 2t^2$ for $t \ge -\frac{1}{2}$, $\ln a_m(x) = \sum_{j=m}^{2m-1} \ln\!\left(1 + \frac{x}{j+1}\right) \to x \ln 2$, hence $a_m(x) \to \exp(x \ln 2) = 2^x$.

### 2.2 Disproof of Class B over $\mathbb{R}[x][b]$

**Theorem** (`OperatorMapStage6e.coupled2_mult_reaches_exp_over_R`):
There exist explicit bivariate polynomials $P_{\exp}, Q_{\exp} \in \mathbb{R}[x][b]$ ($Q_{\exp} \neq 0$, degree $2$ in $b$) and rational start $N_0 = 1$, $D_0 = 1$:
$$P_{\exp}(x, b) = \left(2b - 1 + \frac{x}{\ln 2}\right)\!\left(2b + \frac{x}{\ln 2}\right), \qquad Q_{\exp}(x, b) = 2\left(b + \frac{x}{\ln 2}\right)(2b - 1),$$
such that for every $x > -\ln 2$ (and in particular on any open interval $(u, v) \subseteq (-\ln 2, \infty)$):
1. $D_0(x) \neq 0$ and $Q_{\exp}(x, k + 1) \neq 0$ for all $k \in \mathbb{N}$ (orbit-only), and
2. the counter-driven multiplicative iteration $(a', b') = \bigl(a \cdot P_{\exp}(x, b) / Q_{\exp}(x, b),\; b + 1\bigr)$ starting at $(1, 1)$ converges to $\exp(x)$.

### 2.3 Remark on Class B over $\mathbb{Q}[x][b]$ (Informal, Open)

By the same telescoping construction with integer ratio $r \ge 2$ (and ratios of such products), every rational-base exponential $(p/q)^x$ ($p, q \in \mathbb{Z}_{>0}$) is reachable at $m = 2$ in Class B over $\mathbb{Q}[x][b]$. Whether $\exp(x) = e^x$ itself is unreachable in Class B when coefficients are restricted to $\mathbb{Q}[x][b]$ (no transcendental constant such as $1 / \ln 2$) remains **open**: Gauss's multiplication formula only generates bases $B \in \overline{\mathbb{Q}}$ (never $e$, which is transcendental), but ruling out all possible higher-degree algebraic-branch cancellations over $\mathbb{Q}[x][b]$ requires classifying all zero-free ratios of $\Gamma$-functions of algebraic functions (and transcendence of $e$).

---

## 3. Secondary Note: The Affine Class $a' = \alpha(x, b)\,a + \beta(x, b)$, $b' = b + 1$ (Informal)

1. **Over $\mathbb{R}[x][b]$** (and for $2^x$ over $\mathbb{Q}[x][b]$), the affine class strictly contains Class B ($\beta = 0$), so it already reaches $\exp(x)$ over $\mathbb{R}[x][b]$ and $2^x$ over $\mathbb{Q}[x][b]$.
2. **Can an affine recurrence over $\mathbb{Q}[x][b]$ smuggle in the Taylor series $\sum x^k / k!$ (running term $t' = t x / k$ plus running sum $s' = s + t$)?**
   Unrolling $a_{n+1} = \alpha_n a_n + \beta_n$ gives
   $$a_n = a_0 \prod_{k=1}^n \alpha_k + \sum_{k=1}^n \beta_k \prod_{j=k+1}^n \alpha_j.$$
   - Forward Horner evaluation of $\sum_{k=0}^N x^k / k!$ requires $a_{k+1} = 1 + \frac{x}{N - k} a_k$, which depends on the stopping index $N$ (non-autonomous).
   - In autonomous forward order $b' = b + 1$, the partial sum $S_n = \sum_{k=0}^n x^k / k!$ satisfies a *second-order* recurrence $S_{n+1} - S_n = \frac{x}{n+1}(S_n - S_{n-1})$, not a first-order affine recurrence in $(a, b, x)$ alone.
   - If $\alpha_k \to 0$ (e.g. $\alpha_k = x/k$, $\beta_k = 1$), the tail products decay too fast and $a_n \to 1$. If $\alpha_k$ grows like $k/x$ so that $\prod \alpha_j \sim n!/x^n$, the recurrence is repelling and diverges for every rational start $a_0(x) \neq \exp(x)$. If $\alpha_k = 1 + O(1/k^2)$, the limit is $\Pi(x)\bigl(a_0(x) + \sum_{k=1}^\infty \beta_k(x) / \prod_{j=1}^k \alpha_j(x)\bigr)$, where $\Pi(x)$ is already a Class B product and the sum has $O(1/k^2)$ terms rather than $x^k/k!$.
   - Thus, while a 2-variable autonomous rational system *cannot* stably smuggle in the Taylor running-tally mechanism over $\mathbb{Q}[x][b]$, it **does** bypass that barrier for $2^x$ (over $\mathbb{Q}$) and $\exp(x)$ (over $\mathbb{R}$) via the multiplicative Legendre-duplication telescoping above.

---

## 4. Verification Summary

- `OperatorMapStage6e.lean` compiles cleanly under `compile.sh` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`).
- `AuditStage6e.lean` (`audit6e.out`) confirms all 6 lemmas/theorems depend only on `[propext, Classical.choice, Quot.sound]`.
