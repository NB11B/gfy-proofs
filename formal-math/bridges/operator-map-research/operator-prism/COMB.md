# The Comb-Maker, Missing Operators & Seeds, Rigorous Resolvents, and Takagi Non-Cancellation

**Workspace:** `/workspace/research/operator-prism/`  
**Verification script:** `prism_extensions.py` (run with `/workspace/research/operator-map-stage6/.venv6h/bin/python`, SymPy exact verification; all checks pass).  
**Convention:** On $(0, \infty)$, $\mathcal{M}[f](s) = \int_0^\infty x^{s-1} f(x)\,dx$. On $(0, R)$ ($R > 0$), $\mathcal{M}_{(0,R)}[f](s) = \int_0^R x^{s-1} f(x)\,dx$.  
**Notation rule:** Exact fractions and exact symbols throughout; zero decimals in any reported result. Where numerical root locations are shown for non-lattice transcendental equations, they are given as exact rational approximations (continued-fraction convergents) and labeled `[numerical]`.  
**Claim labels:** Every claim is labeled `[proved]`, `[symbolic-verified]`, `[numerical]`, or `[formal/informal]`.

---

## 1. The Comb-Maker: $\mathrm{Fix}(\cdot; c\,S_a)$

### 1.1 Rigorous Theorem, Strip of Validity, and Conditions on $c$ and $a$ `[proved]` `[symbolic-verified]`

Let $f : (0, \infty) \to \mathbb{C}$ have a non-empty Mellin strip of absolute convergence $(\alpha, \beta)$, meaning $f \in L^1((0,\infty), x^{\sigma-1}\,dx)$ for every $\sigma \in (\alpha, \beta)$. Let $a > 0$ ($a \ne 1$) and $c \in \mathbb{C} \setminus \{0\}$, and set
$$s_0 := \frac{\ln(1/|c|)}{\ln(1/a)}.$$
Consider the scaling fixed-point equation
$$g = f + c\,S_a g, \qquad (S_a g)(x) = g(ax).$$

**Theorem (Comb-Maker).**
1. **Case $0 < a < 1$:** Suppose $\alpha < s_0$. Then for every $\sigma \in \big(\alpha, \min(\beta, s_0)\big)$, $|c|\,a^{-\sigma} < 1$, and the Neumann series
   $$g(x) = \sum_{n=0}^{\infty} c^n f(a^n x)$$
   converges absolutely in $L^1((0,\infty), x^{\sigma-1}\,dx)$ (and pointwise a.e.). By Tonelli/Fubini, on the strip $\alpha < \operatorname{Re}(s) < \min(\beta, s_0)$,
   $$\mathcal{M}[g](s) = \sum_{n=0}^{\infty} c^n a^{-ns}\,\mathcal{M}[f](s) = \frac{\mathcal{M}[f](s)}{1 - c\,a^{-s}}.$$
2. **Case $a > 1$:** Suppose $s_0 < \beta$. Then for every $\sigma \in \big(\max(\alpha, s_0), \beta\big)$, $|c|\,a^{-\sigma} < 1$, the Neumann series converges in $L^1((0,\infty), x^{\sigma-1}\,dx)$, and the identical formula $\mathcal{M}[g](s) = \frac{\mathcal{M}[f](s)}{1 - c\,a^{-s}}$ holds on $\max(\alpha, s_0) < \operatorname{Re}(s) < \beta$.
3. **Meromorphic continuation and comb poles:** Wherever $\mathcal{M}[f](s)$ continues meromorphically, $\mathcal{M}[g](s)$ continues meromorphically and acquires a vertical comb of simple poles (where $\mathcal{M}[f](s_k) \ne 0$) at the roots of $1 - c\,a^{-s} = 0$. For $c > 0$:
   $$s_k = \frac{\ln(1/c)}{\ln(1/a)} + \frac{2\pi i k}{\ln(1/a)} \qquad (k \in \mathbb{Z}).$$

*Proof:* For each $n \ge 0$, $\int_0^\infty x^{\sigma-1} |c^n f(a^n x)|\,dx = (|c|\,a^{-\sigma})^n \int_0^\infty u^{\sigma-1}|f(u)|\,du$. Since $\ln(1/a) > 0$ for $0 < a < 1$ (resp. $< 0$ for $a > 1$), $|c|\,a^{-\sigma} < 1 \iff \sigma < s_0$ (resp. $\sigma > s_0$). Summing over $n \ge 0$ gives finite $L^1$-norm, so Fubini justifies interchanging $\sum_{n=0}^\infty$ and $\int_0^\infty$. $\square$

- **Example on $e^{-x}$** ($\alpha = 0, \beta = +\infty$): For $0 < c < 1$ and $0 < a < 1$, we have $s_0 = \frac{\ln(1/c)}{\ln(1/a)} > 0 = \alpha$, so the strip of absolute convergence is $0 < \operatorname{Re}(s) < \frac{\ln(1/c)}{\ln(1/a)}$, and $\mathcal{M}[g](s) = \frac{\Gamma(s)}{1 - c\,a^{-s}}$. Since $\Gamma(s)$ has no zeros in $\mathbb{C}$, **every tooth** $s_k$ ($k \in \mathbb{Z}$) is a genuine simple pole `[proved]`.

### 1.2 How Cantor and Takagi Arise from the Comb-Maker `[proved]` `[symbolic-verified]`

- **Cantor ($c = \frac{1}{2}, a = \frac{1}{3}$):**
  - Pure comb-maker on $e^{-x}$: $g = e^{-x} + \frac{1}{2} S_{1/3} g$ gives $\mathcal{M}[g](s) = \frac{\Gamma(s)}{1 - \frac{1}{2} 3^s} = \Gamma(s)\frac{2}{2 - 3^s}$, with comb $s_k = \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$ ($k \in \mathbb{Z}$).
  - Actual Cantor Laplace function $g_C(x) = \int_0^1 e^{-xt}\,d\mu_C(t)$ satisfies $g_C(x) = \frac{1 + e^{-2x/3}}{2}\,g_C(x/3)$, which rewrites as
    $$g_C = f_C + \frac{1}{2} S_{1/3} g_C, \qquad f_C(x) := \frac{1}{2} e^{-2x/3} g_C\!\left(\frac{x}{3}\right) = \frac{1}{2} \int_0^1 e^{-x(t+2)/3}\,d\mu_C(t).$$
    Here $\mathcal{M}[f_C](s) = \frac{3^s}{2}\Gamma(s) E_C(s)$ where $E_C(s) = \int_0^1 (t+2)^{-s}\,d\mu_C(t)$ is **entire** (since $t + 2 \in [2, 3]$). Applying the comb-maker with $c = \frac{1}{2}, a = \frac{1}{3}$ yields
    $$\mathcal{M}[g_C](s) = \frac{\frac{3^s}{2}\Gamma(s) E_C(s)}{1 - \frac{1}{2} 3^s} = \Gamma(s)\,\frac{3^s}{2 - 3^s}\,E_C(s) = \Gamma(s)\,Z_C(s).$$
    Thus replacing the constant $\frac{1}{2}$ by the exponential coefficient $\frac{1 + e^{-2x/3}}{2}$ preserves the denominator $1 - \frac{1}{2} 3^s$ (hence the **exact comb positions** $\frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$) and only replaces the numerator by the entire residue-shaping factor $\frac{3^s}{2} E_C(s)$!

- **Takagi ($c = \frac{1}{4}, a = \frac{1}{2}$):**
  - The Takagi function satisfies $T(t) = \frac{1}{2} T(2t) + t$ on $[0, \frac{1}{2}]$. Splitting $g_T(x) = \int_0^1 e^{-xt} T(t)\,dt = \int_0^{1/2} + \int_{1/2}^1$ gives
    $$g_T = f_T + \frac{1}{4} S_{1/2} g_T, \qquad f_T(x) := \int_0^{1/2} t e^{-xt}\,dt + \int_{1/2}^1 e^{-xt} T(t)\,dt.$$
    Its Mellin transform is $\mathcal{M}[f_T](s) = \Gamma(s)\left(\frac{2^{s-2}}{2 - s} + E_T(s)\right)$ with $E_T(s) = \int_{1/2}^1 t^{-s} T(t)\,dt$ entire. Dividing by the comb-maker denominator $1 - \frac{1}{4} 2^s = 1 - 2^{s-2}$ gives
    $$\mathcal{M}[g_T](s) = \Gamma(s)\,\frac{1}{1 - 2^{s-2}}\left(\frac{2^{s-2}}{2 - s} + E_T(s)\right),$$
    with comb at $s_k = \frac{\ln 4}{\ln 2} + \frac{2\pi i k}{\ln 2} = 2 + \frac{2\pi i k}{\ln 2}$ ($k \in \mathbb{Z}$), and a **double pole** at $s = 2$ caused by the $\frac{1}{2 - s}$ factor from the linear term $t$ on $[0, \frac{1}{2}]$.

### 1.3 Where the Fractal Comes From: Copies and Scale (DTBR: D and T) `[proved]`

When a self-similar object splits into $N$ equal-weight copies ($c = \frac{1}{N}$) at contraction scale $a = \frac{1}{M}$ ($M > 1$), the comb-maker puts the leading real pole at
$$s_0 = \frac{\ln(1/c)}{\ln(1/a)} = \frac{\ln N}{\ln M} = \frac{\ln(\text{copies})}{\ln(1/\text{scale})}.$$
In DTBR moves, **$D$ (double)** produces $N = 2$ copies ($c = \frac{1}{2}$) and **$T$ (triple)** sets the scale factor $M = 3$ ($a = \frac{1}{3}$). Their log ratio is $\frac{\ln 2}{\ln 3}$ — the Cantor dimension — and the imaginary spacing $\frac{2\pi i}{\ln 3}$ is fixed by the scale $T$ alone.

---

## 2. Missing Operators

| Operator | Exact Mellin / Dual Rule | Why / Effect on Spectrum | Status |
|---|---|---|---|
| **Exponential weight** $E_\rho: f(x) \mapsto e^{-\rho x} f(x)$ ($\rho > 0$) | $\mathcal{M}[e^{-\rho x} f](s) = \frac{1}{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty} \rho^{-z}\Gamma(z)\mathcal{M}[f](s-z)\,dz$. Formally $\sum_{m=0}^\infty \frac{(-\rho)^m}{m!}\mathcal{M}[f](s+m) = e^{-\rho E_s}\mathcal{M}[f](s)$. Laplace side: $\mathcal{L}[e^{-\rho x}f](u) = \mathcal{L}[f](u+\rho)$. | **Not a finite multiplier in $s$** — it is a Mellin–Barnes convolution (an infinite-order forward shift in $s$), dual to the infinite-order backward shift $e^{\rho E_n^{-1}}$ in $n$-space (`DD_UNIFY.md`). This is why $\rho \ne 0$ breaks finite-order Ore recurrences and is the true refractor into fractal DD space. | `[proved]` / `[symbolic-verified]` on $x^{1/2}e^{-x}$ ($\rho = \frac{1}{3}$, shift series matches exact) |
| **Borel / Laplace** $\mathcal{B}^{-1}\Phi(x) = \int_0^\infty e^{-t}\Phi(xt)\,dt$; $\mathcal{L}\phi(x) = \int_0^\infty e^{-xt}\phi(t)\,dt$ | $\mathcal{M}[\mathcal{B}^{-1}\Phi](s) = \Gamma(1-s)\mathcal{M}[\Phi](s)$; equivalently $\mathcal{M}[\mathcal{B}F](s) = \frac{\mathcal{M}[F](s)}{\Gamma(1-s)}$. For $\mathcal{L}$: $\mathcal{M}[\mathcal{L}\phi](s) = \Gamma(s)\mathcal{M}[\phi](1-s)$. | Pure multiplier in $s$: $\mathcal{B}^{-1}$ adds the right half-line of poles $s = 1, 2, 3, \dots$ (e.g. sends $e^{-x}$ with $\Gamma(s)$ to $(1+x)^{-1}$ with $\Gamma(s)\Gamma(1-s) = \frac{\pi}{\sin(\pi s)}$). Preserves any fractal comb. | `[proved]` / `[symbolic-verified]` on $e^{-x} \mapsto (1+x)^{-1}$ and $xe^{-x} \mapsto x/(1+x)^2$ |
| **Product** $(f \cdot g)(x) = f(x)g(x)$ | $\mathcal{M}[f\cdot g](s) = \frac{1}{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty} \mathcal{M}[f](z)\mathcal{M}[g](s-z)\,dz$ ($\sigma$ in strip overlap). | Mellin convolution in $s$: poles of $\mathcal{M}[f\cdot g]$ arise as **sums** $s_1 + s_2$ of poles of $\mathcal{M}[f]$ and $\mathcal{M}[g]$ (via residue pinching). | `[proved]` / `[symbolic-verified]` on $e^{-x}\cdot e^{-2x} = e^{-3x}$ at $s = \frac{3}{2}$ |
| **Möbius substitution** $K_{1,2/3}f(x) = \frac{3}{3+2x}f\!\left(\frac{x}{3+2x}\right)$ (sign-flipped Cantor OGF $x \mapsto \frac{x}{3-2x}$) | $\mathcal{M}[K_{1,2/3}f](s) = 3^s \int_0^{1/2} u^{s-1}(1 - 2u)^{-s} f(u)\,du$. | Not a finite multiplier on $(0,\infty)$; expanding $(1-2u)^{-s} = \sum_{m=0}^\infty \binom{s+m-1}{m} 2^m u^m$ gives an infinite binomial series of truncated Mellin shifts. **Exact Borel dual of $e^{-2t/3}S_{1/3}$**: on the Stieltjes kernel $(1+tx)^{-1}$, $K_{1,2/3}$ sends $(1+tx)^{-1} \mapsto (1 + \frac{t+2}{3}x)^{-1}$, producing the entire factor $3^s E_C(s)$! | `[proved]` / `[symbolic-verified]` on $(1+2x)^{-1}$ at $s = \frac{1}{2}$ and Stieltjes kernel |

---

## 3. Missing Seeds

### 3(a). Unequal-Weight Cantor Measure $\mu_p$ ($p = \frac{1}{3}, 1 - p = \frac{2}{3}$) `[proved]` `[symbolic-verified]`
Defined by $\mu_p = p(\varphi_0)_\#\mu_p + (1-p)(\varphi_1)_\#\mu_p$ with $\varphi_0(t) = \frac{t}{3}, \varphi_1(t) = \frac{t+2}{3}$.
- **Exact moment recurrence:** $(3^{n+1} - 3)\mu_n = 2\sum_{k=0}^{n-1}\binom{n}{k} 2^{n-k}\mu_k$ ($n \ge 1$), giving exact moments
  $$\mu_0 = 1,\quad \mu_1 = \frac{2}{3},\quad \mu_2 = \frac{5}{9},\quad \mu_3 = \frac{58}{117},\quad \mu_4 = \frac{799}{1755},\quad \mu_5 = \frac{54110}{127413}.$$
- **Exact Mellin spectrum of $g_p(x) = \int_0^1 e^{-xt}\,d\mu_p(t)$:**
  $$\mathcal{M}[g_p](s) = \Gamma(s)\,Z_p(s), \qquad Z_p(s) = \frac{(1 - p)\,3^s}{1 - p\cdot 3^s}\,E_p(s), \qquad E_p(s) = \int_0^1 (t+2)^{-s}\,d\mu_p(t)\text{ (entire)}.$$
- **Key finding (why multifractality does NOT smear the single-point comb):** Even though $\mu_p$ is genuinely multifractal (Hausdorff dimension $\frac{-p\ln p - (1-p)\ln(1-p)}{\ln 3}$; for $p = \frac{1}{3}$, $1 - \frac{2\ln 2}{3\ln 3}$), the single-point Mellin transform $Z_p(s)$ probes only the local scaling at $t = 0$, so its poles still form a **single vertical comb** at
  $$s_k = \frac{\ln(1/p)}{\ln 3} + \frac{2\pi i k}{\ln 3} \qquad (k \in \mathbb{Z}).$$
  For $p = \frac{1}{3}$, $\frac{\ln 3}{\ln 3} = 1$, so the comb sits at $s_k = 1 + \frac{2\pi i k}{\ln 3}$. Probing the opposite endpoint $t = 1$ gives a second vertical comb at $s_k = \frac{\ln(1/(1-p))}{\ln 3} + \frac{2\pi i k}{\ln 3} = 1 - \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$. The multifractal spread across $\left[1 - \frac{\ln 2}{\ln 3}, 1\right]$ appears across different base points or in the global $L^q$-partition zeta function $\zeta_q(s) = (1 - (p^q + (1-p)^q)3^{-s})^{-1}$. By the exact same Lemma 3.1 Fourier–Stieltjes proof as for $p = \frac{1}{2}$, $E_p(s_k) \ne 0$ for infinitely many $k \in \mathbb{Z}$ `[proved]`.

### 3(b). Two-Scale Incommensurate Self-Similar Seed ($a_1 = \frac{1}{2}, a_2 = \frac{1}{3}$) `[proved]` / `[numerical]`
Because $\frac{\ln 2}{\ln 3} \notin \mathbb{Q}$ (non-lattice case), a two-scale equation has a **quasi-periodic pole set** in a vertical strip, NOT a periodic vertical comb `[proved]` (by Kronecker's theorem / Lapidus–van Frankenhuijsen non-lattice theory).
- **Two-scale comb-maker** $g = e^{-x} + \frac{1}{3} S_{1/2} g + \frac{1}{3} S_{1/3} g$:
  $$\mathcal{M}[g](s) = \frac{\Gamma(s)}{1 - \frac{1}{3} 2^s - \frac{1}{3} 3^s} = \frac{3\,\Gamma(s)}{3 - 2^s - 3^s}.$$
  **Exact defining pole equation:** $2^s + 3^s = 3$ (unique real root $s_0 \in \left(\frac{\ln(3/2)}{\ln 3}, \frac{\ln(3/2)}{\ln 2}\right)$; all non-real roots satisfy $\operatorname{Re}(s) > s_0$ and approach $\operatorname{Re}(s) = s_0^+$ arbitrarily closely).  
  **First 5 poles ($\operatorname{Im}(s) \ge 0$)** `[numerical]` (exact rational convergents with error $< \frac{1}{1000}$):
  1. $s \approx \frac{56}{125}$ (real root $s_0$)
  2. $s \approx \frac{259}{183} + \frac{1187}{191} i$
  3. $s \approx \frac{215}{217} + \frac{3560}{329} i$
  4. $s \approx \frac{121}{225} + \frac{3881}{222} i$
  5. $s \approx \frac{393}{239} + \frac{7629}{332} i$
  (Plus complex conjugates. Both real parts and imaginary gaps vary irregularly — no vertical comb!)
- **Equal-weight two-scale equation** $\frac{1}{2} 2^{-s} + \frac{1}{2} 3^{-s} = 1$:
  Unique real root $s = 0$; all non-real roots have $\operatorname{Re}(s) < 0$. First 5 non-real poles ($\operatorname{Im}(s) > 0$) `[numerical]`:
  $-\frac{202}{181} + \frac{498}{79} i$, $-\frac{14}{23} + \frac{3301}{308} i$, $-\frac{43}{444} + \frac{8394}{479} i$, $-\frac{672}{485} + \frac{6508}{283} i$, $-\frac{91}{444} + \frac{8622}{307} i$.

### 3(c). Minkowski's Question-Mark Function $?(x)$ (Nonlinear Parabolic IFS) `[proved]`
Defined by the nonlinear Möbius IFS $?(t/(1+t)) = \frac{1}{2}?(t)$ and $?(1-t) = 1 - ?(t)$ on $[0, 1]$, with $?(1/n) = 2^{1-n}$ ($n \ge 1$).
- **Exact Mellin theorem** `[proved]`: For $Z_?(s) := \int_0^1 t^{-s}\,d?(t)$, splitting $(0, 1] = \bigsqcup_{n=1}^\infty \left(\frac{1}{n+1}, \frac{1}{n}\right]$ where $\int_{1/(n+1)}^{1/n} d?(t) = 2^{-n}$ gives
  $$|Z_?(s)| \le \sum_{n=1}^{\infty} (n+1)^{\max(0,\operatorname{Re}(s))}\,2^{-n} < \infty \qquad \forall s \in \mathbb{C}.$$
  Therefore **$Z_?(s)$ is ENTIRE**, and $\mathcal{M}[g_?](s) = \Gamma(s)\,Z_?(s)$ (where $g_?(x) = \int_0^1 e^{-xt}\,d?(t)$) has **only the $\Gamma(s)$ poles at $s = -n$ ($n \in \mathbb{Z}_{\ge 0}$) and NO fractal comb at all**!
- **Why (honest status):** The contractions $\psi_0(t) = \frac{t}{1+t}$ have parabolic derivative $\psi_0'(0) = 1$, forcing super-polynomial decay $?(t) \asymp 2^{-1/t}$ at $t = 0$. What *is* known: moments $m_n = \int_0^1 t^n\,d?(t)$ have stretched-exponential asymptotics $m_n \sim C n^{1/4} e^{-2\sqrt{n\ln 2}}$ (Alkauskas), and Salem's problem ($\widehat{d?}(\xi) \to 0$) was proved by Jordan–Sahlsten (2016). What *remains open*: closed-form exact values of $m_n$ for $n \ge 2$, algebraic/transcendence properties of $m_n$, and a simple finite-dimensional operator algebra capturing $?(x)$.

### 3(d). Weierstrass-Type Function $\widetilde{W}_{b,\alpha}(x) = \sum_{k=0}^\infty b^{-\alpha k}(1 - \cos(b^k x))$ `[proved]` `[symbolic-verified]`
With integer $b \ge 2$ and $0 < \alpha < 1$ (specifically $b = 2, \alpha = \frac{1}{2}$):
- **Comb-maker identity:** $\widetilde{W}_{b,\alpha} = (1 - \cos x) + b^{-\alpha} S_b \widetilde{W}_{b,\alpha}$ (comb-maker with $c = b^{-\alpha}$ and $a = b > 1$!).
- **Exact Mellin transform** (convergent on the strip $-\alpha < \operatorname{Re}(s) < 0$):
  $$\mathcal{M}[\widetilde{W}_{b,\alpha}](s) = \frac{-\Gamma(s)\cos\!\left(\frac{\pi s}{2}\right)}{1 - b^{-(s+\alpha)}}.$$
- **Exact pole comb:** $s_k = -\alpha + \frac{2\pi i k}{\ln b}$ ($k \in \mathbb{Z}$). For $b = 2, \alpha = \frac{1}{2}$, $s_k = -\frac{1}{2} + \frac{2\pi i k}{\ln 2}$. Because $\Gamma(s)$ has no zeros and $\cos(\pi s/2) = 0$ only at real odd integers $s = 2m+1$, **every single comb tooth $k \in \mathbb{Z}$ is provably non-canceling** `[proved]`.

---

## 4. Rigorous Fixed-Point Rules on Bounded Domains and Laplace Side

Replacing the divergent $(0, \infty)$ Mellin integral by the bounded-interval Mellin transform $\mathcal{M}_{(0,R)}[h](s) = \int_0^R x^{s-1} h(x)\,dx$ (or the Laplace transform $\mathcal{L}[h](u) = \int_0^\infty e^{-ux} h(x)\,dx$) makes all three previously formal resolvents **completely rigorous** `[proved]` `[symbolic-verified]`:

1. **$\mathrm{Fix}(\cdot; M_x)$** ($g = f + M_x g \iff g(x) = \frac{f(x)}{1-x}$):
   - **Domain:** $(0, R)$ with any $0 < R < 1$ (e.g. $R = \frac{1}{2}$), where $\frac{1}{1-x}$ is bounded and $\sum_{n=0}^\infty x^n f(x)$ converges uniformly.
   - **Exact rule** (for $\operatorname{Re}(s) > \alpha(f)$):
     $$\mathcal{M}_{(0,R)}[g](s) - \mathcal{M}_{(0,R)}[g](s + 1) = \mathcal{M}_{(0,R)}[f](s)$$
     (zero boundary terms!). Verified symbolically for $f(x) = 1$ on $(0, \frac{1}{2})$ at $s = \frac{1}{2}, 1, 2$.

2. **$\mathrm{Fix}(\cdot; J)$** ($g = f + Jg \iff g(x) = f(x) + \int_0^x e^{x-t} f(t)\,dt$):
   - **Domain A — Bounded Mellin on $(0, 1)$:** $e^{x-t} \le e$ is bounded on $[0, 1]$. Integrating by parts gives the exact rule with explicit boundary term (for $\operatorname{Re}(s) > \max(0, \alpha(f) - 1)$):
     $$\mathcal{M}_{(0,1)}[g](s) + \frac{1}{s}\,\mathcal{M}_{(0,1)}[g](s + 1) = \mathcal{M}_{(0,1)}[f](s) + \frac{(Jg)(1)}{s}, \qquad (Jg)(1) = \int_0^1 e^{1-t} f(t)\,dt.$$
     Verified symbolically for $f(x) = 1, g(x) = e^x$ at $s = 1, \frac{3}{2}, 2$.
   - **Domain B — Laplace side ($\operatorname{Re}(u) > 1$):** Pure algebraic multiplier, zero boundary terms:
     $$\mathcal{L}[g](u) = \frac{u}{u - 1}\,\mathcal{L}[f](u).$$

3. **$\mathrm{Fix}(\cdot; J_q)$** ($0 < q < 1$, $g = f + J_q g$):
   - **Domain — Bounded Mellin on $(0, 1)$:** Since $|(J_q^n f)(x)| \le \frac{\|f\|_\infty}{[n]_q!} x^n$ and the $q$-exponential $e_q(x) = \sum_{n=0}^\infty \frac{x^n}{[n]_q!}$ has radius of convergence $\frac{1}{1-q} > 1$, the Neumann series $g = \sum_{n=0}^\infty J_q^n f$ converges **uniformly and absolutely on $[0, 1]$** for every $f \in C([0,1])$.
   - **Exact $(0, 1)$ Mellin rule** (by dyadic/geometric Fubini on $\bigsqcup_{j=0}^\infty [q^{j+1}, q^j]$):
     $$\mathcal{M}_{(0,1)}[g](s) - \frac{1 - q}{1 - q^{-s}}\,\mathcal{M}_{(0,1)}[g](s + 1) = \mathcal{M}_{(0,1)}[f](s) - \frac{1 - q}{1 - q^{-s}}\,B_q[g](s),$$
     where the boundary term
     $$B_q[g](s) := \sum_{j=0}^{\infty} q^{-(j+1)s} \int_{q^{j+1}}^{q^j} u^s g(u)\,du = \sum_{j=0}^{\infty} q^j \int_1^{1/q} v^s g(q^{j+1} v)\,dv$$
     is **entire in $s$** (since $v \in [1, 1/q]$ is bounded away from $0$ and $\infty$). As $q \to 1^-$, $B_q[g](s) \to (Jg)(1)$ and $\frac{1-q}{1-q^{-s}} \to -\frac{1}{s}$, recovering the exact $\mathrm{Fix}(\cdot; J)$ rule term-for-term! Verified symbolically on $x^0, x^1, x^2, x^3$ at $q = \frac{1}{2}, s \in \{\frac{1}{2}, 2\}$, and Neumann convergence verified on $f = 1, g = e_{1/2}(x)$.

---

## 5. Proof of Takagi Comb Non-Cancellation for Infinitely Many $k$ `[proved]`

**Theorem (Takagi Comb Non-Cancellation).** *For $g_T(x) = \int_0^1 e^{-xt} T(t)\,dt$, the Mellin transform $\mathcal{M}[g_T](s) = \Gamma(s) Z_T(s)$ has a **nonzero simple pole** at $s_k = 2 + \frac{2\pi i k}{\ln 2}$ for **infinitely many** $k \in \mathbb{Z} \setminus \{0\}$.*

*Proof:* At $s_k = 2 + \frac{2\pi i k}{\ln 2}$ ($k \ne 0$), $2^{s_k - 2} = 1$, $\Gamma(s_k) \ne 0$, and the denominator $1 - 2^{s-2}$ has a simple zero with derivative $-\ln 2$. Thus $\mathcal{M}[g_T](s)$ has a nonzero simple pole at $s_k$ if and only if the numerator
$$N_T(k) := \frac{1}{2 - s_k} + E_T(s_k) = -\frac{\ln 2}{2\pi i k} + \int_{1/2}^1 t^{-2 - 2\pi i k / \ln 2} T(t)\,dt$$
is nonzero.

1. **Fourier representation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$:** Substitute $y = \frac{\ln(2t)}{\ln 2} : [\frac{1}{2}, 1] \to [0, 1]$ ($t = \frac{1}{2} 2^y$, $dt = \frac{\ln 2}{2} 2^y\,dy$). Then
   $$E_T(s_k) = \int_0^1 e^{-2\pi i k y}\,h(y)\,dy = \widehat{h}(k), \qquad h(y) := (2\ln 2)\,2^{-y}\,T\!\left(\frac{2^y}{2}\right).$$
   Meanwhile, for $\phi(y) := (\ln 2)\left(y - \frac{1}{2}\right)$ on $[0, 1)$, direct integration gives $\widehat{\phi}(k) = -\frac{\ln 2}{2\pi i k} = \frac{1}{2 - s_k}$ for every $k \in \mathbb{Z} \setminus \{0\}$ (verified symbolically). Hence for all $k \ne 0$:
   $$N_T(k) = \widehat{h + \phi}(k).$$

2. **Contradiction via non-differentiability of $T$ at $t = \frac{3}{4} \in (\frac{1}{2}, 1)$:** Suppose for contradiction that $N_T(k) = 0$ for all $|k| > K$. Since $h + \phi \in C([0, 1]) \subset L^2(\mathbb{T})$ (indeed $h(0^+) + \phi(0^+) = \frac{1}{2}\ln 2 = h(1^-) + \phi(1^-)$), uniqueness of $L^2(\mathbb{T})$ Fourier coefficients implies that $h + \phi$ agrees everywhere on $(0, 1)$ with the trigonometric polynomial $P(y) = \sum_{|k| \le K} \widehat{h + \phi}(k) e^{2\pi i k y} \in C^\infty(\mathbb{R})$. Therefore $h(y) = P(y) - (\ln 2)(y - \frac{1}{2})$ is differentiable on $(0, 1)$, and hence $T(t) = \frac{t}{\ln 2}\,h\!\left(\frac{\ln(2t)}{\ln 2}\right)$ is differentiable at $t = \frac{3}{4} \in (\frac{1}{2}, 1)$.

   However, directly from $T(t) = \sum_{m=0}^\infty 2^{-m}\operatorname{dist}(2^m t, \mathbb{Z})$, at $t = \frac{3}{4}$ with $\delta_N = 2^{-N}$ ($N \ge 3$): the $m = 0$ and $m = 1$ terms each decrease by $2^{-N}$, each term $2 \le m \le N - 1$ increases by $2^{-N}$, and all $m \ge N$ terms vanish. Thus
   $$\frac{T\!\left(\frac{3}{4} + 2^{-N}\right) - T\!\left(\frac{3}{4}\right)}{2^{-N}} = -1 - 1 + (N - 2) = N - 4 \longrightarrow +\infty \qquad (N \to \infty),$$
   so $T$ is **not** differentiable at $t = \frac{3}{4}$ — contradiction! Therefore $N_T(k) \ne 0$ for infinitely many $k \in \mathbb{Z}$. $\square$

*(What remains open: proving $N_T(k) \ne 0$ for **all** $k \in \mathbb{Z}$, just as $E_C(u_k) \ne 0$ for all $k$ remains open for Cantor; for $k = 1, 2, 3$ both are checked numerically.)*
