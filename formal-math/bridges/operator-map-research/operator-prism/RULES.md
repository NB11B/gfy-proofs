# The Operator Prism: Verified Mellin Spectrum Rules

**Convention:** For $f$ on $(0, \infty)$,
$$\mathcal{M}[f](s) = \int_0^\infty x^{s-1} f(x)\,dx.$$
For measure/function seeds supported on $[0, 1]$, we use the Laplace-transform form $g(x) = \int_0^1 e^{-xt}\,d\mu(t)$, which gives $\mathcal{M}[g](s) = \Gamma(s)\int_0^1 t^{-s}\,d\mu(t)$ (convergent for $\operatorname{Re}(s) > 0$ when $\mu$ has finite negative-$s$ moments, meromorphically continued to $\mathbb{C}$).

All rules below were derived and checked with SymPy in `prism_rules.py` (using `/workspace/research/operator-map-stage6/.venv6h/bin/python`).

---

## 1. Seeds and Exact Spectra

| Seed | $x$-space function | Mellin transform $\mathcal{M}[f](s)$ | Exact Pole Set | DD Class | Spectrum Type |
|---|---|---|---|---|---|
| $e^{-x}$ | $e^{-x}$ | $\Gamma(s)$ ($\operatorname{Re}(s) > 0$) | $s = -n$ ($n \in \mathbb{Z}_{\ge 0}$) | D-finite ($\mathrm{DD}$, $\rho = 0$) | Finite per strip |
| $\frac{1}{1+x}$ | $(1+x)^{-1}$ | $\frac{\pi}{\sin(\pi s)} = \Gamma(s)\Gamma(1-s)$ ($0 < \operatorname{Re}(s) < 1$) | $s = n$ ($n \in \mathbb{Z}$) | D-finite ($\mathrm{DD}$, $\rho = 0$) | Finite per strip |
| Cantor Laplace $g_C$ | $\int_0^1 e^{-xt}\,d\mu_C(t)$ | $\Gamma(s)\,\frac{3^s}{2 - 3^s}\,E_C(s)$ | $s = -n$ ($n \ge 0$) and comb $s = \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$ ($k \in \mathbb{Z}$) | $\mathrm{DD}\!\left(\frac{1}{3}, \mathbb{Q}[e^{2x/3}]\right)$ | Infinite comb |
| Takagi Laplace $g_T$ | $\int_0^1 e^{-xt}\,T(t)\,dt$ | $\Gamma(s)\,\frac{1}{1 - 2^{s-2}}\!\left(\frac{2^{s-2}}{2-s} + E_T(s)\right)$ | $s = -n$ ($n \ge 0$) and comb $s = 2 + \frac{2\pi i k}{\ln 2}$ ($k \in \mathbb{Z}$; double pole at $s = 2$) | $\mathrm{DD}\!\left(\frac{1}{2}, \mathbb{Q}[x, e^{x/2}]\right)$ | Infinite comb |

---

## 2. Operator Rules and Verification Status

| Operator | Mellin Rule | Effect on Spectrum | Facet Type | Status |
|---|---|---|---|---|
| $M_x$ | $\mathcal{M}[M_x f](s) = \mathcal{M}[f](s + 1)$ | Shifts every pole left by $1$: $s_0 \mapsto s_0 - 1$ | **Reflects** (closed in DD) | Symbolic-verified on $e^{-x}, x^a e^{-x}, (1+x)^{-1}$ |
| $D$ | $\mathcal{M}[D f](s) = -(s - 1)\,\mathcal{M}[f](s - 1)$ | Shifts every pole right by $1$: $s_0 \mapsto s_0 + 1$; simple pole at $s = 1$ cancels | **Reflects** (closed in DD) | Symbolic-verified on $e^{-x}, x^a e^{-x}, (1+x)^{-1}$ |
| $J$ | $\mathcal{M}[J f](s) = -\frac{1}{s}\,\mathcal{M}[f](s + 1)$ | Shifts poles left by $1$ and adds a pole at $s = 0$ (strip $-1 < \operatorname{Re}(s) < 0$) | **Reflects** (closed in DD) | Symbolic-verified (IBP + boundary limits + direct integral at $s = -\frac{1}{2}$) |
| $S_a$ ($a > 0$) | $\mathcal{M}[S_a f](s) = a^{-s}\,\mathcal{M}[f](s)$ | Poles stay fixed; phase and weight rotate by $a^{-s}$ | **Reflects** (closed in DD; $\rho \mapsto a\rho$) | Symbolic-verified on $e^{-x}, x^{1/2} e^{-x}, (1+x)^{-1}$ |
| $H$ | $\mathcal{M}[H f](s) = -\frac{1}{s}\,\mathcal{M}[f](s)$ | Poles stay fixed; adds (or deepens) a pole at $s = 0$ ($\operatorname{Re}(s) < 0$) | **Reflects** (closed in DD) | Symbolic-verified (IBP + direct integral on $xe^{-x}, x^2e^{-x}$) |
| $\mathrm{Fix}(\cdot; H)$ | $\mathcal{M}[(I - H)^{-1} f](s) = \frac{s}{s + 1}\,\mathcal{M}[f](s)$ | Adds a pole at $s = -1$; cancels a simple pole at $s = 0$ | **Reflects** (closed in DD) | Symbolic-verified on $x^2 e^{-x}$ at $s = -\frac{3}{2}$ |
| $J^\alpha$ ($\alpha \in \mathbb{Q}_{>0} \setminus \mathbb{Z}$) | $\mathcal{M}[J^\alpha f](s) = \frac{\Gamma(1 - s - \alpha)}{\Gamma(1 - s)}\,\mathcal{M}[f](s + \alpha)$ | Shifts poles left by $\alpha$ and adds fractional half-line $s = 1 - \alpha + k$ ($k \in \mathbb{Z}_{\ge 0}$) | **Refracts** ($\Gamma$-gauge class $\mathrm{DD}_\Gamma$) | Symbolic-verified (exact Beta–Gamma Fubini + direct $s=0, \alpha=\frac{1}{2}$ integral $= \pi$) |
| $J_q$ ($0 < q < 1$) | $\mathcal{M}[J_q f](s) = \frac{1 - q}{1 - q^{-s}}\,\mathcal{M}[f](s + 1)$ | Shifts poles left by $1$ and adds vertical comb $s = \frac{2\pi i k}{\ln(1/q)}$ ($k \in \mathbb{Z}$) | **Reflects** if $q$ commensurate with seed base; **Refracts** into two-base $\mathrm{DD}(\{q, p\}, K)$ if incommensurate (or adds comb to D-finite) | Symbolic-verified (geometric sum + $q \to 1$ limit $= -\frac{1}{s}$) |
| $\mathrm{Fix}(\cdot; M_x)$ | $\mathcal{M}[g](s) - \mathcal{M}[g](s + 1) = \mathcal{M}[f](s)$ | Difference equation in $s$ (pole at $x = 1$ on $(0, \infty)$) | **Reflects** (closed in DD) | **Formal** on $(0, \infty)$; convergent analogue $(I + M_x)^{-1}$ verified |
| $\mathrm{Fix}(\cdot; J)$ | $\mathcal{M}[g](s) + \frac{1}{s}\,\mathcal{M}[g](s + 1) = \mathcal{M}[f](s)$ | First-order difference equation in $s$ ($e^x$ growth at $\infty$) | **Reflects** (closed in DD) | **Formal** on $(0, \infty)$; convergent analogue $(I + J)^{-1}$ verified on $e^{-2x}$ |
| $\mathrm{Fix}(\cdot; J_q)$ | $\mathcal{M}[g](s) - \frac{1 - q}{1 - q^{-s}}\,\mathcal{M}[g](s + 1) = \mathcal{M}[f](s)$ | Iterated $q$-resolvent generates 2D left-half-plane lattice $s = -j + \frac{2\pi i k}{\ln(1/q)}$ ($j \ge 0, k \in \mathbb{Z}$) | **Refracts** (finer exponential $\mathrm{DD}(q, \mathbb{Q}[x, e^{q\rho x}])$) | **Formal** on $(0, \infty)$ (diverges at $\infty$; exact as formal $q$-difference equation / Neumann series) |


---

## 3. Extensions (Verified in `prism_extensions.py`, Full Proofs in `COMB.md`)

### 3.1 New Seeds

| Seed | $x$-space function | Mellin transform $\mathcal{M}[f](s)$ | Exact Pole Set | Status |
|---|---|---|---|---|
| Unequal-weight Cantor $g_{C,1/3}$ ($p = \frac{1}{3}$) | $\int_0^1 e^{-xt}\,d\mu_{1/3}(t)$ | $\Gamma(s)\,\frac{\frac{2}{3}\cdot 3^s}{1 - \frac{1}{3}\cdot 3^s}\,E_{1/3}(s)$ | $s = -n$ ($n \ge 0$) and single comb $s = 1 + \frac{2\pi i k}{\ln 3}$ ($k \in \mathbb{Z}$) | `[proved]` `[symbolic-verified]` |
| Two-scale $(1/2, 1/3)$ comb-maker | $g = e^{-x} + \frac{1}{3}S_{1/2}g + \frac{1}{3}S_{1/3}g$ | $\frac{3\,\Gamma(s)}{3 - 2^s - 3^s}$ | $s = -n$ ($n \ge 0$) and quasi-periodic roots of $2^s + 3^s = 3$ (non-lattice) | `[proved]` (quasi-periodic); first 5 roots `[numerical]` |
| Minkowski $g_?$ | $\int_0^1 e^{-xt}\,d?(t)$ | $\Gamma(s)\,Z_?(s)$ with $Z_?(s)$ **entire** | $s = -n$ ($n \ge 0$) only — **no fractal comb** (parabolic $?(1/n) = 2^{1-n}$) | `[proved]` |
| Weierstrass $\widetilde{W}_{2,1/2}$ | $\sum_{k=0}^\infty 2^{-k/2}(1 - \cos(2^k x))$ | $\frac{-\Gamma(s)\cos(\pi s/2)}{1 - 2^{-(s+1/2)}}$ ($-\frac{1}{2} < \operatorname{Re}(s) < 0$) | Comb $s = -\frac{1}{2} + \frac{2\pi i k}{\ln 2}$ ($k \in \mathbb{Z}$, every tooth nonzero) | `[proved]` `[symbolic-verified]` |

### 3.2 New Operators & Rigorous Fixed-Point Domains

| Operator | Exact Rule | Facet Type | Status |
|---|---|---|---|
| **Comb-maker** $\mathrm{Fix}(\cdot; c\,S_a)$ | $\mathcal{M}[g](s) = \frac{\mathcal{M}[f](s)}{1 - c\,a^{-s}}$ ($0 < a < 1$: $\alpha < \operatorname{Re}(s) < \min(\beta, \frac{\ln(1/c)}{\ln(1/a)})$) | **Refracts** (creates comb $s = \frac{\ln(1/c)}{\ln(1/a)} + \frac{2\pi i k}{\ln(1/a)}$) | `[proved]` `[symbolic-verified]` |
| **Exp weight** $E_\rho: f \mapsto e^{-\rho x}f$ | Mellin–Barnes convolution $\frac{1}{2\pi i}\int \rho^{-z}\Gamma(z)\mathcal{M}[f](s-z)\,dz$ (Laplace: $u \mapsto u+\rho$) | **True Refractor** (infinite-order shift in $s$ and $n$) | `[proved]` `[symbolic-verified]` |
| **Borel / Laplace** $\mathcal{B}^{-1}, \mathcal{L}$ | $\mathcal{M}[\mathcal{B}^{-1}\Phi](s) = \Gamma(1-s)\mathcal{M}[\Phi](s)$; $\mathcal{M}[\mathcal{L}\phi](s) = \Gamma(s)\mathcal{M}[\phi](1-s)$ | **Reflects** (adds right half-line $s = 1, 2, \dots$) | `[proved]` `[symbolic-verified]` |
| **Product** $f \cdot g$ | Mellin convolution $\frac{1}{2\pi i}\int \mathcal{M}[f](z)\mathcal{M}[g](s-z)\,dz$ | **Refracts** (pole sums $s_1 + s_2$) | `[proved]` `[symbolic-verified]` |
| **Möbius** $K_{1,2/3}f(x) = \frac{3}{3+2x}f(\frac{x}{3+2x})$ | $3^s \int_0^{1/2} u^{s-1}(1-2u)^{-s}f(u)\,du$ (Borel dual of $e^{-2t/3}S_{1/3}$) | **Refracts** (shapes residues via entire $3^s E_C(s)$) | `[proved]` `[symbolic-verified]` |
| **Rigorous** $\mathrm{Fix}(\cdot; M_x)$ on $(0, R)$ ($R < 1$) | $\mathcal{M}_{(0,R)}[g](s) - \mathcal{M}_{(0,R)}[g](s+1) = \mathcal{M}_{(0,R)}[f](s)$ | **Reflects** | `[proved]` `[symbolic-verified]` |
| **Rigorous** $\mathrm{Fix}(\cdot; J)$ on $(0, 1)$ / Laplace | $\mathcal{M}_{(0,1)}[g](s) + \frac{1}{s}\mathcal{M}_{(0,1)}[g](s+1) = \mathcal{M}_{(0,1)}[f](s) + \frac{(Jg)(1)}{s}$; $\mathcal{L}[g](u) = \frac{u}{u-1}\mathcal{L}[f](u)$ | **Reflects** | `[proved]` `[symbolic-verified]` |
| **Rigorous** $\mathrm{Fix}(\cdot; J_q)$ on $(0, 1)$ | $\mathcal{M}_{(0,1)}[g](s) - \frac{1-q}{1-q^{-s}}\mathcal{M}_{(0,1)}[g](s+1) = \mathcal{M}_{(0,1)}[f](s) - \frac{1-q}{1-q^{-s}}B_q[g](s)$ ($B_q$ entire) | **Refracts** | `[proved]` `[symbolic-verified]` |
