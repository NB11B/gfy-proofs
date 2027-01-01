# Preregistered Predictions: Hauptmodul Linearization for $\Gamma_0(N)$

**Workspace:** `/workspace/research/preregistered/`  
**Date:** 2027-01-01 EST  
**Status:** LOCKED BEFORE COMPUTATION (Phase 1 — zero verification code has been run).  
**Notation rule:** Exact fractions and symbolic forms only — zero decimals. Every claim is labeled `[prediction]`, `[theory]`, or `[literature]`.

---

## 1. Theoretical Framework & Reasoning

For a genus-$0$ congruence subgroup $\Gamma_0(N) \subset SL_2(\mathbb{Z})$ with Hauptmodul $t_N(\tau)$ generating $\mathbb{C}(X_0(N)) = \mathbb{C}(t_N)$ and having a rational $q$-expansion ($q = e^{2\pi i \tau}$):

1. **Minimal ODE Order for Modular Forms `[theory / literature: Stiller 1984, Zagier 2008]`:**  
   Let $u_N(t_N)$ be a weight-$1$ Picard–Fuchs solution on $X_0(N)$ satisfying a $2$nd-order Fuchsian ODE $L_2(u_N) = 0$ over $\mathbb{Q}(t_N)$. Because the projective monodromy group $\overline{\Gamma}_0(N)$ is Zariski-dense in $PSL_2(\mathbb{C})$, the $k$-th symmetric power $\operatorname{Sym}^k(L_2)$ is irreducible of order $k + 1$ for every $k \in \mathbb{Z}_{\ge 0}$. Any nonzero modular form $f(\tau)$ of integer weight $k$ for $\Gamma_0(N)$ (with trivial or quadratic character) takes the form $f(t_N) = R(t_N)\, u_N(t_N)^k$ where $R'(t_N)/R(t_N) \in \mathbb{Q}(t_N)$ (a rational function or radical of a rational function whose factors come from cusps and elliptic points). Gauge-transforming $\operatorname{Sym}^k(L_2)$ by $R(t_N)$ preserves irreducibility and order over $\mathbb{Q}(t_N)$.  
   **Prediction:** Every weight-$k$ modular form on $X_0(N)$ has minimal linear ODE order **exactly $k + 1$** in $\mathbb{Q}(t_N)\langle D_{t_N} \rangle$.

2. **Minimal ODE Order for Quasimodular $E_2(\tau)$ `[theory]`:**  
   For any $\Gamma_0(N)$ with Hauptmodul $t_N$, both $\theta_q t_N$ (where $\theta_q = q\frac{d}{dq}$) and any weight-$2$ modular form $F_N(\tau)$ have weight $2$ with trivial character, so $\theta_q t_N / F_N \in \mathbb{Q}(t_N)$. Because $\Delta(\tau) = \eta(\tau)^{24}$ has $\theta_q \log \Delta = E_2(\tau)$ and $\Delta(t_N) = t_N\, u_N(t_N)^{12}$ (verified symbolically from the $j$-invariants below), we have
   $$E_2(t_N) = (\theta_q t_N)\left(\frac{1}{t_N} + 12\frac{u_N'}{u_N}\right) = S_N(t_N)\bigl(u_N^2 + 6 t_N (u_N^2)'\bigr)$$
   with $S_N'/S_N \in \mathbb{Q}(t_N)$. Since $u_N^2$ and $(u_N^2)'$ both lie in the $3$-dimensional irreducible module $\operatorname{Sym}^2(L_2)$, $E_2(t_N)$ lies in its gauge transform.  
   **Prediction:** $E_2(\tau)$ expressed in $t_N$ has minimal linear ODE order **exactly $3$** in $\mathbb{Q}(t_N)\langle D_{t_N} \rangle$ for every genus-$0$ level $N$.

3. **Singular Points & Local Exponents `[theory]`:**  
   The genuine regular singular points of the Picard–Fuchs ODE on $X_0(N)$ are precisely the **cusps** and **elliptic points** of $X_0(N)$:
   - At every cusp, the local monodromy is parabolic (unipotent up to sign), giving repeated local exponents $\{\alpha, \alpha\}$ for $u_N$ (and $k+1$ equal exponents for $\operatorname{Sym}^k(u_N)$).
   - At an elliptic point of order $e \in \{2, 3\}$, the Hauptmodul uniformizer scales as $(\tau - \tau_0)^e$, giving exponents $\{0, \tfrac{1}{e}\}$ for $u_N$ (shifted by the vanishing order of the gauge factor $R(t_N)$).
   - A rational gauge factor $(1 + c t_N)$ that vanishes at an ordinary point (such as $E_4$ at $t_2 = -\tfrac{1}{256}$) introduces an **apparent** regular singularity with integer exponents $\{1, 2, \dots, k+1\}$.
   - For $E_2(t_N)$, the differential operator $1 + 6 t_N D_{t_N}$ on $\operatorname{Sym}^2(u_N)$ may introduce apparent singularities at roots of its Wronskian determinant, while preserving the genuine singular points.

4. **Pushforward Closure `[theory]`:**  
   Once a function satisfies a linear ODE in the Weyl algebra $\mathbb{Q}(t_N)\langle D_{t_N} \rangle$ (Family D, $k = 0$ `MultiDDFieldCtx`), the Ore pushforward theorem applies identically to level $1$: every operator word pushes the minimal ODE forward to an exact linear ODE.  
   **Prediction:** All **15/15** standard pushforward operator words pass exact rational coefficient verification on every target.

---

## 2. Geometry & Coordinate Derivations (Symbolic Only)

### 2.1 Level 2: $\Gamma_0(2)$
- **Curve $X_0(2)$:** index $\mu = 3$, genus $g = 0$, $2$ cusps ($\infty$ width $1$, $0$ width $2$), $\nu_2 = 1$ elliptic point of order $2$ at $\tau_2 = \tfrac{1+i}{2}$, $\nu_3 = 0$. Total singular points: **$3$** (hypergeometric $ {}_2F_1 $).
- **Hauptmodul:** $t_2(\tau) = \left(\frac{\eta(2\tau)}{\eta(\tau)}\right)^{24} = q + 24q^2 + \cdots$.
- **Fricke involution $W_2: \tau \mapsto -\tfrac{1}{2\tau}$:** $t_2(W_2\tau) = \frac{1}{4096\, t_2(\tau)}$.
- **Relation to $j(\tau)$:** $j(\tau) = \frac{(1 + 256 t_2)^3}{t_2}$ and $j(\tau) - 1728 = \frac{(1 + 64 t_2)(1 - 512 t_2)^2}{t_2}$.
- **Singular points in $t_2$:** $t_2 = 0$ (cusp $\infty$), $t_2 = -\tfrac{1}{64}$ (order-$2$ elliptic point), $t_2 = \infty$ (cusp $0$).
- **Picard–Fuchs seed:** $u_2(t_2) = {}_2F_1\!\left(\tfrac{1}{4}, \tfrac{1}{4}; 1; -64 t_2\right)$, with exponents $\{0, 0\}$ at $0$, $\{0, \tfrac{1}{2}\}$ at $-\tfrac{1}{64}$, and $\{\tfrac{1}{4}, \tfrac{1}{4}\}$ at $\infty$.
- **Algebraic decompositions:**
  - $F_2(\tau) := 2E_2(2\tau) - E_2(\tau) = (1 + 64 t_2)^{1/2}\, u_2(t_2)^2$ (so $E_2(\tau) - 2E_2(2\tau) = -F_2(\tau)$ satisfies the same ODE).
  - $F_2(\tau)^2 = (1 + 64 t_2)\, u_2(t_2)^4$.
  - $E_4(\tau) = (1 + 256 t_2)\, u_2(t_2)^4$.
  - $\Delta_2(\tau) := \eta(\tau)^8 \eta(2\tau)^8 = t_2\, u_2(t_2)^8$.
  - $\theta_q t_2 = t_2 F_2(\tau)$ and $\Delta(\tau) = t_2\, u_2(t_2)^{12}$, hence $E_2(t_2) = (1 + 64 t_2)^{1/2}\bigl(u_2^2 + 12 t_2 u_2 u_2'\bigr)$.

### 2.2 Level 4: $\Gamma_0(4)$
- **Curve $X_0(4)$:** index $\mu = 6$, genus $g = 0$, $3$ cusps ($\infty$ width $1$, $0$ width $4$, $\tfrac{1}{2}$ width $1$), $\nu_2 = \nu_3 = 0$. Total singular points: **$3$** (hypergeometric $ {}_2F_1 $).
- **Hauptmodul:** $t_4(\tau) = \left(\frac{\eta(4\tau)}{\eta(\tau)}\right)^8 = q + 8q^2 + \cdots$, related to $\lambda(2\tau) = \frac{\theta_2(2\tau)^4}{\theta_3(2\tau)^4}$ by $\lambda(2\tau) = \frac{16 t_4}{1 + 16 t_4}$.
- **Fricke involution $W_4: \tau \mapsto -\tfrac{1}{4\tau}$:** $t_4(W_4\tau) = \frac{1}{256\, t_4(\tau)}$.
- **Singular points in $t_4$:** $t_4 = 0$ (cusp $\infty$), $t_4 = -\tfrac{1}{16}$ (cusp $\tfrac{1}{2}$), $t_4 = \infty$ (cusp $0$).
- **Picard–Fuchs seed:** $u_4(t_4) = {}_2F_1\!\left(\tfrac{1}{2}, \tfrac{1}{2}; 1; -16 t_4\right)$, with exponents $\{0, 0\}$ at $0$, $\{0, 0\}$ at $-\tfrac{1}{16}$, and $\{\tfrac{1}{2}, \tfrac{1}{2}\}$ at $\infty$.
- **Target convention:** With $q = e^{2\pi i\tau}$, the $\Gamma_0(4)$ weight-$2$ theta fourth power is $\theta_3(2\tau)^4 = \bigl(\sum_{n\in\mathbb{Z}} q^{n^2}\bigr)^4 = 1 + 8q + 24q^2 + \cdots$ (which equals $\theta_3(\tau)^4$ in the $q = e^{i\pi\tau}$ nome convention). By Pfaff's transformation, $\theta_3(2\tau)^4 = (1 + 16 t_4)\, u_4(t_4)^2$.

### 2.3 Level 3: $\Gamma_0(3)$
- **Curve $X_0(3)$:** index $\mu = 4$, genus $g = 0$, $2$ cusps ($\infty$ width $1$, $0$ width $3$), $\nu_2 = 0$, $\nu_3 = 1$ elliptic point of order $3$ at $\tau_3 = \tfrac{1}{2} + \tfrac{i}{2\sqrt{3}}$. Total singular points: **$3$** (hypergeometric $ {}_2F_1 $).
- **Hauptmodul:** $t_3(\tau) = \left(\frac{\eta(3\tau)}{\eta(\tau)}\right)^{12} = q + 12q^2 + \cdots$.
- **Fricke involution $W_3: \tau \mapsto -\tfrac{1}{3\tau}$:** $t_3(W_3\tau) = \frac{1}{729\, t_3(\tau)}$.
- **Relation to $j(\tau)$:** $j(\tau) = \frac{(1 + 27 t_3)(1 + 243 t_3)^3}{t_3}$.
- **Singular points in $t_3$:** $t_3 = 0$ (cusp $\infty$), $t_3 = -\tfrac{1}{27}$ (order-$3$ elliptic point), $t_3 = \infty$ (cusp $0$).
- **Picard–Fuchs seed:** $u_3(t_3) = {}_2F_1\!\left(\tfrac{1}{3}, \tfrac{1}{3}; 1; -27 t_3\right)$, with exponents $\{0, 0\}$ at $0$, $\{0, \tfrac{1}{3}\}$ at $-\tfrac{1}{27}$, and $\{\tfrac{1}{3}, \tfrac{1}{3}\}$ at $\infty$.
- **Algebraic decompositions:**
  - Borwein cubic theta $a(q) = \sum_{m,n\in\mathbb{Z}} q^{m^2+mn+n^2} = (1 + 27 t_3)^{1/3}\, u_3(t_3)$ (weight $1$, character $\chi_{-3}$).
  - $a(q)^2 = \frac{3E_2(3\tau) - E_2(\tau)}{2} = (1 + 27 t_3)^{2/3}\, u_3(t_3)^2$ (weight $2$).
  - Weight-$3$ $\eta$-quotients with integer $q$-powers: $b(q)^3 = \frac{\eta(\tau)^9}{\eta(3\tau)^3} = u_3(t_3)^3$ and $\tilde{c}_3(q) = \frac{\eta(3\tau)^9}{\eta(\tau)^3} = \frac{1}{27} c(q)^3 = t_3\, u_3(t_3)^3$.
  - $\theta_q t_3 = t_3 a(t_3)^2$ and $\Delta(\tau) = t_3\, u_3(t_3)^{12}$, hence $E_2(t_3) = (1 + 27 t_3)^{2/3}\bigl(u_3^2 + 12 t_3 u_3 u_3'\bigr)$.

### 2.4 Level 5: $\Gamma_0(5)$ — Genuinely Risky Prediction (Heun / 4 Singular Points)
- **Why this is genuinely risky:** Every previous bridge (levels $1, 2, 3, 4$) had **3** singular points on $\mathbb{P}^1$, making the Picard–Fuchs equation a classical $ {}_2F_1 $ hypergeometric ODE with no accessory parameter. On $X_0(5)$:
  - Index $\mu = 6$, genus $g = 0$, $2$ cusps ($\infty$ width $1$, $0$ width $5$), **$\nu_2 = 2$** elliptic points of order $2$ ($\tau_\pm = \tfrac{\pm 2 + i}{5}$), $\nu_3 = 0$.
  - Total singular points: **$4$**! Therefore the Picard–Fuchs ODE is a **Heun equation** with a nontrivial **accessory parameter** — NOT $ {}_2F_1 $.
- **Hauptmodul:** $t_5(\tau) = \left(\frac{\eta(5\tau)}{\eta(\tau)}\right)^6 = q + 6q^2 + \cdots$.
- **Fricke involution $W_5: \tau \mapsto -\tfrac{1}{5\tau}$:** $t_5(W_5\tau) = \frac{1}{125\, t_5(\tau)}$, which swaps $\tau_+$ and $\tau_-$.
- **Relation to $j(\tau)$:** $j(\tau) = \frac{(1 + 250 t_5 + 3125 t_5^2)^3}{t_5}$ and
  $$j(\tau) - 1728 = \frac{(1 + 22 t_5 + 125 t_5^2)(1 - 500 t_5 - 15625 t_5^2)^2}{t_5}.$$
- **Singular points in $t_5$:** $t_5 = 0$ (cusp $\infty$), $t_5 = \frac{-11 + 2i}{125}$ and $t_5 = \frac{-11 - 2i}{125}$ (the two order-$2$ elliptic points, roots of $1 + 22 t_5 + 125 t_5^2 = 0$), and $t_5 = \infty$ (cusp $0$).
- **Picard–Fuchs Heun seed:** $u_5(t_5) = (1 + 22 t_5 + 125 t_5^2)^{-1/4} F_5(t_5)^{1/2}$, with Riemann-sum-determined exponents $\{0, 0\}$ at $0$, $\{0, \tfrac{1}{2}\}$ at each of $\frac{-11 \pm 2i}{125}$, and $\{\tfrac{1}{2}, \tfrac{1}{2}\}$ at $\infty$ (total sum $= 0 + \tfrac{1}{2} + \tfrac{1}{2} + 1 = 2 = 4 - 2$).
- **Algebraic decompositions:**
  - $F_5(\tau) := \frac{5E_2(5\tau) - E_2(\tau)}{4} = (1 + 22 t_5 + 125 t_5^2)^{1/2}\, u_5(t_5)^2$ (weight $2$).
  - $\Delta_5(\tau) := \eta(\tau)^4 \eta(5\tau)^4 = t_5\, u_5(t_5)^4$ (weight $4$ cusp form).
  - $\theta_q t_5 = t_5 F_5(\tau)$ and $\Delta(\tau) = t_5\, u_5(t_5)^{12}$, hence $E_2(t_5) = (1 + 22 t_5 + 125 t_5^2)^{1/2}\bigl(u_5^2 + 12 t_5 u_5 u_5'\bigr)$.

---

## 3. Locked Prediction Table (14 Targets)

All predictions below are `[prediction]`. For every target, the predicted pushforward outcome is **15/15 exact words** in $\mathbb{Q}(t_N)\langle D_{t_N} \rangle$.

| ID | Level | Coordinate | Target Object | Weight / Type | Pred. Minimal Order | Pred. Singular Points (Genuine) | Pred. Local Exponents |
|---|---|---|---|---|---|---|---|
| **T1** | $\Gamma_0(2)$ | $t_2 = (\eta(2\tau)/\eta(\tau))^{24}$ | $F_2 = 2E_2(2\tau) - E_2(\tau)$ (or $E_2(\tau) - 2E_2(2\tau)$) | $k = 2$ modular | **$3$** | $\{0, -\tfrac{1}{64}, \infty\}$ | $0:\{0,0,0\}$; $-\tfrac{1}{64}:\{\tfrac{1}{2},1,\tfrac{3}{2}\}$; $\infty:\{0,0,0\}$ |
| **T2** | $\Gamma_0(2)$ | $t_2$ | $F_2(\tau)^2$ | $k = 4$ modular | **$5$** | $\{0, -\tfrac{1}{64}, \infty\}$ | $0:\{0^5\}$; $-\tfrac{1}{64}:\{1,\tfrac{3}{2},2,\tfrac{5}{2},3\}$; $\infty:\{0^5\}$ |
| **T3** | $\Gamma_0(2)$ | $t_2$ | $E_4(\tau)$ | $k = 4$ modular | **$5$** | $\{0, -\tfrac{1}{64}, \infty\}$ (+ apparent $-\tfrac{1}{256}$) | $0:\{0^5\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},1,\tfrac{3}{2},2\}$; $\infty:\{0^5\}$; $-\tfrac{1}{256}:\{1,2,3,4,5\}$ |
| **T4** | $\Gamma_0(2)$ | $t_2$ | $\Delta_2 = \eta(\tau)^8 \eta(2\tau)^8$ | $k = 8$ cusp form | **$9$** | $\{0, -\tfrac{1}{64}, \infty\}$ | $0:\{1^9\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},1,\tfrac{3}{2},2,\tfrac{5}{2},3,\tfrac{7}{2},4\}$; $\infty:\{1^9\}$ |
| **T5** | $\Gamma_0(2)$ | $t_2$ | $E_2(\tau)$ | $k = 2$ quasimodular | **$3$** | $\{0, -\tfrac{1}{64}, \infty\}$ (+ possible apparent) | $0:\{0,0,0\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},\tfrac{3}{2}\}$; $\infty:\{0,0,0\}$ |
| **T6** | $\Gamma_0(4)$ | $t_4 = (\eta(4\tau)/\eta(\tau))^8$ | $\theta_3(2\tau)^4 = (\sum q^{n^2})^4$ | $k = 2$ modular | **$3$** | $\{0, -\tfrac{1}{16}, \infty\}$ | $0:\{0,0,0\}$; $-\tfrac{1}{16}:\{1,1,1\}$; $\infty:\{0,0,0\}$ |
| **T7** | $\Gamma_0(3)$ | $t_3 = (\eta(3\tau)/\eta(\tau))^{12}$ | $a(q) = \sum q^{m^2+mn+n^2}$ | $k = 1$ modular ($\chi_{-3}$) | **$2$** | $\{0, -\tfrac{1}{27}, \infty\}$ | $0:\{0,0\}$; $-\tfrac{1}{27}:\{\tfrac{1}{3},\tfrac{2}{3}\}$; $\infty:\{0,0\}$ |
| **T8** | $\Gamma_0(3)$ | $t_3$ | $a(q)^2 = \tfrac{3E_2(3\tau)-E_2(\tau)}{2}$ | $k = 2$ modular | **$3$** | $\{0, -\tfrac{1}{27}, \infty\}$ | $0:\{0,0,0\}$; $-\tfrac{1}{27}:\{\tfrac{2}{3},1,\tfrac{4}{3}\}$; $\infty:\{0,0,0\}$ |
| **T9** | $\Gamma_0(3)$ | $t_3$ | $b(q)^3 = \eta(\tau)^9/\eta(3\tau)^3$ | $k = 3$ $\eta$-quotient ($\chi_{-3}$) | **$4$** | $\{0, -\tfrac{1}{27}, \infty\}$ | $0:\{0^4\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{1^4\}$ |
| **T10** | $\Gamma_0(3)$ | $t_3$ | $\tilde{c}_3(q) = \eta(3\tau)^9/\eta(\tau)^3$ | $k = 3$ $\eta$-quotient ($\chi_{-3}$) | **$4$** | $\{0, -\tfrac{1}{27}, \infty\}$ | $0:\{1^4\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{0^4\}$ |
| **T11** | $\Gamma_0(3)$ | $t_3$ | $E_2(\tau)$ | $k = 2$ quasimodular | **$3$** | $\{0, -\tfrac{1}{27}, \infty\}$ (+ possible apparent) | $0:\{0,0,0\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3}\}$; $\infty:\{0,0,0\}$ |
| **T12** | $\Gamma_0(5)$ | $t_5 = (\eta(5\tau)/\eta(\tau))^6$ | $F_5 = \tfrac{5E_2(5\tau)-E_2(\tau)}{4}$ | $k = 2$ modular (**Heun**) | **$3$** | $\{0, \tfrac{-11\pm 2i}{125}, \infty\}$ | $0:\{0,0,0\}$; $\tfrac{-11\pm 2i}{125}:\{\tfrac{1}{2},1,\tfrac{3}{2}\}$; $\infty:\{0,0,0\}$ |
| **T13** | $\Gamma_0(5)$ | $t_5$ | $\Delta_5 = \eta(\tau)^4\eta(5\tau)^4$ | $k = 4$ cusp form (**Heun**) | **$5$** | $\{0, \tfrac{-11\pm 2i}{125}, \infty\}$ | $0:\{1^5\}$; $\tfrac{-11\pm 2i}{125}:\{0,\tfrac{1}{2},1,\tfrac{3}{2},2\}$; $\infty:\{1^5\}$ |
| **T14** | $\Gamma_0(5)$ | $t_5$ | $E_2(\tau)$ | $k = 2$ quasimodular (**Heun**) | **$3$** | $\{0, \tfrac{-11\pm 2i}{125}, \infty\}$ (+ possible apparent) | $0:\{0,0,0\}$; $\tfrac{-11\pm 2i}{125}:\{0,\tfrac{1}{2},\tfrac{3}{2}\}$; $\infty:\{0,0,0\}$ |

---

## 4. Falsification Criteria

The modular-bridge structure (and/or its preregistered predictions) is **FALSIFIED** on a target if any of the following occurs:

1. **Order mismatch:** A weight-$k$ modular form (T1–T4, T6–T10, T12–T13) has minimal linear ODE order $\neq k + 1$ over $\mathbb{Q}(t_N)$, or quasimodular $E_2(\tau)$ (T5, T11, T14) has minimal linear ODE order $\neq 3$ over $\mathbb{Q}(t_N)$.
2. **Singularity or exponent mismatch:** The minimal ODE has a genuine (non-apparent) singular point outside the predicted cusp/elliptic set, or its indicial equation at any predicted singular point yields local exponents differing from the predicted multiset.
3. **Heun / accessory-parameter breakdown (T12–T14):** On $\Gamma_0(5)$, if the $4$-singular-point Heun accessory parameter fails to lie in $\mathbb{Q}$, or causes the minimal ODE over $\mathbb{Q}(t_5)$ to have order $> k + 1$ or non-Fuchsian behaviour.
4. **Pushforward failure:** Any of the $15$ operator words in $\mathbb{Q}(t_N)\langle D_{t_N} \rangle$ fails exact rational coefficient verification on any target (fewer than $15/15$ exact passes).
