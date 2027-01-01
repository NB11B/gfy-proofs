# Stage 11: General Higher-Order DD Closure (Lean 4) & Extended Impossibility Proofs

**Workspace:** `/workspace/research/stage11-closure-impossibility/`  
**Toolchain:** Lean 4.34.1 + Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612` via `/workspace/gln-verify/repo`)  
**Git status:** Local only (no commits, no pushes).  
**Notation rule:** Exact fractions and exact symbols only — zero mathematical decimals.  
**Claim labels:** Every claim is labeled `[proved in Lean]`, `[paper proof]`, `[cited theorem with hypotheses checked]`, or `[informal]`.

---

## Verification & Audit Summary

All 3 Lean files compile cleanly via `./compile.sh` with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, and **0 custom axioms**:
- `DDClosureGeneral.lean` — 16 main theorems on the skew Ore algebra $K\langle D, S_q \rangle$ and abstract higher-order $\mathrm{DD}_q(K)$ closure.
- `DDClosurePowerSeries.lean` — 27 main theorems instantiating higher-order closure on `PowerSeries ℚ` for both $\mathbb{Q}[x]$ and $\mathbb{Q}[x, \{e^{\rho x} : \rho \in \mathbb{Q}\}]$.
- `CantorImpossibilityExt.lean` — 5 main theorems formalizing the complex extreme-point margin, root-of-unity character orthogonality, $\Gamma$-gauge impossibility, and the coset-divisor obstruction for $\gamma_\alpha(n)$.
- `AuditStage11.lean` / `audit11.out` — `#print axioms` on all **48** main theorems; every single one depends only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (or a subset thereof).

---

# Part 1: General Higher-Order DD Closure in Lean 4

## 1.1 Architectural Note: Why Left Ore Rather Than Finite-Dimensional Span

A natural first candidate for characterizing $f \in \mathrm{DD}_q(K)$ is requiring $\dim_K \operatorname{span}_K \{D^i S_q^j f : i, j \in \mathbb{N}\} < \infty$ ("$D$-$S_q$-finite"). However, that condition is **strictly stronger** than satisfying a nontrivial $\mathrm{DD}_q$ equation: it forces $f$ to satisfy both a pure $D$-equation ($D$-finite) and a pure $S_q$-equation ($S_q$-finite). In particular, the Cantor EGF $\Phi(x) = \frac{1 + e^{2x/3}}{2}\Phi(x/3)$ satisfies a first-order $\mathrm{DD}_{1/3}$ equation, yet $\{D^i \Phi : i \ge 0\}$ is infinite-dimensional over $\mathbb{Q}(x)$ (and over $\mathbb{Q}(x, \{e^{\rho x}\})$), so $\Phi$ is **not** $D$-$S_q$-finite.

The exact algebraic condition for higher-order $\mathrm{DD}_q(K)$ is that $f$ is **torsion** over the noncommutative skew operator algebra $\mathcal{A} = K\langle D, S_q \rangle$ with relations
$$D \cdot c = c \cdot D + \delta(c), \qquad S_q \cdot c = \sigma(c) \cdot S_q, \qquad D \cdot S_q = q \cdot S_q \cdot D.$$
We represent $\mathcal{A}$ directly in normal form as `OreOp K := (ℕ × ℕ) →₀ K` ($\sum_{i,j} c_{i,j} D^i S_q^j$) with explicit skew product:
$$(u D^a S_q^b) \cdot (v D^i S_q^j) = \sum_{k=0}^{a} \binom{a}{k} q^{-bi}\, u\, \delta^k(\sigma^b(v))\, D^{a-k+i} S_q^{b+j}.$$

Three key structural results make all higher-order closure theorems elementary:
1. **Domain property (`oreMul_ne_zero`)** `[proved in Lean]`: Ordering monomials by $(i + j, i)$ lexicographically, the top-degree term of $P \cdot Q$ is $q^{-b_0 i_0} u_0 \sigma^{b_0}(v_0) D^{a_0+i_0} S_q^{b_0+j_0} \neq 0$, so $\mathcal{A}$ has no zero divisors.
2. **Left Ore property (`left_ore`)** `[proved in Lean]`: On the total-degree filtration $\mathcal{A}_{\le N}$ ($\dim_K \mathcal{A}_{\le N} = \frac{(N+1)(N+2)}{2}$), for any $P, Q \in \mathcal{A}_{\le d} \setminus \{0\}$ and $N = 3d + 2$, the $K$-linear map $(U, V) \mapsto U P - V Q$ from $\mathcal{A}_{\le N} \times \mathcal{A}_{\le N}$ to $\mathcal{A}_{\le N+d}$ has domain dimension $(N+1)(N+2) > \frac{(N+d+1)(N+d+2)}{2}$ (codomain dimension), hence a nonzero kernel $(U, V)$. By the domain property, both $U \neq 0$ and $V \neq 0$ with $U P = V Q$.
3. **Inhomogeneous $\iff$ Homogeneous (`isDD_iff_isDDHom`)** `[proved in Lean]`: If $P(f) = B \in K \setminus \{0\}$, then $Q := B \cdot D - \delta(B) \cdot 1 \neq 0$ annihilates $B$, so $(Q \cdot P)(f) = 0$ with $Q \cdot P \neq 0$.

From Left Ore alone:
- **Addition:** $U P = V Q \implies (U P)(f + g) = U(P(f)) + V(Q(g)) = 0$.
- **Derivative $D$:** Apply Left Ore to $P$ and $D$: $U P = V D \implies V(D f) = U(P(f)) = 0$.
- **Shift $S_q$:** Apply Left Ore to $P$ and $S_q$: $U P = V S_q \implies V(S_q f) = U(P(f)) = 0$.

## 1.2 Concrete Instantiation on `PowerSeries ℚ`

We lift $D = \mathrm{PowerSeries.derivative}$ (via the quotient rule on `Localization.liftOn`) and $S_a = \mathrm{PowerSeries.rescale}\, a$ ($a \neq 0$, via `IsLocalization.map`) to $L := \mathrm{FractionRing}(\mathrm{PowerSeries}\,\mathbb{Q})$. For **any** $(D, S_q)$-stable subring $R \subseteq \mathbb{Q}[[x]]$ containing $\mathbb{Q}$, its fraction subfield $\mathrm{fracSubfield}\, R \subseteq L$ is closed under $D$ and $S_q$, and clearing the common denominator $\Delta = \mathrm{den}_B \prod_{p} \mathrm{den}_p \in R \setminus \{0\}$ proves the exact equivalence (`isDD_R_iff_isDD_fracSubfield` `[proved in Lean]`):
$$f \in \mathrm{DD}_q(R) \iff \iota(f) \in \mathrm{DD}_q(\mathrm{Frac}(R)).$$
We instantiate $R$ for **both**:
1. `polySubring` $= \mathbb{Q}[x] \subseteq \mathbb{Q}[[x]]$, and
2. `expPolySubring` $= \mathbb{Q}[x, \{e^{\rho x} : \rho \in \mathbb{Q}\}] \subseteq \mathbb{Q}[[x]]$, which is closed under $D$ (since $D(e^{\rho x}) = \rho e^{\rho x}$) and under $S_c$ for **every** $c \in \mathbb{Q}$ (since $S_c(e^{\rho x}) = e^{c\rho x}$).

## 1.3 Part 1 Lean Theorem Index (43 Theorems, All `[proved in Lean]`)

### `DDClosureGeneral.lean` (16 theorems)

| Theorem | Plain-Math Statement | Status |
|---|---|---|
| `oreMul_ne_zero` | $P \neq 0 \land Q \neq 0 \implies P \cdot Q \neq 0$ in $K\langle D, S_q \rangle$ | `[proved in Lean]` |
| `left_ore` | $\forall P, Q \neq 0,\; \exists U, V \neq 0,\; U P = V Q$ | `[proved in Lean]` |
| `eval_oreMul` | $(P \cdot Q)(f) = P(Q(f))$ on any $(D, S_q)$-module $M$ | `[proved in Lean]` |
| `isDD_iff_isDDHom` | Inhomogeneous $P(f) = B \in K$ $\iff$ homogeneous $P'(f) = 0$ | `[proved in Lean]` |
| `isDD_zero` | $0 \in \mathrm{DD}_q(K)$ | `[proved in Lean]` |
| `isDD_of_mem_K` | $c \cdot 1 \in \mathrm{DD}_q(K)$ for all $c \in K$ | `[proved in Lean]` |
| `isDD_add` | $f, g \in \mathrm{DD}_q(K) \implies f + g \in \mathrm{DD}_q(K)$ | `[proved in Lean]` |
| `isDD_sub` | $f, g \in \mathrm{DD}_q(K) \implies f - g \in \mathrm{DD}_q(K)$ | `[proved in Lean]` |
| `isDD_smul` | $f \in \mathrm{DD}_q(K) \implies c \cdot f \in \mathrm{DD}_q(K)$ for all $c \in K$ | `[proved in Lean]` |
| `isDD_D` | $f \in \mathrm{DD}_q(K) \implies D f \in \mathrm{DD}_q(K)$ | `[proved in Lean]` |
| `isDD_of_D` | $D g \in \mathrm{DD}_q(K) \implies g \in \mathrm{DD}_q(K)$ (integration $J$) | `[proved in Lean]` |
| `isDD_S_q` | $f \in \mathrm{DD}_q(K) \implies S_q f \in \mathrm{DD}_q(K)$ | `[proved in Lean]` |
| `isDD_of_sub_S` | $g - S_q g \in \mathrm{DD}_q(K) \implies g \in \mathrm{DD}_q(K)$ ($J_q$) | `[proved in Lean]` |
| `isDD_of_D_sub_id` | $D g - g \in \mathrm{DD}_q(K) \implies g \in \mathrm{DD}_q(K)$ ($\mathrm{Fix}(\cdot; J)$) | `[proved in Lean]` |
| `isDD_of_D2_sub_id` | $D^2 g - g \in \mathrm{DD}_q(K) \implies g \in \mathrm{DD}_q(K)$ ($\mathrm{Fix}(\cdot; J^2)$) | `[proved in Lean]` |
| `isDD_of_comm_scaling` | $f \in \mathrm{DD}_q(K) \implies T f \in \mathrm{DD}_q(K)$ for any commuting scaling $T$ | `[proved in Lean]` |

### `DDClosurePowerSeries.lean` (27 theorems)

| Theorem(s) | Plain-Math Statement | Status |
|---|---|---|
| `isDD_R_iff_isDD_fracSubfield` | $f \in \mathrm{DD}_q(R) \iff \iota(f) \in \mathrm{DD}_q(\mathrm{Frac}(R))$ (denominator clearing) | `[proved in Lean]` |
| `isDD_R_add`, `isDD_R_sub`, `isDD_R_mul_mem`, `isDD_R_Mx`, `isDD_R_D`, `isDD_R_J`, `isDD_R_S_c`, `isDD_R_H`, `isDD_R_Jq`, `isDD_R_fix_Mx`, `isDD_R_fix_J`, `isDD_R_fix_J2` | General higher-order closure of $\mathrm{DD}_q(R)$ on `PowerSeries ℚ` for any $(D, S)$-stable subring $R \supseteq \mathbb{Q}[x]$ | `[proved in Lean]` |
| `polyDD_add`, `polyDD_D`, `polyDD_J`, `polyDD_Mx`, `polyDD_S_c`, `polyDD_H`, `polyDD_Jq` | Higher-order closure of $\mathrm{DD}_q(\mathbb{Q}[x])$ under $+, D, J, M_x, S_c$ ($c \neq 0$), $H, J_q$ | `[proved in Lean]` |
| `expPolyDD_add`, `expPolyDD_D`, `expPolyDD_J`, `expPolyDD_Mx`, `expPolyDD_S_c`, `expPolyDD_H`, `expPolyDD_Jq` | Higher-order closure of $\mathrm{DD}_q(\mathbb{Q}[x, \{e^{\rho x} : \rho \in \mathbb{Q}\}])$ under $+, D, J, M_x, S_c$ ($c \neq 0$), $H, J_q$ | `[proved in Lean]` |

**What remains open in Part 1:** General higher-order closure under **multiplication** $f \cdot g$ of two arbitrary $\mathrm{DD}_q$ series (as opposed to scalar multiplication $r \cdot f$ with $r \in R$, which is proved above, and first-order homogeneous products, proved in Stage 10). Showing $f \cdot g \in \mathrm{DD}_q$ for arbitrary higher-order $f, g$ requires tensor-product elimination in $K\langle D_1, S_{q,1}, D_2, S_{q,2}\rangle$ rather than single-variable Left Ore.

---

# Part 2: Extended Impossibility Proofs for the Cantor Moments

Recall from `/workspace/research/cantor-not-holonomic/PROOF.md` that $\mu_n = \int_0^1 t^n\,d\mu_C(t)$ are the moments of the standard middle-third Cantor measure $\mu_C$, with entire EGF $\Phi(x) = \sum_{n=0}^{\infty} \frac{\mu_n}{n!} x^n = \int_0^1 e^{xs}\,d\mu_C(s)$, Laplace transform $g(x) = e^{-x}\Phi(x) = \int_0^1 e^{-xs}\,d\mu_C(s)$, Cantor zeta function
$$Z(u) := \int_0^1 s^{-u}\,d\mu_C(s) = \frac{3^u}{2 - 3^u}\,E(u), \qquad E(u) := \int_0^1 (t + 2)^{-u}\,d\mu_C(t),$$
and complex dimensions $u_r := d + \frac{2\pi i r}{\ln 3}$ ($r \in \mathbb{Z}$, $d := \frac{\ln 2}{\ln 3}$), where $E(u_r) \neq 0$ for infinitely many $r \in \mathbb{Z}$ (proved in Lemma 3.1(2) of `PROOF.md` via `[cited theorem with hypotheses checked]`: Uniqueness of Fourier–Stieltjes coefficients on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, Katznelson Ch. I §7 / Rudin §1.3).

---

## 2A. All Complex and Unit-Modulus Bases: $\mathbb{C}[n, q_1^n, \dots, q_s^n]$ for Any $q_i \in \mathbb{C}^\times$

### Theorem 2A (Non-$\mathbb{C}[n, q_1^n, \dots, q_s^n]$-Recursiveness for All $q_i \in \mathbb{C}^\times$) `[paper proof]`

*Let $\lambda_1, \dots, \lambda_m \in \mathbb{C}^\times$ be pairwise distinct nonzero complex numbers (in particular, all monomials $q_1^{a_1} \cdots q_s^{a_s}$ generated by any finite set of complex bases $q_1, \dots, q_s \in \mathbb{C}^\times$, including negative reals, roots of unity, and unit-modulus non-roots-of-unity). Then the Cantor moments $(\mu_n)_{n \ge 0}$ satisfy **no** nontrivial linear recurrence of the form*
$$\sum_{j=0}^{d} \sum_{t=1}^{m} P_{j,t}(n)\, \lambda_t^n\, \mu_{n+j} = 0 \qquad (\forall n \ge n_0)$$
*with polynomials $P_{j,t} \in \mathbb{C}[n]$ not all zero.*

#### Remark on Roots of Unity and Residue-Class Reduction
When $q$ is a primitive $M$-th root of unity ($q^M = 1$, $M \ge 1$), $\lambda_t = q^t$ is $M$-periodic. By character orthogonality (`root_of_unity_residue_nontrivial` `[proved in Lean]`), if $P_0, \dots, P_{M-1} \in \mathbb{C}[n]$ are not all zero, then $\sum_{t=0}^{M-1} q^{tr} P_t(n) \not\equiv 0$ for at least one residue class $r \in \{0, \dots, M-1\}$. However, restricting $\sum_{j=0}^d P_j(n, q^n) \mu_{n+j} = 0$ to $n = Mm + r$ still couples $\mu_{Mm+r+j}$ across distinct residue classes $r + j \pmod M$, and an order-$0$ periodic recurrence such as $(1 + (-1)^n) u_n = 0$ constrains only even $n$ while leaving odd $n$ completely unconstrained. Thus a naive single-residue reduction to $\mathbb{C}[n]$ does **not** suffice in general. By contrast, the complex extreme-point Mellin proof below handles **all** $\lambda_1, \dots, \lambda_m \in \mathbb{C}^\times$ — including roots of unity, $|q| = 1$ non-roots-of-unity, negative reals, and arbitrary complex bases — in one unified argument.

#### Proof of Theorem 2A `[paper proof]`

1. **Reduction to an EGF differential-dilation equation:**
   Discard any index $t$ for which $P_{j,t} \equiv 0$ for all $j \in \{0, \dots, d\}$. Since not all $P_{j,t}$ vanish, $m \ge 1$ and for **every** $t \in \{1, \dots, m\}$ there exists $j$ with $P_{j,t} \not\equiv 0$.
   Set $a_n := \mu_n / n!$ and $Q_{j,t}(n) := P_{j,t}(n) \prod_{i=1}^j (n + i) \in \mathbb{C}[n]$. Since $\mathbb{C}[n]$ is an integral domain, for every $t$ not all $Q_{j,t}$ are zero, and
   $$\sum_{j=0}^{d} \sum_{t=1}^{m} Q_{j,t}(n)\, \lambda_t^n\, a_{n+j} = 0 \qquad (\forall n \ge n_0).$$
   Let $K := \max_{j,t} \deg(Q_{j,t})$ and expand $Q_{j,t}(n) = \sum_{k=0}^{K} c_{j,t,k}\, (n + j)^{\underline{k}}$ in the falling-factorial basis. Since $\Phi^{(k)}(\lambda_t x) = \sum_{r=0}^{\infty} (r+k)^{\underline{k}} a_{r+k} \lambda_t^r x^r$, extracting $[x^{n+d}]$ from $x^{d-j+k} \lambda_t^{k-j} \Phi^{(k)}(\lambda_t x)$ (with $r = n + j - k$) gives $(n+j)^{\underline{k}} a_{n+j} \lambda_t^n$. Defining
   $$p_{t,k}(x) := \sum_{j=0}^{d} c_{j,t,k}\, \lambda_t^{k-j}\, x^{d-j+k} \in \mathbb{C}[x],$$
   the powers $x^{d-j+k}$ ($j = 0, \dots, d$) are pairwise distinct for fixed $(t, k)$ and $\lambda_t^{k-j} \neq 0$, so $p_{t,k} \equiv 0 \iff c_{j,t,k} = 0$ for all $j$. Hence for **every** $t \in \{1, \dots, m\}$, not all $p_{t,k}$ vanish identically. The entire function
   $$G(x) := \sum_{t=1}^{m} \sum_{k=0}^{K} p_{t,k}(x)\, \Phi^{(k)}(\lambda_t x)$$
   has $[x^{n+d}] G(x) = 0$ for all $n \ge n_0$, so $G(x) = R(x)$ is a polynomial of degree $< N := n_0 + d$.

2. **Complex extreme-point isolation and exponential decay along a rotated ray:**
   Apply `complex_extreme_point` and `complex_exponential_decay_margin` `[proved in Lean]` to $S = \{\lambda_1, \dots, \lambda_m\} \subset \mathbb{C}^\times$: choose $t_0 \in \{1, \dots, m\}$ maximizing $|\lambda_t|$, and set $\nu_t := \lambda_t / \lambda_{t_0}$. Then $\nu_{t_0} = 1$, while for every $t \neq t_0$ we have $|\nu_t| \le 1$ and $\nu_t \neq 1$, hence $\operatorname{Re}(\nu_t) < 1$. Setting
   $$\delta := \min\!\left(1,\; 1 - \max_{t \neq t_0} \operatorname{Re}(\nu_t)\right) > 0$$
   (or $\delta := 1$ if $m = 1$), we have $\operatorname{Re}(\nu_t s - 1) \le -\delta$ for all $t \neq t_0$ and all $s \in [0, 1]$ (`complex_exponential_decay_margin` `[proved in Lean]`).

   Substitute $x = y / \lambda_{t_0}$ with $y > 0$ real and multiply by $e^{-y}$. Since $\Phi(z) = \int_0^1 e^{zs}\,d\mu_C(s)$ and differentiating $k$ times under the integral sign (dominated by $s^k e^{(|z|+1)s} \le e^{|z|+1}$ on a unit disk) gives $\Phi^{(k)}(z) = \int_0^1 s^k e^{zs}\,d\mu_C(s)$, for every $t \neq t_0$ and $y > 0$:
   $$\left|e^{-y}\Phi^{(k)}(\nu_t y)\right| = \left|\int_0^1 s^k e^{(\nu_t s - 1)y}\,d\mu_C(s)\right| \le \int_0^1 e^{\operatorname{Re}(\nu_t s - 1)y}\,d\mu_C(s) \le e^{-\delta y}.$$
   Likewise $|e^{-y} R(y/\lambda_{t_0})| = O(y^N e^{-y}) = O(y^N e^{-\delta y})$. For $t = t_0$, since $\Phi(y) = e^y g(y)$, the Leibniz rule gives $e^{-y}\Phi^{(k)}(y) = \sum_{j=0}^{k} \binom{k}{j} g^{(j)}(y)$. Therefore
   $$h(y) := \sum_{j=0}^{K} \tilde{p}_j(y)\, g^{(j)}(y) = O\!\left(y^D e^{-\delta y}\right) \qquad (y \to +\infty),$$
   where $\tilde{p}_j(y) := \sum_{k=j}^{K} \binom{k}{j} p_{t_0, k}(y/\lambda_{t_0}) \in \mathbb{C}[y]$ and $D := \max(\deg R, \max_{t,k} \deg p_{t,k})$. Since the upper-triangular matrix $\left(\binom{k}{j}\right)$ is invertible and not all $p_{t_0, k}$ vanish, not all $\tilde{p}_j$ vanish identically.

3. **Mellin pole contradiction:**
   Write $\tilde{p}_j(y) = \sum_{a=0}^{D} c_{j,a} y^a$ and $m_0 := \max\{a - j : c_{j,a} \neq 0\} \in \mathbb{Z}$.
   - Because $h(y) = O(y^D e^{-\delta y})$ with $\delta > 0$, $H(w) := \int_1^{\infty} h(y) y^{w-1}\,dy$ is **entire** on $\mathbb{C}$.
   - By `[cited theorem with hypotheses checked]` (Tonelli–Fubini theorem, Rudin *Real and Complex Analysis* Thm 8.8; hypothesis checked: on the nonempty strip $-a < \operatorname{Re}(w) < d + j - a$, $\int_0^1 \int_0^\infty y^{\operatorname{Re}(w)+a-1} s^j e^{-ys}\,dy\,d\mu_C(s) = \Gamma(\operatorname{Re}(w)+a) Z(\operatorname{Re}(w)+a-j) < \infty$),
     $$\int_0^{\infty} y^{w+a-1} g^{(j)}(y)\,dy = (-1)^j \Gamma(w+a)\, Z(w+a-j).$$
   - Splitting $\int_0^\infty = \int_0^1 + \int_1^\infty$, the $\int_0^1$ piece is meromorphic with poles only on $\mathbb{Z} \subset \mathbb{R}$.
   - Taking residues at $w_r := d - m_0 + \frac{2\pi i r}{\ln 3}$ ($r \in \mathbb{Z} \setminus \{0\}$): $H(w)$ has residue $0$, the $\int_0^1$ sum has residue $0$, terms with $a - j < m_0$ are holomorphic at $w_r$, and terms with $a - j = m_0$ give
     $$0 = -\frac{2}{\ln 3}\, E(u_r)\, \Gamma(u_r)\, Q(u_r), \qquad Q(u) := \sum_{j} (-1)^j c_{j, j+m_0} \prod_{i=0}^{j-1}(u + i) \in \mathbb{C}[u].$$
   - Since $\Gamma(u_r) \neq 0$ and $E(u_r) \neq 0$ for infinitely many $r \in \mathbb{Z} \setminus \{0\}$ (Lemma 3.1(2) of `PROOF.md`), $Q \equiv 0$. Since the rising factorials have pairwise distinct degrees, $c_{j, j+m_0} = 0$ for all $j$, contradicting the definition of $m_0$. $\square$

---

## 2B. Gamma-Ratio Coefficients: $\mathbb{C}[n, \gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_s}(n)]$ for Rational $\alpha_i \in \mathbb{Q}$

For $\alpha \in \mathbb{Q} \setminus \mathbb{Z}_{\le 0}$ (or for $n$ large enough that $n + \alpha > 0$), define the normalized Gamma ratio
$$\gamma_\alpha(n) := \frac{\Gamma(n + \alpha)}{\Gamma(\alpha)\,\Gamma(n + 1)} = \frac{(\alpha)_n}{n!}, \qquad \frac{\gamma_\alpha(n+1)}{\gamma_\alpha(n)} = \frac{n + \alpha}{n + 1} \in \mathbb{Q}(n).$$
(Note that $\frac{\Gamma(n+\alpha)}{\Gamma(n+1)} = \Gamma(\alpha)\,\gamma_\alpha(n)$ differs only by the nonzero constant $\Gamma(\alpha) \in \mathbb{C}^\times$, so $\mathbb{C}[n, \Gamma(n+\alpha)/\Gamma(n+1)] = \mathbb{C}[n, \gamma_\alpha(n)]$.)

### Theorem 2B-1 ($\Gamma$-Gauge / Single-Power Impossibility) `[proved in Lean]`

*For any $\alpha \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and any integer $r \in \mathbb{Z}$, the Gamma-weighted Cantor sequence $v_n := \gamma_\alpha(n)^r \mu_n$ is **not** P-recursive over $\mathbb{C}$ (`gammaRatio_cantor_not_P_recursive`).*

*Proof summary:* Since $\gamma_\alpha(n+j) = \gamma_\alpha(n) \frac{\prod_{i=0}^{j-1}(n+i+\alpha)}{\prod_{i=0}^{j-1}(n+i+1)}$ and $\gamma_\alpha(n) \neq 0$, dividing out $\gamma_\alpha(n)^r$ and clearing denominators by $\left(\prod_{i=0}^{d-1}(n+i+1)\right)^r$ (for $r \ge 0$) or $\left(\prod_{i=0}^{d-1}(n+i+\alpha)\right)^{|r|}$ (for $r < 0$) yields a nontrivial $\mathbb{C}[n]$-recurrence for $(\mu_n)$, contradicting `cantorMoment_not_P_recursive`. $\square$

### Lemma 2B-2 (Algebraic Independence of Formal Gamma-Ratio Expansions Over $\mathbb{C}(n)$) `[paper proof]`

*Let $\alpha_1, \dots, \alpha_s \in \mathbb{Q} \setminus \mathbb{Z}$ lie in pairwise distinct $\mathbb{Z}$-cosets, and let $q \in \mathbb{Z}_{\ge 2}$ be a common denominator of $\alpha_1, \dots, \alpha_s$. By Stirling's asymptotic expansion for ratios of Gamma functions (`[cited theorem with hypotheses checked]`: Tricomi–Erdélyi 1951 / DLMF 5.11.13; hypothesis checked: fixed $\alpha_i \in \mathbb{Q}$, $n \to +\infty$), each $\Gamma(n+\alpha_i)/\Gamma(n+1)$ admits a complete Poincaré asymptotic expansion*
$$\hat{\gamma}_{\alpha_i}(n) := n^{\alpha_i - 1} \sum_{m=0}^{\infty} g_m(\alpha_i)\, n^{-m} \in \mathbb{C}((n^{-1/q})), \qquad g_0(\alpha_i) = 1.$$
*Then $\hat{\gamma}_{\alpha_1}(n), \dots, \hat{\gamma}_{\alpha_s}(n)$ are **algebraically independent over $\mathbb{C}(n)$** inside the Puiseux field $\mathbb{C}((n^{-1/q}))$. Consequently, every nonzero $C(n) \in \mathbb{C}[n, \gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_s}(n)]$ has a **nonzero** leading asymptotic term $b\, n^\beta (1 + O(n^{-1/q}))$ with $b \in \mathbb{C}^\times$ and $\beta \in \frac{1}{q}\mathbb{Z}$.*

*Proof:* Each formal series satisfies the exact shift identity $\hat{\gamma}_{\alpha_i}(n+1) = \frac{n+\alpha_i}{n+1}\hat{\gamma}_{\alpha_i}(n)$ in $\mathbb{C}((n^{-1/q}))$ (since $\frac{\Gamma(n+1+\alpha_i)}{\Gamma(n+2)} = \frac{n+\alpha_i}{n+1}\frac{\Gamma(n+\alpha_i)}{\Gamma(n+1)}$ and asymptotic expansions are unique and commute with rational multiplication and $n \mapsto n+1$). Suppose for contradiction that there exists a nontrivial $\mathbb{C}(n)$-linear relation
$$\sum_{\mathbf{k} \in S} Q_{\mathbf{k}}(n)\, M_{\mathbf{k}}(n) = 0, \qquad M_{\mathbf{k}}(n) := \prod_{i=1}^{s} \hat{\gamma}_{\alpha_i}(n)^{k_i},$$
with finite $S \subset \mathbb{N}^s$, $Q_{\mathbf{k}} \in \mathbb{C}(n)^\times$, and $|S|$ **minimal**. Clearly $|S| \ge 2$. Pick $\mathbf{k}_0 \in S$ and divide by $Q_{\mathbf{k}_0}(n)$ so $Q_{\mathbf{k}_0} = 1$. Apply $n \mapsto n+1$ and divide by $R_{\mathbf{k}_0}(n) := \prod_{i=1}^s \left(\frac{n+\alpha_i}{n+1}\right)^{k_{0,i}}$:
$$M_{\mathbf{k}_0}(n) + \sum_{\mathbf{k} \in S \setminus \{\mathbf{k}_0\}} Q_{\mathbf{k}}(n+1)\, \frac{R_{\mathbf{k}}(n)}{R_{\mathbf{k}_0}(n)}\, M_{\mathbf{k}}(n) = 0.$$
Subtracting the original relation eliminates $M_{\mathbf{k}_0}(n)$, leaving a relation supported on $S \setminus \{\mathbf{k}_0\}$. By minimality of $|S|$, every coefficient vanishes in $\mathbb{C}(n)$:
$$\frac{Q_{\mathbf{k}}(n+1)}{Q_{\mathbf{k}}(n)} = \prod_{i=1}^{s} \left(\frac{n + \alpha_i}{n + 1}\right)^{k_{0,i} - k_i} \qquad (\forall \mathbf{k} \in S \setminus \{\mathbf{k}_0\}).$$
Pick any $\mathbf{k} \in S \setminus \{\mathbf{k}_0\}$; then $k_{0,i_0} - k_{i_0} \neq 0$ for some $i_0$. Writing $Q_{\mathbf{k}} = A/B$ with $A, B \in \mathbb{C}[n] \setminus \{0\}$, the total root-multiplicity sum (coset divisor sum) of $Q_{\mathbf{k}}(n+1)/Q_{\mathbf{k}}(n)$ in **every** $\mathbb{Z}$-coset is $0$ (because $p(n+1)$ has the exact same root count in $c + \mathbb{Z}$ as $p(n)$). On the other hand, since $\alpha_1, \dots, \alpha_s$ lie in pairwise distinct $\mathbb{Z}$-cosets and none lies in $\mathbb{Z}$, the coset divisor sum of the right-hand side in $-\alpha_{i_0} + \mathbb{Z}$ is $k_{0,i_0} - k_{i_0} \neq 0$, a contradiction. (The single-variable core of this coset-divisor obstruction is formalized in Lean as `gammaRatio_no_rational_shift` `[proved in Lean]`.) $\square$

### Lemma 2B-3 (Exact Asymptotic of Forward Differences $\Delta^k \mu_n$) `[paper proof]`

*For every $k \in \mathbb{N}$, let $\Delta u_n := u_{n+1} - u_n$ be the forward difference operator. Then as $n \to \infty$,*
$$\Delta^k \mu_n = (-1)^k\, n^{-d-k}\left(\frac{2}{\ln 3} \sum_{r \in \mathbb{Z}} E(u_r)\, \Gamma(u_r)\, \left(\prod_{m=0}^{k-1}(u_r + m)\right) e^{-2\pi i r \log_3 n} + O\!\left(n^{-1/2}\right)\right).$$

*Proof:*
1. **Integral representation and $(1-s)^n$ vs. $e^{-ns}$ comparison:**
   By symmetry of $\mu_C$ under $t \mapsto 1 - t$,
   $$\Delta^k \mu_n = \int_0^1 t^n (t-1)^k\,d\mu_C(t) = (-1)^k \int_0^1 (1-s)^n s^k\,d\mu_C(s).$$
   Set $f_k(x) := \int_0^1 s^k e^{-xs}\,d\mu_C(s) = (-1)^k g^{(k)}(x)$. For $s \in [0, 1/2]$, $\ln(1-s) \ge -s - s^2$ gives $0 \le e^{-ns} - (1-s)^n = e^{-ns}(1 - e^{n(\ln(1-s)+s)}) \le n s^2 e^{-ns}$, while on $[1/2, 1]$ both $e^{-ns}$ and $(1-s)^n$ are $\le e^{-n/2}$. Hence
   $$\left|(-1)^k \Delta^k \mu_n - f_k(n)\right| \le n\, f_{k+2}(n) + e^{-n/2}.$$
   Since $\mu_C([0, 3^{-m}]) = 2^{-m} = (3^{-m})^d$, we have $\mu_C([0, x]) \le 2 x^d$ for all $x \in (0, 1]$, so integrating by parts gives $f_{k+2}(n) = O(n^{-d-k-2})$ and hence $n\, f_{k+2}(n) + e^{-n/2} = O(n^{-d-k-1})$.
2. **Mellin inversion on $f_k(x)$:**
   By Tonelli–Fubini (already checked in Theorem 2A), $\mathcal{M}[f_k](w) = \int_0^\infty x^{w-1} f_k(x)\,dx = \Gamma(w)\, Z(w - k)$ on the fundamental strip $0 < \operatorname{Re}(w) < d + k$. By `[cited theorem with hypotheses checked]` (Mellin inversion theorem, Flajolet–Gourdon–Dumas 1995 Thm 2 / Titchmarsh *Fourier Integrals* Thm 28; hypotheses checked: $f_k$ is smooth on $(0, \infty)$, $O(1)$ as $x \to 0^+$, $O(x^{-d-k})$ as $x \to \infty$, and $\Gamma(c+it) Z(c-k+it) \in L^1(\mathbb{R})$ for $c \in (0, d+k)$ by Stirling's exponential decay $|\Gamma(\sigma + it)| = O(|t|^{\sigma - 1/2} e^{-\pi|t|/2})$),
   $$f_k(x) = \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty} x^{-w}\, \Gamma(w)\, Z(w - k)\, dw.$$
   Shift the contour **right** across $\operatorname{Re}(w) = d + k$ to $\operatorname{Re}(w) = d + k + \frac{1}{2}$ along rectangles with horizontal sides at $T_N = \frac{(2N+1)\pi}{\ln 3}$ (where $3^{iT_N} = -1$, so $|2 - 3^{\sigma - k + iT_N}|$ is bounded away from $0$ uniformly in $\sigma \in [c, d+k+1/2]$, and $|\Gamma(\sigma + iT_N)|$ decays exponentially in $T_N$, killing the horizontal integrals as $N \to \infty$). By Cauchy's residue theorem, shifting right picks up $-\sum_{r \in \mathbb{Z}} \operatorname{Res}_{w = u_r + k}$. Since $\operatorname{Res}_{w = u_r + k} Z(w-k) = -\frac{2}{\ln 3} E(u_r)$ and $\Gamma(u_r + k) = \Gamma(u_r)\prod_{m=0}^{k-1}(u_r + m)$, we obtain
   $$f_k(x) = \frac{2}{\ln 3} \sum_{r \in \mathbb{Z}} E(u_r)\, \Gamma(u_r)\, \left(\prod_{m=0}^{k-1}(u_r + m)\right) x^{-u_r - k} + \frac{1}{2\pi i}\int_{d+k+1/2 - i\infty}^{d+k+1/2 + i\infty} x^{-w}\Gamma(w)Z(w-k)\,dw.$$
   On the shifted line $\operatorname{Re}(w) = d + k + \frac{1}{2}$, $|3^{w-k}| = 2\sqrt{3} > 2$ so $|Z(w-k)| \le \frac{2\sqrt{3}}{2\sqrt{3}-2} 2^{-d-1/2}$ is uniformly bounded, and $\Gamma(d+k+1/2+it) \in L^1(\mathbb{R})$, so the remainder integral is $O(x^{-d-k-1/2})$. Setting $x = n$ and combining with Step 1 ($O(n^{-d-k-1}) \subset O(n^{-d-k-1/2})$) yields the claim. $\square$

### Theorem 2B (Non-$\mathbb{C}[n, \gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_s}(n)]$-Recursiveness for All Rational $\alpha_i \in \mathbb{Q}$) `[paper proof]`

*For any finite set of rational numbers $\alpha_1, \dots, \alpha_s \in \mathbb{Q}$, the Cantor moments $(\mu_n)_{n \ge 0}$ satisfy **no** nontrivial linear recurrence of any finite order $d$ with coefficients in $\mathbb{C}[n, \gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_s}(n)]$ (equivalently $\mathbb{C}[n, \Gamma(n+\alpha_1)/\Gamma(n+1), \dots, \Gamma(n+\alpha_s)/\Gamma(n+1)]$), holding for all $n \ge n_0$.*

#### Proof of Theorem 2B `[paper proof]`

1. **Coset reduction:** Any $\alpha_i \in \mathbb{Z}$ gives $\gamma_{\alpha_i}(n) \in \mathbb{Q}(n)$; if $\alpha_i - \alpha_j \in \mathbb{Z}$, then $\gamma_{\alpha_i}(n) / \gamma_{\alpha_j}(n) \in \mathbb{Q}(n)$. Clearing denominators in $\mathbb{Q}(n)$ reduces the ring to $\mathbb{C}[n, \gamma_{\beta_1}(n), \dots, \gamma_{\beta_{s'}}(n)]$ where $\beta_1, \dots, \beta_{s'} \in \mathbb{Q} \setminus \mathbb{Z}$ lie in pairwise distinct $\mathbb{Z}$-cosets (if $s' = 0$, Theorem 1B applies immediately). Let $q \in \mathbb{Z}_{\ge 2}$ be a common denominator of $\beta_1, \dots, \beta_{s'}$.

2. **Change to the forward-difference basis:** Suppose $\sum_{j=0}^{d} C_j(n)\, \mu_{n+j} = 0$ for all $n \ge n_0$ with $C_j \in \mathbb{C}[n, \gamma_{\beta_1}(n), \dots, \gamma_{\beta_{s'}}(n)]$ not all zero. Using $E^j = (1 + \Delta)^j = \sum_{k=0}^j \binom{j}{k}\Delta^k$, rewrite this as
   $$\sum_{k=0}^{d} \tilde{C}_k(n)\, \Delta^k \mu_n = 0, \qquad \tilde{C}_k(n) := \sum_{j=k}^{d} \binom{j}{k} C_j(n).$$
   Since the binomial matrix $\left(\binom{j}{k}\right)$ is invertible, not all $\tilde{C}_k$ are zero as elements of $\mathbb{C}[n, \gamma_{\beta_1}(n), \dots, \gamma_{\beta_{s'}}(n)]$.

3. **Dominant asymptotic balance and Fourier contradiction:** By Lemma 2B-2, every nonzero $\tilde{C}_k(n)$ has a nonzero leading asymptotic term $\tilde{C}_k(n) = b_k n^{\gamma_k}(1 + O(n^{-1/q}))$ with $b_k \in \mathbb{C}^\times$ and $\gamma_k \in \frac{1}{q}\mathbb{Z}$. Let
   $$M := \max\{\gamma_k - k : \tilde{C}_k \not\equiv 0\}.$$
   Dividing $\sum_{k=0}^{d} \tilde{C}_k(n) \Delta^k \mu_n = 0$ by $n^{M - d}$ and substituting Lemma 2B-3 gives, with $\varepsilon := \min(\frac{1}{2}, \frac{1}{q}) > 0$,
   $$F(\log_3 n) = O\!\left(n^{-\varepsilon}\right) \qquad (n \to \infty),$$
   where $F : \mathbb{R} \to \mathbb{C}$ is the continuous $1$-periodic function
   $$F(t) := \frac{2}{\ln 3} \sum_{r \in \mathbb{Z}} E(u_r)\, \Gamma(u_r)\, Q(u_r)\, e^{-2\pi i r t}, \qquad Q(u) := \sum_{k : \gamma_k - k = M} (-1)^k b_k \prod_{m=0}^{k-1}(u + m) \in \mathbb{C}[u].$$
   Since $\log_3(n+1) - \log_3 n \le \frac{1}{n \ln 3} \to 0$ and $\log_3 n \to \infty$, the fractional parts $\{\log_3 n\}_{n \ge N}$ are dense in $[0, 1]$ for every $N$. Because $F$ is continuous and $F(\log_3 n) \to 0$, we obtain $F(t) \equiv 0$ for all $t \in \mathbb{R}$. Since the Fourier series of $F$ converges absolutely and uniformly (by Stirling's exponential decay of $|\Gamma(u_r)|$), every Fourier coefficient vanishes:
   $$E(u_r)\, \Gamma(u_r)\, Q(u_r) = 0 \qquad (\forall r \in \mathbb{Z}).$$
   Because $\Gamma(u_r) \neq 0$ for all $r$ and $E(u_r) \neq 0$ for infinitely many $r \in \mathbb{Z}$ (Lemma 3.1(2) of `PROOF.md`), $Q(u)$ vanishes at infinitely many distinct points $u_r$, forcing $Q \equiv 0$. Since the rising factorials $\prod_{m=0}^{k-1}(u + m)$ have pairwise distinct degrees $k$, we get $b_k = 0$ for all $k$ with $\gamma_k - k = M$, contradicting $b_k \in \mathbb{C}^\times$. $\square$

---

## 2C. Part 2 Lean Theorem Index (5 Theorems, All `[proved in Lean]`)

| Theorem | Plain-Math Statement | Role in Part 2 | Status |
|---|---|---|---|
| `complex_extreme_point` | $\forall$ finite nonempty $S \subset \mathbb{C}^\times$, $\exists z_0 \in S$ with $\operatorname{Re}(z/z_0) < 1$ for all $z \in S \setminus \{z_0\}$ | Geometric isolation in Theorem 2A | `[proved in Lean]` |
| `complex_exponential_decay_margin` | $\exists z_0 \in S, \delta > 0$ with $\operatorname{Re}((z/z_0)s - 1) \le -\delta$ for all $z \in S \setminus \{z_0\}, s \in [0, 1]$ | Uniform decay bound in Theorem 2A | `[proved in Lean]` |
| `root_of_unity_residue_nontrivial` | Character orthogonality for primitive $M$-th roots of unity | Root-of-unity analysis in §2A | `[proved in Lean]` |
| `gammaRatio_cantor_not_P_recursive` | For $\alpha \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}, r \in \mathbb{Z}$, $v_n = (\gamma_\alpha(n))^r \mu_n$ is not P-recursive | Theorem 2B-1 ($\Gamma$-gauge) | `[proved in Lean]` |
| `gammaRatio_no_rational_shift` | For $\alpha \in \mathbb{C} \setminus \mathbb{Z}, R \ge 1$, no nonzero $A, B \in \mathbb{C}[X]$ satisfy $A(X+1)B(X)(X+1)^R = A(X)B(X+1)(X+\alpha)^R$ | Core obstruction in Lemma 2B-2 | `[proved in Lean]` |

---

## 3. Honest Summary of What Remains Open

1. **Part 1 (Lean):** General higher-order closure under **multiplication** $f \cdot g$ of two arbitrary $\mathrm{DD}_q$ series (scalar multiplication $r \cdot f$ for $r \in R$ is proved; general $f \cdot g$ needs tensor-product Ore elimination).
2. **Part 2 (Paper):** Mixing **both** multiple complex bases $q_1^n, \dots, q_s^n$ (with multiple distinct bases tying on the circle of maximal modulus) **and** Gamma ratios $\gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_r}(n)$ simultaneously in the single ring $\mathbb{C}[n, q_1^n, \dots, q_s^n, \gamma_{\alpha_1}(n), \dots, \gamma_{\alpha_r}(n)]$. (Each family separately is now completely proved in Theorems 2A and 2B, and the single-power $\Gamma$-gauge mixed with any complex bases $q_i^n$ also follows immediately by clearing $\gamma_\alpha(n)^r$ into Theorem 2A.)
3. **Part 2 (Lean):** Formalizing the analytic Mellin-inversion, Cauchy-residue, and Fourier–Stieltjes uniqueness steps of Theorems 2A and 2B in Lean 4 (currently `[paper proof]`, with the algebraic and geometric cores `[proved in Lean]`).
