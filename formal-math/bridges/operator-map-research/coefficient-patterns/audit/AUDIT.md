# Independent Audit of `ore_engine.py` & `PATTERNS.md`

**Audit directory:** `/workspace/research/coefficient-patterns/audit/`  
**Audited artifacts (read-only):** `/workspace/research/coefficient-patterns/ore_engine.py`, `/workspace/research/coefficient-patterns/PATTERNS.md`, `/workspace/research/emergence-engine/series_ops.py`, `/workspace/research/emergence-engine/dd_close.py`, `/workspace/research/stage11-closure-impossibility/DDClosureGeneral.lean`, `PROOFS.md`.  
**Notation:** Exact fractions and exact symbols only (no decimals).  
**Verdict legend:** `proved` | `proved-with-fix` | `verified-only` | `wrong`.

---

## 1. Verdict Table

| # | Claim / Rule (`PATTERNS.md` / `ore_engine.py`) | Verdict | Summary & Required Fix (if any) | Check Script |
|---|---|---|---|---|
| 1a | **Cantor EGF seed equation:** $\left(1 - \frac{1+e^{2x/3}}{2} S_{1/3}\right) C(x) = 0$ (`PATTERNS.md` L41) | **`proved`** | Follows directly from `cantor_moments` recurrence in `series_ops.py` for all $k \ge 0$ (including $k=0$). | `audit_01_seeds_and_commutation.py` |
| 1b | **Takagi EGF seed equation:** $\left(1 - \frac{1+e^{x/2}}{4} S_{1/2}\right) T(x) = \frac{(1-e^{x/2})^2}{x^2}$ (`PATTERNS.md` L41) | **`proved`** | Follows directly from `takagi_moments` in `series_ops.py` with $\operatorname{tent}(t) = \min(t, 1-t)$ (peak $1/2$); removable singularity at $x=0$ has exact limit $1/4$ and exact $[x^k] = (1 - 2^{-(k+1)})/(k+2)!$. | `audit_01_seeds_and_commutation.py` |
| 1c | **Homogeneity preservation:** $R=0 \mapsto 0$ and nonvanishing $R$ preserved (`PATTERNS.md` L44) | **`proved-with-fix`** | $R=0 \mapsto 0$ is **proved** (Cantor homogeneity). Nonvanishing $R$ is **not** proved in general: a nonzero left multiplier $Q$ can annihilate nonzero $R$ (counterexample: $Q=(D-\tfrac{1}{2})D$ annihilates $R_{\text{toy}}=1+e^{x/2}$). Nonvanishing on Takagi is `verified-only` on the $29$ corpus + $53$ closed open Takagi words. | `audit_03_elimination_and_examples.py`, `audit_04_grammar_and_code_review.py` |
| 2 | **Ore commutation rules & `OreOp` multiplication:** $(S_a D^i)(S_b D^j) = b^i S_{ab} D^{i+j}$, $D(C S_a D^i) = C' S_a D^i + a C S_a D^{i+1}$, $S_b(C S_a D^i) = S_b(C) S_{ba} D^i$, and `right_mul_expr` (`PATTERNS.md` L47) | **`proved`** | Exact chain-rule / Leibniz-rule identities; `OreOp.compose` matches direct SymPy evaluation on $e^{\rho x} x^3$. | `audit_01_seeds_and_commutation.py` |
| 3 | **Right-composition (EGF, $\beta=0$):** $J, J_2, M_x, H, S_a, J_q, \operatorname{Fix}(\cdot; M_x), \operatorname{Fix}(\cdot; M_x \circ S_a)$ (`PATTERNS.md` L47–48) | **`proved-with-fix`** | Exact for all well-defined inputs (no integration-constant error in forward implication $g = J f \implies D g = f$). **Fix:** `ore_engine.py` lacks the $f(0) = 0$ precondition guard for $H$ at $\beta = 0$, silently emitting a spurious equation for undefined `H(cantor_egf)`. | `audit_02_pushforward_gauge_borel.py`, `audit_04_grammar_and_code_review.py` |
| 4 | **Gamma-gauge collapse:** $\widetilde{J^\alpha f} = J^m(\tilde{f})$ for $\beta+\alpha = m+r$; $J_{1/2}, J_{1/3}$ at $\beta=0$ yield identical unweighted series; $H \mapsto xD+\beta$; $M_x \mapsto (xD+\beta+1)\tilde{f} = M\tilde{g}$ (`PATTERNS.md` L50) | **`proved`** | Pochhammer factor $(r+1)_{n+m}$ cancels identically. Verified symbolically for general $\beta, \alpha, m, r, n$ and on all 4 seeds in `series_ops.py`, including `Mx(J12(...))` and `H(J12(...))`. | `audit_02_pushforward_gauge_borel.py`, `audit_04_grammar_and_code_review.py` |
| 5 | **Borel conjugation for OGF seeds & all 21 OGF/EGF `Fix` rules** (`PATTERNS.md` L49–52) | **`proved`** | All 8 atomic OGF rules and all 21 OGF & 21 EGF `Fix` branches verified symbolically on $x^n$ / $x^n/n!$. Minor note: `PATTERNS.md` L52 writes $-81(\cdots)(DxD)^4 g = 0$ (leading coeff $-162$), whereas `ore_engine.py` normalizes leading coeff to $+162$ (equivalent up to global sign). | `audit_02_pushforward_gauge_borel.py`, `audit_05_all_fix_branches.py` |
| 6a | **Left elimination ($N = D$, $N = I - q^w S_q$, $N = xD+\beta$), $q$-orbit telescoping, & `DD_refined_exp` origin** (`PATTERNS.md` L56–59) | **`proved`** | Right-divisibility criteria and telescoping recurrence are exact. Existence of nonzero $Q$ follows from finite-dimensional rank over $\mathbb{Q}(x, E)$ (column count is fixed as $M$ grows), and $\tilde{L} \neq 0$ follows from the domain property of $\mathbb{Q}(x)[\{e^{\rho x}\}]\langle D, S_a \rangle$. $S_q^M(e^{\rho x}) = e^{q^M \rho x}$ proves the `DD_refined_exp` refinement. | `audit_03_elimination_and_examples.py` |
| 6b | **Worked example `Fix(takagi_egf; Jq_1/2)`** (`PATTERNS.md` L60–61) | **`proved`** | Hand symbolic calculation reproduces $v_0 = \frac{3-E^2}{4}$, $v_1 = \frac{3-E}{4}$, $Q = (3-E)-(3-E^2)S_{1/2}$, $Q(R_T)x^2 = -(E-1)^3(E^2-4E-9)$, factors $(E-3)$ on $S_1$ and $(E^2-3)$ on $S_{1/4}$, and primitive integer RHS $16(E-1)^3(E^2-4E-9)$ after clearing the denominator $16$ from $\tilde{L}\circ M$. | `audit_03_elimination_and_examples.py` |
| 6c | **Takagi RHS regimes (Pattern 4)** (`PATTERNS.md` L64–70) | **`proved-with-fix`** | Algebraic identities for Regimes 1–4 (including $2x^4(D-\frac{1}{2})D((1-E)^2/x^2)$ and $(D-\frac{1}{2})D((E-1)^2) = \frac{1}{2}E^2$) are **proved**. Corpus counts (15/5/5/4 of 29) are `verified-only`. | `audit_03_elimination_and_examples.py` |
| 6d | **Ore left-ideal Pareto front & non-uniqueness (Pattern 6)** (`PATTERNS.md` L76, L274) | **`proved`** | Distinct minimal elements in $\operatorname{Ann}(f)$ trade off $(r, d_x, s)$, witnessed by concrete examples. | `PATTERNS.md` / `ore_engine.py` |
| 7 | **Universal algebraic mechanism & existence for all 943 words (incl. 6 unsolved) + Stage 11 Lean agreement** (`PATTERNS.md` L11, L118) | **`proved-with-fix`** | **Existence** of an exact equation in $\mathbb{Q}[x, e^{\rho x}]\langle D, S_a \rangle$ for all 943 benchmark words (including the 6 timeouts) is **proved** by induction on word depth (all 35 ops and 14 $\beta>0$ ops in the 943 words are covered). **Fixes:** (1) Stage 11 Lean only proves **single-base** $K\langle D, S_q \rangle$ closure and does not cover multi-base, $\operatorname{Fix}(\cdot; J_q)$, $\operatorname{Fix}(\cdot; J+J_q)$, $\operatorname{Fix}(\cdot; H\circ J)$, $\Gamma$-gauge, or Borel conjugation—so the 943-word theorem is a paper proof, not yet Lean-formalized; (2) `ore_engine.py` generates *an* exact annihilating equation in the left ideal for every word, not literally "every equation" (cf. Pattern 6). | `audit_04_grammar_and_code_review.py`, `DDClosureGeneral.lean` |
| 8 | **Code review of `ore_engine.py`** | **`proved-with-fix`** | No "pass-by-luck" bug on the 943-word benchmark. Five edge-case guards/assumptions need fixing for general inputs outside the benchmark (see §8). | `audit_04_grammar_and_code_review.py` |

---

## 2. Detailed Proofs & Symbolic Audit

### 2.1 Seed Equations (Item 1)

**Cantor EGF.** In `series_ops.py`, `cantor_moments` defines $\mu_0 = 1$ and, for $k \ge 1$,
$$\mu_k = \frac{1}{2(3^k - 1)} \sum_{j=0}^{k-1} \binom{k}{j} 2^{k-j} \mu_j.$$
Multiplying by $2(3^k - 1)$ and adding $\mu_k$ to both sides gives
$$2 \cdot 3^k \mu_k = \mu_k + \sum_{j=0}^{k} \binom{k}{j} 2^{k-j} \mu_j.$$
Dividing by $2 \cdot 3^k k!$ yields, for all $k \ge 0$ (checked directly at $k=0$: $1 = \frac{1}{2} + \frac{1}{2}$),
$$\frac{\mu_k}{k!} = \frac{1}{2} \left(\frac{1}{3}\right)^k \frac{\mu_k}{k!} + \frac{1}{2} \sum_{j=0}^{k} \frac{(2/3)^{k-j}}{(k-j)!} \cdot \left(\frac{1}{3}\right)^j \frac{\mu_j}{j!}.$$
Multiplying by $x^k$ and summing over $k \ge 0$ gives $C(x) = \frac{1 + e^{2x/3}}{2} C(x/3)$, i.e. $\left(1 - \frac{1+e^{2x/3}}{2} S_{1/3}\right) C(x) = 0$.

**Takagi EGF.** In `series_ops.py`, `takagi_moments` defines for $k \ge 0$:
$$I_1(k) = \frac{1}{(k+2)2^{k+2}} = \int_0^{1/2} t \cdot t^k\,dt, \qquad I_2(k) = \left(\frac{1}{k+1} - \frac{1}{k+2}\right) - \left(\frac{1}{(k+1)2^{k+1}} - \frac{1}{(k+2)2^{k+2}}\right) = \int_{1/2}^{1} (1-t) t^k\,dt,$$
so $I_1(k) + I_2(k) = \int_0^1 \min(t, 1-t) t^k\,dt$ (tent function of peak height $1/2$). The recurrence is
$$\left(1 - \frac{1}{2^{k+1}}\right) \tau_k = I_1(k) + I_2(k) + \frac{1}{2^{k+2}} \sum_{j=0}^{k-1} \binom{k}{j} \tau_j.$$
Since $\frac{1}{2^{k+1}} = \frac{1}{4} \cdot \frac{1}{2^k} + \frac{1}{4} \cdot \frac{1}{2^k}$, adding $\frac{1}{2^{k+2}} \tau_k$ to both sides yields
$$\tau_k - \frac{1}{4}\left(\frac{1}{2}\right)^k \tau_k - \frac{1}{4} \sum_{j=0}^{k} \binom{k}{j} \left(\frac{1}{2}\right)^{k-j} \left(\frac{1}{2}\right)^j \tau_j = I_1(k) + I_2(k).$$
Multiplying by $x^k/k!$ and summing over $k \ge 0$ gives
$$\left(1 - \frac{1+e^{x/2}}{4} S_{1/2}\right) T(x) = \int_0^1 \min(t, 1-t) e^{tx}\,dt = \frac{(1 - e^{x/2})^2}{x^2}.$$
At $x = 0$, $(1 - e^{x/2})^2 = 1 - 2e^{x/2} + e^x = \sum_{m \ge 2} (1 - 2 \cdot 2^{-m}) \frac{x^m}{m!}$ vanishes to order $2$, so $(1 - e^{x/2})^2/x^2$ has a removable singularity with exact limit $1/4$ and coefficient $[x^k] = \frac{1 - 2^{-(k+1)}}{(k+2)!} = \frac{I_1(k)+I_2(k)}{k!}$ for all $k \ge 0$.

**Homogeneity counterexample.** In `PATTERNS.md` L44, the claim that left multipliers preserve $R \neq 0$ "(modulo left multipliers that do not annihilate $R$)" is circular. In general, $Q \neq 0$ can annihilate $R \neq 0$: e.g., $Q = (D - \frac{1}{2})D$ annihilates $R_{\text{toy}} = 1 + e^{x/2} \neq 0$.

### 2.2 Commutation Rules (Item 2)

With $(S_a D^i)(f)(x) = f^{(i)}(ax)$:
- $(S_a D^i)(S_b D^j f)(x) = S_a\big(D^i(f^{(j)}(bx))\big) = S_a\big(b^i f^{(i+j)}(bx)\big) = b^i f^{(i+j)}(abx) = b^i (S_{ab} D^{i+j} f)(x)$.
- $D(C(x) f^{(i)}(ax)) = C'(x) f^{(i)}(ax) + a C(x) f^{(i+1)}(ax) = (C' S_a D^i + a C S_a D^{i+1})(f)(x)$.
- $S_b(C(x) f^{(i)}(ax)) = C(bx) f^{(i)}(abx) = (S_b(C) S_{ba} D^i)(f)(x)$.
- $((C S_a D^i) \circ h)(f)(x) = C(x) S_a(D^i(h f))(x) = \sum_{m=0}^i \binom{i}{m} C(x) S_a(h^{(m)}) (S_a D^{i-m} f)(x)$.

### 2.3 Right-Composition & Initial Conditions (Item 3)

In EGF space ($\beta = 0$):
- $g = J f = \int_0^x f(t)\,dt \implies D g = f$ identically as formal power series. Thus $L f = R \implies (L \circ D) g = R$ holds without any integration-constant correction (constants of integration affect *uniqueness* of solutions of $(L\circ D)g = R$, not validity). Identical reasoning applies to $J_2$ ($D^2 g = f$) and $J_q$ ($g(0)=0$ and $(I - S_q) g = (1-q) x f$, so $\frac{1}{(1-q)x}(I-S_q) g = f$ identically).
- $g = M_x f = x f$ has $g(0)=0$, so $x^{-1} g = f \in \mathbb{Q}[[x]]$ has no pole; multiplying by $x^{-1}$ on the right in $\mathbb{Q}(x)[e^{\rho x}]\langle D, S_a \rangle$ and clearing the common polynomial denominator in $\mathbb{Q}[x]$ at the end yields an exact polynomial-coefficient equation for $g$.
- $g = H f$: in `series_ops.py`, `op_H` requires $f(0) = 0$ when $\beta = 0$ (returning `None` otherwise). When $f(0) = 0$, $(x D) g = f$ holds identically. `ore_engine.py` omits the $f(0)=0$ check.

### 2.4 Gamma-Gauge Collapse (Item 4)

In `series_ops.py`, `op_J_alpha(f, alpha)` maps $f$ (offset $\beta \in [0, 1)$) to $g$ (offset $r = \beta + \alpha - m \in [0, 1)$, $m = \lfloor \beta + \alpha \rfloor \in \mathbb{Z}_{\ge 0}$) with $g_k = 0$ for $k < m$ and
$$g_{n+m} = f_n \frac{(\beta+1)_n}{(r+1)_{n+m}} \qquad (n \ge 0).$$
Applying `_gamma_unweight_list` ($\tilde{c}_k = c_k (\text{offset}+1)_k / k!$) cancels $(r+1)_{n+m}$ identically:
$$\tilde{g}_{n+m} = g_{n+m} \frac{(r+1)_{n+m}}{(n+m)!} = f_n \frac{(\beta+1)_n}{(n+m)!} = \left(f_n \frac{(\beta+1)_n}{n!}\right) \frac{n!}{(n+m)!} = \tilde{f}_n \frac{n!}{(n+m)!} = [x^{n+m}] J^m(\tilde{f}).$$
- **EGF:** $D^m \tilde{g} = \tilde{f}$. When $\beta = 0$ and $\alpha \in \{1/2, 1/3\}$, $m = 0$, so $\tilde{g} = \tilde{f} = f$ term-for-term!
- **OGF (Borel after Gamma-unweight):** $[x^{n+m}] \mathcal{B}[\tilde{g}] = \frac{\tilde{g}_{n+m}}{(n+m)!} = \frac{\tilde{f}_n}{n!} \left(\frac{n!}{(n+m)!}\right)^2$, and $(D x D)^m (x^{n+m}) = \left(\frac{(n+m)!}{n!}\right)^2 x^n$, so $(D x D)^m \mathcal{B}[\tilde{g}] = \mathcal{B}[\tilde{f}]$.
- **$H$ at offset $\beta$:** $g_n = f_n/(n+\beta) \implies \tilde{g}_n = \tilde{f}_n/(n+\beta) \implies (xD + \beta) \tilde{g} = \tilde{f}$ (and identically after Borel transform).
- **$M_x$ at offset $\beta$:** $g_0 = 0, g_{k+1} = f_k \implies \tilde{g}_{k+1} = \frac{\beta + k + 1}{k+1} \tilde{f}_k$. Hence $[x^k] D\tilde{g} = (k+1)\tilde{g}_{k+1} = (k+\beta+1)\tilde{f}_k = [x^k](xD+\beta+1)\tilde{f}$ in EGF, and $[x^k](DxD)\mathcal{B}[\tilde{g}] = (k+1)^2 \frac{\tilde{g}_{k+1}}{(k+1)!} = (k+\beta+1)\frac{\tilde{f}_k}{k!} = [x^k](xD+\beta+1)\mathcal{B}[\tilde{f}]$ in OGF.

### 2.5 Borel Conjugation (Item 5)

With $\mathcal{B}[\sum c_n x^n] = \sum c_n x^n/n!$:
- $\mathcal{B}[M_x f] = \sum f_n x^{n+1}/(n+1)! \implies D \mathcal{B}[M_x f] = \mathcal{B}[f]$.
- $\mathcal{B}[J f] = \sum f_n x^{n+1}/((n+1)(n+1)!) \implies (D x D) \mathcal{B}[J f] = \mathcal{B}[f]$.
- $\mathcal{B}[D f] = \sum (n+1) f_{n+1} x^n/n! = (D x D) \mathcal{B}[f]$.
- $\mathcal{B}[J_q f] = \sum f_n \frac{1-q}{1-q^{n+1}} \frac{x^{n+1}}{(n+1)!} \implies \frac{1}{1-q} D(I - S_q) \mathcal{B}[J_q f] = \mathcal{B}[f]$.
- All 21 OGF and 21 EGF `Fix` branches in `ore_engine.py` were verified directly via `apply_step` in `audit_05_all_fix_branches.py`.

### 2.6 Left Elimination & Worked Example (Item 6)

**Right-divisibility & existence.**
1. **$N = D$:** $P = \sum C_{i,a} S_a D^i$ is right-divisible by $D$ iff $C_{0,a} = 0$ for all $a$. Since $D(C S_a D^i) = C' S_a D^i + a C S_a D^{i+1}$, the set `scales0` of $i=0$ scales never grows under left-multiplication by $D$. Thus the $(m+1) \times |\text{scales0}|$ matrix over $\mathbb{Q}(x, E)$ has a nonzero left nullvector at some $m \le |\text{scales0}|$.
2. **$N = I - c S_q$ ($c = q^w$):** Since $(S_a D^i)(I - c S_q) = S_a D^i - c q^i S_{aq} D^i$, writing $P = \sum C_{i,a} S_a D^i$ and grouping $a = b q^k$ into $q$-orbits gives $P = B(I - c S_q)$ iff $B_k - c q^i B_{k-1} = C_k$ with $B_{k_{\min}-1} = B_{k_{\max}} = 0$. Multiplying by $(c q^i)^{-k}$ and telescoping proves this holds iff $\sum_k (c q^i)^{-k} C_{i, b q^k} = 0$ for every $(i, b)$. Left-multiplying $L$ by $S_q^m$ preserves the finite set `orbits` of $(i, b)$ pairs, guaranteeing a nonzero left nullvector $Q = \sum_{n=0}^M q_n S_q^n$ at some $M \le |\text{orbits}|$. Because $S_q^M(e^{\rho x}) = e^{q^M \rho x}$, this step introduces the refined exponential generator $E_{\text{ref}} = e^{q^M \rho x}$ (`DD_refined_exp`).
3. **$N = x D + \beta$:** By induction on $i$, $(S_a D^{i-1})(xD + \beta) = a x S_a D^i + (i - 1 + \beta) S_a D^{i-1}$, yielding $S_a D^i \equiv \frac{(-1)^i (\beta)_i}{(a x)^i} S_a \pmod{\text{right }(xD+\beta)}$. Since left-multiplying by $D$ preserves the finite set `scales`, a nonzero left nullvector exists at $m \le |\text{scales}|$.
4. **Nontriviality:** The multi-base skew ring $\mathbb{Q}(x)[\{e^{\rho x}\}]\langle D, S_a : a \in \mathbb{Q}_{>0}\rangle$ is a domain: ordering $S_a D^i$ lexicographically by $(i, a)$, the leading term of $(u S_{a_0} D^{i_0})(v S_{b_0} D^{j_0})$ is $b_0^{i_0} u S_{a_0}(v) S_{a_0 b_0} D^{i_0+j_0} \neq 0$ because $\mathbb{Q}(x)[\{e^{\rho x}\}]$ is an integral domain. Hence $Q \neq 0 \land L \neq 0 \implies Q \circ L \neq 0 \implies \tilde{L} \neq 0 \implies \tilde{L} \circ M \neq 0$ (since every $M$ in `apply_step` is nonzero).

**Worked example `Fix(takagi_egf; Jq_1/2)`.** With $E = e^{x/4}$, $L_T = 1 - \frac{1+E^2}{4} S_{1/2}$, $R_T = (1-E^2)^2/x^2$:
- $v_0 = 1 - \frac{1+E^2}{4} = \frac{3-E^2}{4}$, $v_1 = 1 - \frac{1+E}{4} = \frac{3-E}{4}$.
- $Q = (3-E) - (3-E^2) S_{1/2}$ gives $\tilde{L} = (3-E) S_1 + \frac{(E+1)(E^2-3)}{4} S_{1/2}$.
- $M = (1 - \frac{x}{2}) - S_{1/2}$ gives $S_1$-coeff $(3-E)(1 - \frac{x}{2})$ and $S_{1/4}$-coeff $-\frac{(E+1)(E^2-3)}{4}$, exhibiting the factors $(E-3)$ and $(E^2-3)$.
- $Q(R_T) x^2 = (3-E)(1-E^2)^2 - 4(3-E^2)(1-E)^2 = -(E-1)^3(E^2-4E-9)$. Clearing the factor-of-$16$ denominator from the $S_{1/2}$ coefficient of $\tilde{L}\circ M$ (and canonical sign) gives exact primitive integer RHS $16(E-1)^3(E^2-4E-9)$.

### 2.7 Universal Mechanism & Stage 11 Lean Comparison (Item 7)

- **Grammar coverage of all 943 benchmark words:** Parsing all $814 + 129 = 943$ words confirms they use exactly $4$ seeds, $35$ distinct atomic/`Fix` steps ($21$ distinct `Fix` bodies), and $14$ $(\text{op}, \beta)$ pairs with $\beta > 0$ (only `H`, `J`, `J12`, `J13`, `Mx`). Every single step is implemented in `ore_engine.py`, including all steps of the $6$ timed-out words. By induction on word depth using §2.1–2.6, **existence of a nontrivial exact annihilating equation in $\mathbb{Q}[x, e^{\rho x}]\langle D, S_a \rangle$ for all 943 words is proved** (as a paper proof).
- **Comparison with Stage 11 Lean (`DDClosureGeneral.lean`, `DDClosurePowerSeries.lean`):** Stage 11 proves `left_ore` and higher-order closure only for **single-base** $K\langle D, S_q \rangle$ and only for `Fix` under $M_x, J, J^2$. Multi-base $K\langle D, S_{q_1}, S_{q_2} \rangle$, `Fix` under $J_q, J+J_q, H\circ J, J\circ S_a, M_x\circ S_a$, $\Gamma$-gauge collapse, and Borel conjugation are **not** yet formalized in Lean 4.
- **Non-uniqueness caveat:** `PATTERNS.md` L11 says "Every equation in the 943-word open fractal benchmark is generated by exact Ore-algebra pushforward." More precisely, pushforward generates *a* nontrivial exact equation in the annihilating left ideal for every word; distinct Pareto-front equations in the same ideal exist (Pattern 6, 19/78 corpus words).

---

## 3. Code Review of `ore_engine.py` (Item 8)

**Main conclusion:** On the 943-word benchmark, `ore_engine.py` has **no pass-by-luck bugs**. Every elimination step explicitly asserts zero right-division remainder, `common_den` is a nonzero polynomial in $\mathbb{Q}[x]$, and every algebraic rule matches `series_ops.py`.

**Hidden assumptions & edge-case defects (outside the 943-word benchmark):**
1. **Missing $f(0) = 0$ precondition for `H` at $\beta = 0$ (silent wrong output):** `series_ops.op_H` returns `None` when $\beta = 0$ and $f(0) \neq 0$, whereas `ore_engine.predict_equation("H(cantor_egf)")` silently emits a $3$-term order-$1$ equation for a non-existent series.
2. **Hardcoded $q = 1/p$ in `_q_orbit_key` (L394–406):** `assert q == Fraction(1, p)` raises `AssertionError` for non-unit-numerator $q$ such as $q = 2/3$.
3. **Non-negative rate assumption in `ExpRat.to_sympy` / `from_sympy` (L110–127):** If a negative exponential rate ever occurs (e.g., from $S_{-a}$), `to_sympy` produces $E^{-k}$ and `from_sympy` leaves $E$ in `den`, silently corrupting the `ExpRat` representation (`{Fraction(0): 1/E}`).
4. **Unchecked valuation preconditions:** `apply_step` does not verify valuation $\ge 1$ before multiplying by $x^{-1}$ or formal convergence (strict valuation increase) for `Fix`; this is safe on the 943-word benchmark only because the benchmark grammar enforces it externally.
5. **No check for $Q(R) = 0$:** If a left multiplier $Q$ ever annihilated a nonzero $R$, `ore_engine.py` would still produce a valid homogeneous equation ($\tilde{L}\circ M \neq 0$), so this is not a soundness bug, only a caveat on homogeneity preservation.
6. **Performance bottleneck (not soundness):** `sp.Matrix(rows).T.nullspace()` over $\mathbb{Q}(x, E)$ causes the 210s timeouts on the 6 deep double-Fix words due to rational-function expression swell.

---

## 4. Audit Scripts

All scripts are in `/workspace/research/coefficient-patterns/audit/` and run cleanly (exit code 0) with `/workspace/research/operator-map-stage6/.venv6h/bin/python`:
- `audit_01_seeds_and_commutation.py` — Seed derivations (Cantor EGF, Takagi EGF, removable singularity at $x=0$) and Ore commutation / `OreOp.compose` checks.
- `audit_02_pushforward_gauge_borel.py` — Right-composition, Gamma-gauge collapse (symbolic + `series_ops.py` exact fractions), OGF Borel conjugation, and `J2(J2(cantor_ogf))` worked example.
- `audit_03_elimination_and_examples.py` — $q$-orbit telescoping criterion, `Fix(takagi_egf; Jq_1/2)` worked example, Takagi Pattern 4 regimes, and homogeneity counterexample.
- `audit_04_grammar_and_code_review.py` — Complete 943-word benchmark grammar scan, `beta > 0` `Mx`/`H` tests, and adversarial edge-case tests on `ore_engine.py`.
- `audit_05_all_fix_branches.py` — Direct `apply_step` symbolic verification of all 21 EGF and all 21 OGF `Fix` branches.
