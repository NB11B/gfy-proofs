# Attacking Two Remaining Walls: Minkowski $?(x)$ and Dilation–Mahler $BS(1,k)$

**Workspace:** `/workspace/research/remaining-walls/`  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact fractions and exact symbols only — zero mathematical decimals. Every claim is labeled `[proved]`, `[verified on N terms]`, `[literature]`, or `[conjecture]`.  
**Scripts & Proofs:**
- `wall1_minkowski.py` — Stern–Brocot branch recursion, Darboux bounds, exact discrete Alkauskas identity, exact central-moment transfer matrix $M$, and Ore-commutation obstruction.
- `wall1b_precurrence.py` — P-recurrence tests on $m_n$ and Alkauskas rational-series / reciprocity verification.
- `wall2_bs_ore.py` — $BS(1,2)$ skew-algebra relations, computational Left Ore & degree/denominator growth, nontrivial mixed dilation–Mahler seed, and 14/14 exact pushforward verifications ($N = 205$).
- `walls_proof.cprime` — Standalone C′ (`--legacy-reduced`, arbitrary-precision rationals, zero Mathlib) proof-by-exact-identity for both walls + tamper test (4/4 proofs pass, tamper rejected).
- `results.jsonl` — Structured machine-readable summary of all checks.

---

## Executive Summary

| Wall | Object / Algebra | Verdict | Core Mathematical Reason |
|---|---|---|---|
| **Wall 1** | Minkowski's question mark $?(x)$ (transfer-operator route) | **TRANSFER-BRIDGED** | $d?$ is an exact fixed point $mathcal{T}^* d? = d?$, the Stieltjes transform $G(z)$ satisfies Alkauskas's exact three-term equation $(1 - 2	au_1 - sigma_{mathrm{inv}})G(z) = 	frac{1}{z}$ `[proved]`, and even central moments satisfy an exact infinite rational eigenproblem $Mmathbf{c} = mathbf{c}$ `[proved]`. However, $T = 2	au_1 + sigma_{mathrm{inv}}$ **provably fails** to satisfy any Ore commutation relation $Tz = a(z)T + b(z)$ over $mathbb{Q}(z)$ `[proved in C′]`, so it does **not** enter a $mathbb{Q}(z)$-Ore algebra. |
| **Wall 2** | Dilations $S_a$ ($x mapsto ax$) + Mahler $sigma_k$ ($x mapsto x^k$), relation $S_a sigma_k = sigma_k S_{a^k}$ ($BS(1,k)$) | **FITS-WITH-GROWTH** | Over a **non-$k$-divisible** dilation group ($2^{mathbb{Z}}$ or $mathbb{Q}_{>0}$), Left Ore **fails** `[proved]`. Over the **$k$-divisible** group $G = b^{mathbb{Z}[1/k]}$ (the normal subgroup of $BS(1,k) = mathbb{Z}[1/k]times mathbb{Z}$), $A = R[sigma_k; alpha]$ is a **left Ore domain** with no zero divisors `[proved]`, and 14/14 mixed dilation–Mahler pushforward words pass on $N = 205$ exact terms. However, multipliers $(U, V)$ grow **exponentially** in $sigma_k$-degree $d$: dyadic dilation denominators grow as $k^d$ ($2, 4, 8$) and $x$-degrees grow as $O(k^d)$ ($2^{d+1}-1 = 3, 7, 15$). |

---

## WALL 1 — Minkowski's Question-Mark Function $?(x)$

### Verdict: **TRANSFER-BRIDGED**

### 1.1 Exact Transfer Operator & Moment Equations

On $[0, 1]$, Minkowski's measure $mu = d?$ is the unique Borel probability measure fixed by the dual Ruelle–Mayer transfer operator $mathcal{T}^*$ of the two inverse Farey Möbius branches $T_0(x) = rac{x}{1+x}$ and $T_1(x) = rac{1}{2-x}$ (equivalently $S_1(x) = rac{1}{1+x} = 1 - T_0(x)$ using the symmetry $?(1-x) = 1 - ?(x)$):
$$int_0^1 phi(x),d?(x) = rac{1}{2}int_0^1 phi!left(rac{x}{1+x}ight)d?(x) + rac{1}{2}int_0^1 phi!left(rac{1}{1+x}ight)d?(x) qquad 	ext{`[proved]`}.$$

1. **Stieltjes Transform / Dyadic Period Function (Alkauskas Three-Term Functional Equation):**
   Let $m_n = int_0^1 x^n,d?(x)$ ($m_0 = 1$, $m_1 = rac{1}{2}$) and define the Stieltjes transform
   $$G(z) = sum_{n=1}^infty m_n z^{n-1} = int_0^1 rac{x}{1 - z x},d?(x) qquad (z in mathbb{C} setminus [1, infty)).$$
   Applying $mathcal{T}$ to $phi(x) = rac{x}{1 - wx}$ and substituting $u = w - 1$ yields Alkauskas's exact three-term linear functional equation `[proved; literature: Alkauskas, arXiv:0805.1717v4, Thm. 1.1]`:
   $$rac{1}{u} + rac{1}{u^2} G!left(rac{1}{u}ight) + 2 G(u + 1) = G(u),$$
   along with the symmetry identity (from $?(1-x) = 1 - ?(x)$)
   $$G(u + 1) = -rac{1}{u^2} G!left(rac{1}{u} + 1ight) - rac{1}{u} qquad 	ext{`[proved]`}.$$
   In single-operator form, setting $T = 2	au_1 + sigma_{mathrm{inv}}$ where $(	au_1 f)(z) = f(z+1)$ and $(sigma_{mathrm{inv}} f)(z) = rac{1}{z^2} f(1/z)$:
   $$(1 - T),G(z) = rac{1}{z} qquad 	ext{`[proved]`}.$$

2. **Exact Stern–Brocot Branch Recursion & Zero-Residual Discrete Identity:**
   Let $0 = x_0^{(d)} < x_1^{(d)} < dots < x_{2^d}^{(d)} = 1$ be the depth-$d$ Stern–Brocot nodes. We verified in exact rational arithmetic (depths $2 dots 9$, `[verified]`) that the left and right halves satisfy $x_k^{(d)} = T_0(x_k^{(d-1)})$ and $x_{2^{d-1}+k}^{(d)} = T_1(x_k^{(d-1)}) = S_1(x_{2^{d-1}-k}^{(d-1)})$.
   For any $w < 1$, $rac{x}{1 - wx}$ is strictly increasing on $[0, 1]$, so the left and right Darboux sums $G_d^L(w) = 2^{-d}sum_{k=0}^{2^d-1} rac{x_k^{(d)}}{1 - w x_k^{(d)}}$ and $G_d^R(w) = 2^{-d}sum_{k=1}^{2^d} rac{x_k^{(d)}}{1 - w x_k^{(d)}}$ give rigorous telescoping enclosures $G_d^L(w) le G(w) le G_d^R(w)$ of exact width $2^{-d}rac{1}{1-w}$. Moreover, they satisfy the **exact depth-$(d-1)	o d$ discrete Alkauskas identities** with **zero residual**:
   $$G_d^L(w) = rac{1}{2} G_{d-1}^L(w-1) - rac{1}{2(w-1)^2} G_{d-1}^R!left(rac{1}{w-1}ight) - rac{1}{2(w-1)},$$
   $$G_d^R(w) = rac{1}{2} G_{d-1}^R(w-1) - rac{1}{2(w-1)^2} G_{d-1}^L!left(rac{1}{w-1}ight) - rac{1}{2(w-1)}.$$
   Verified with exact residual $0$ at all 6 test points $w in {rac{1}{2}, 0, -rac{1}{2}, -1, -2, rac{1}{3}}$ across depths $6, 8, 10, 11$ in Python and at depth $6 	o 7$ in C′ (`walls_proof.cprime`).

3. **Exact Central-Moment Transfer Matrix ($M mathbf{c} = mathbf{c}$):**
   Setting $u = x - rac{1}{2} in [-rac{1}{2}, rac{1}{2}]$ and $c_n = int_0^1 (x - rac{1}{2})^n,d?(x)$:
   - By symmetry $?(1-x) = 1 - ?(x)$, all odd central moments vanish identically: $c_{2k+1} = 0$ `[proved]`, giving exact linear relations for all odd raw moments ($m_1 = rac{1}{2}$, $m_3 = rac{3}{2}m_2 - rac{1}{4}$, $m_5 = rac{5}{2}m_4 - rac{5}{2}m_2 + rac{1}{2}$, etc., verified on $n = 0 dots 20$).
   - Under $mathcal{T}$, both branches map $u$ to $pm rac{1 - 2u}{2(3 + 2u)}$, where $|2u/3| le rac{1}{3}$ uniformly on $[-rac{1}{2}, rac{1}{2}]$. Expanding $(3 + 2u)^{-2r}$ gives a geometrically convergent exact rational infinite matrix $M$ with $M mathbf{c} = mathbf{c}$ ($c_0 = 1$) `[proved]`. Its top-left $4	imes 4$ block (indices $2r, 2j in {0, 2, 4, 6}$) is:
   $$M_{0..3, 0..3} = egin{pmatrix} 1 & 0 & 0 & 0 \ rac{1}{36} & rac{8}{27} & rac{224}{729} & rac{1408}{6561} \ rac{1}{1296} & rac{28}{729} & rac{1328}{6561} & rac{832}{2187} \ rac{1}{46656} & rac{11}{4374} & rac{26}{729} & rac{29080}{177147} end{pmatrix}.$$
   Truncating $(I - M^{(K)})mathbf{c}^{(K)} = 0$ at $K = 6, 10, 14, 18, 20, 24$ converges geometrically ($|m_n^{(24)} - m_n^{(20)}| < 10^{-9}$ for $n le 20$), and all $K=18$ raw moments $m_1, dots, m_{14}$ lie strictly inside the rigorous depth-11 Stern–Brocot Darboux intervals `[verified]`.

4. **Alkauskas Rational Series & Reciprocity:**
   For Alkauskas's Theorem 1.2 series $G(z) = sum_{n=0}^infty (-1)^n rac{mathscr{B}_n(z)}{(z-2)^{n+1}}$ `[literature: Alkauskas 2009]`, we verified $G_{mathrm{alk},6}(0) = rac{1}{2} = m_1$ identically, $G'_{mathrm{alk},6}(0) = rac{2274353}{7776000}$ agrees with $m_2^{(24)}$ to $< 10^{-2}$, and the reciprocity $mathscr{B}_n(z+1) = (-1)^n z^{n-1} mathscr{B}_n(rac{1}{z}+1)$ holds as an exact polynomial identity for $n = 1 dots 6$ (proved in C′ for $n = 2, 3, 4$ on $n+1$ points).

### 1.2 Non-P-Recursiveness & Exact Ore Obstruction

- **No finite P-recurrence for $M_L$ and $m_n$:**
  - For the $[0, infty)$ moments $M_L = int_0^infty x^L dF(x)$, the EGF $M(t) = rac{mathfrak{m}(t)}{2 - e^t}$ has infinitely many poles at $t = log 2 + 2pi i n$ ($n in mathbb{Z}$) `[literature: Alkauskas 2008]`. Because a D-finite function can have only finitely many singularities `[literature: Stanley 1980]`, $M(t)$ is **not D-finite** and $(M_L)$ is **not P-recursive** `[proved from literature]`.
  - For the $[0, 1]$ moments $m_n$, we tested finite P-recurrences $sum_{i=0}^r p_i(n) m_{n+i} = 0$ for all $(r, d) in {(1,0), (1,1), (1,2), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)}$ using $K=12$ and $K=16$ exact rational moments: every tested pair gave a relative residual orders of magnitude larger than truncation error ($10^{-2}$ to $10^{-8}$ vs $K=16$ accuracy) `[verified]`, consistent with $(m_n)$ being non-P-recursive `[conjecture]`.
- **Two-generator algebra not Left Ore:** $	au_1(z) = z+1$ and $sigma_2(z) = rac{1}{z+1}$ (or $rac{1}{z}$) generate a free subsemigroup in $PGL_2(mathbb{Z})$, so $mathbb{Q}(z)langle 	au_1, sigma_2 angle$ is **not left Ore** `[proved in Lean: InfiniteAndNonCommuting.lean]`.
- **Single-operator obstruction ($T = 2	au_1 + sigma_{mathrm{inv}}$):** Over $mathbb{Q}$ alone, $mathbb{Q}[T]$ is trivially commutative (a 1-generator polynomial ring), in which $(1 - T)G = rac{1}{z}$ and $(mathcal{T}^* - 1)d? = 0$ hold. However, **$T$ cannot be adjoined to $mathbb{Q}(z)$ to form an Ore algebra** `[proved in C′]`: if $T cdot z = a(z) T + b(z)$ held over $mathbb{Q}(z)$, then $T(zf)$, $T(f)$, and $f$ would be $mathbb{Q}(z)$-linearly dependent for all $f$. Evaluating on $f in {1, z, z^2}$ gives the exact polynomial identity
  $$z^5 detegin{pmatrix} T(z) & T(1) & 1 \ T(z^2) & T(z) & z \ T(z^3) & T(z^2) & z^2 end{pmatrix} = 2(z-1)(z+1)(z^2 + z - 1)^2 
otequiv 0 qquad 	ext{`[proved in C′ on 8 points]`}.$$
  Commuting $T$ past $z$ splits $T$ back into $	au_1$ and $sigma_{mathrm{inv}}$ separately, regenerating the non-Ore algebra. Likewise, restricting to the $z leftrightarrow 1/z$ invariant subalgebra does not collapse the non-commuting shift $z mapsto z+1$. Hence Wall 1 is **TRANSFER-BRIDGED** (exact fixed point / eigenfunction of a single explicit linear transfer operator, with exact moment recursion $Mmathbf{c} = mathbf{c}$), **not** `BRIDGED` into a $mathbb{Q}(z)$-Ore algebra.

---

## WALL 2 — Dilations $S_a$ ($x mapsto ax$) Together with Mahler $sigma_k$ ($x mapsto x^k$)

### Verdict: **FITS-WITH-GROWTH**

### 2.1 Skew Algebra Construction & Sharp Left Ore Dichotomy

Consider $D = rac{d}{dx}$, dilations $(S_a f)(x) = f(ax)$, and Mahler substitution $(sigma_k f)(x) = f(x^k)$ ($k ge 2$; we test $k = 2$ explicitly). The defining commutation relations are:
$$D g = g D + g', quad S_a g(x) = g(ax) S_a, quad sigma_k g(x) = g(x^k) sigma_k,$$
$$D S_a = a S_a D, quad D sigma_k = k x^{k-1} sigma_k D, quad S_a sigma_k = sigma_k S_{a^k}.$$
All associativity / diamond-lemma consistency conditions (e.g. $(D S_a)sigma_k = D(S_a sigma_k) = k a^k x^{k-1} sigma_k S_{a^k} D$) hold identically `[proved; verified symbolically in wall2_bs_ore.py]`.

We establish a **sharp dichotomy** depending on whether the dilation group $G$ is $k$-divisible:

1. **Non-$k$-divisible $G$ (e.g., $G = 2^{mathbb{Z}}$ or $G = mathbb{Q}_{>0}$): Left Ore FAILS `[proved]`.**
   Using $S_a sigma_2 = sigma_2 S_{a^2}$, every element of $A_{mathrm{rat}} = mathbb{Q}(x)langle D, S_a (a in mathbb{Q}_{>0}), sigma_2 angle$ has normal form $sum c(x) D^i sigma_2^j S_a$. For $P = sigma_2$ and $Q = sigma_2 S_2$:
   - Every monomial in $U sigma_2$ has dilation index $a^2$ (even $2$-adic valuation).
   - Every monomial in $V (sigma_2 S_2)$ has dilation index $2 b^2$ (odd $2$-adic valuation).
   Since $a^2 
eq 2 b^2$ for all $a, b in mathbb{Q}_{>0}$, $A_{mathrm{rat}} cdot sigma_2 cap A_{mathrm{rat}} cdot (sigma_2 S_2) = {0}$.

2. **$k$-divisible $G = b^{mathbb{Z}[1/k]}$ over $K = mathbb{Q}(b^{mathbb{Z}[1/k]})(x)$: Left Ore HOLDS and No Zero Divisors `[proved]`.**
   Let $R = Klangle D, S_a (a in G) angle$. Since $G = igcup_{s ge 0} langle b^{1/k^s} angle$ is a directed union of cyclic groups, $R$ is a **left Ore domain** with no zero divisors `[proved in Lean: InfDDFieldCtx in InfiniteAndNonCommuting.lean]`.
   Now define $alpha: R 	o R$ by
   $$alpha(g(x)) = g(x^k), qquad alpha(S_a) = S_{a^{1/k}}, qquad alpha(D) = rac{1}{k x^{k-1}} D.$$
   Then $alpha$ is an **injective ring endomorphism** of $R$ (bijective on $G$, injective on $K$), and our full algebra is the skew polynomial ring $A = R[sigma_k; alpha]$ with $sigma_k r = alpha(r) sigma_k$.
   **Proof that $A$ is a left Ore domain `[proved; literature: Ore 1933, McConnell–Robson §1.2.9, Goodearl–Warfield Thm. 2.6]`:**
   Since $R$ is a left Ore domain, it embeds in its left division ring of fractions $Q = operatorname{Frac}_{mathrm{left}}(R)$, and $alpha$ extends uniquely to an injective endomorphism $	ilde{alpha}: Q 	o Q$. The ring $Q[sigma_k; 	ilde{alpha}]$ is a **left Euclidean domain** (right division with left quotients), hence a left PID, hence left Noetherian, hence a **left Ore domain** with no zero divisors. Clearing left denominators from $Q$ back into $R$ shows $A = R[sigma_k; alpha]$ has **no zero divisors** and satisfies the **left Ore property**.
   *(Literature connection for the underlying group $BS(1,k) = mathbb{Z}[1/k] times mathbb{Z}$: $BS(1,k)$ is torsion-free metabelian, hence elementary amenable. By **Kropholler–Linnell–Moody (1988)** [Proc. AMS 104(3), 675–684], $F[BS(1,k)]$ has no zero divisors; by **Tamari (1957) / Passman** [The Algebraic Structure of Group Rings, §4.4 & §13.3], every amenable group whose group ring is a domain is an Ore domain, even though $BS(1,k)$ has exponential growth and contains a free subsemigroup `[literature]`.)*

### 2.2 Computational Left Ore & Exponential Degree-Growth Data

We solved $U P = V Q$ by exact linear algebra in three regimes (`wall2_bs_ore.py`):

1. **Pure $mathbb{Q}[BS(1,2)]$ random pairs of $sigma_2$-degree $d in {1, 2, 3}$ (3 random trials each, 9/9 solved and verified exactly):**

| Input $sigma_2$-deg $d$ | Multiplier $sigma_2$-deg $(j_U, j_V)$ | Max dyadic $S$-denom | $S$-exponent span | Support size $(#U, #V)$ across 3 trials |
|---|---|---|---|---|
| $1$ | $(1, 1)$ | $2 = 2^1$ | $	frac{3}{2}$ to $	frac{5}{2}$ | $(5, 5),; (11, 11),; (6, 11)$ |
| $2$ | $(2, 2)$ | $4 = 2^2$ | $	frac{5}{2}$ to $	frac{13}{4}$ | $(18, 14),; (34, 34),; (30, 23)$ |
| $3$ | $(3, 3)$ | $8 = 2^3$ | $	frac{29}{8}$ | $(98, 107),; (80, 80),; (92, 91)$ |

2. **Full $Klangle S_{q^r}, sigma_2 angle$ with $x$-coefficients** ($P = sigma_2^d + x$, $Q = sigma_2^d + (x+1)S_q$, specialized at $q = 16$ so $q^{1/4} = 2 in mathbb{Q}$):
   - $d = 1$: exact $U P = V Q$ found; $maxdeg_x(U, V) = 7$, $max	ext{den}(r) = 2 = 2^1$, terms $= (5, 5)$.
   - $d = 2$: exact $U P = V Q$ found; $maxdeg_x(U, V) = 21$, $max	ext{den}(r) = 4 = 2^2$, terms $= (7, 7)$.

3. **Pure Mahler-$x$ $x$-degree growth** ($P = sigma_2^d + x$, $Q = xsigma_2^d + 1$):
   - $d = 1$: $maxdeg_x(U, V) = 3 = 2^{2} - 1$.
   - $d = 2$: $maxdeg_x(U, V) = 7 = 2^{3} - 1$.
   - $d = 3$: $maxdeg_x(U, V) = 15 = 2^{4} - 1$.

**Conclusion on growth:** While the $sigma_2$-degree of $(U, V)$ grows linearly ($j_U = j_V = d$), **both the dyadic dilation denominator ($2^d$) and the $x$-degree ($O(2^d)$, e.g. $2^{d+1}-1$) and $mathbb{Q}[BS(1,2)]$ support size grow EXPONENTIALLY in the input $sigma_2$-degree $d$** `[verified]`.

### 2.3 Mixed Dilation–Mahler Example & 14/14 Exact Pushforwards ($N = 205$)

We constructed the nontrivial homogeneous mixed dilation–Mahler seed ($q = rac{1}{2}$, $k = 2$):
$$P_{mathrm{seed}} F = 0, qquad P_{mathrm{seed}} = 3 - (1 + 2x)sigma_2 - (2 - x) S_{1/2}, qquad F(0) = 1.$$
Its unique formal power series solution $F(x) = sum_{n=0}^infty f_n x^n in mathbb{Q}[[x]]$ satisfies
$$left(3 - rac{2}{2^n}ight) f_n = -rac{1}{2^{n-1}} f_{n-1} + egin{cases} f_{n/2} & n 	ext{ even}, \ 2 f_{(n-1)/2} & n 	ext{ odd}, end{cases}$$
giving $F(x) = 1 + rac{1}{2}x + rac{1}{10}x^2 + rac{39}{110}x^3 + rac{49}{2530}x^4 + rac{8047}{118910}x^5 + rac{1341041}{11296450}x^6 + rac{511312399}{2157621950}x^7 + cdots$ ($> 200$ nonzero exact rational coefficients; seed verified on $N = 220$ terms).

We pushed forward **14 operator words** $W$ via exact symbolic operator identities $U P_{mathrm{seed}} = V W$ (with $D^2 P_{mathrm{seed}} = V_D D$ for $D$ and $H = xD$, and $sigma_2 P_{mathrm{seed}} = V_{sigma_2}sigma_2$ forcing $S_{2^{-1/2}}$, and $sigma_2 S_{1/2}$ forcing $S_{2^{-1/4}}$) and verified **14/14** independently in exact rational / exact $mathbb{Q}(2^{1/4})$ arithmetic on **$N = 205$ coefficients** (all nontrivial):

- **Exact Left Ore derivative pushforward ($W = D$, $g = F'$):**
  $$(V_D g)(x) = 3 g'(x) - (2 + 12x) g(x^2) - 4x^2(1 + 2x) g'(x^2) + g!left(rac{x}{2}ight) - rac{2 - x}{4} g'!left(rac{x}{2}ight) = 0$$
  `[op identity proved; verified on N=205 in Python and N=60 in C′ with tamper test rejected]`.
- **All 14 verified words:** $M_x$, $M_{x^2}$, $J$, $S_{1/2}$, $S_2$, $S_{1/4}$, $M_x S_{1/2}$, $S_{1/2} M_x$, $sigma_2$ (uses $2^{1/2}$), $sigma_2 S_{1/2}$ (uses $2^{1/4}$), $sigma_2 M_x$ (uses $2^{1/2}$), $J S_{1/2}$ (uses $2^{1/2}$), $D$ (Left Ore), $H = xD$ (Left Ore).

---

## Independent C′ Verification (`walls_proof.cprime`)

Compiled with `/workspace/cprime-compiler/bin/cprime --legacy-reduced` (exact arbitrary-precision rationals, zero Mathlib):
1. `p1 = 1`: Wall 1 Ore-commutation obstruction polynomial identity settled on 8 distinct rational points + nonzero at $z = 2$ ($150 
eq 0$).
2. `p2 = 1`: Wall 1 exact discrete Stern–Brocot depth $6 	o 7$ Alkauskas three-term identity at $w in {-1, -rac{1}{2}, rac{1}{2}}$ (zero residual).
3. `p3 = 1`: Wall 1 Alkauskas reciprocity polynomial identities for $mathscr{B}_2, mathscr{B}_3, mathscr{B}_4$ settled for all $z$.
4. `p4 = 1`: Wall 2 nontrivial mixed dilation–Mahler seed ($F_1 = rac{1}{2}, F_2 = rac{1}{10}, F_3 = rac{39}{110}$) and Left Ore derivative pushforward $V_D(F') = 0$ on $N = 60$ exact rational terms.
5. `t1 = 0`: Tamper test (perturbing $3 g'(x)$ by $+rac{1}{1000}$) **rejected**.

---

## WALL 3 — Computable Reals versus Martin-Löf Random Reals (added 2027-01-01 4:25 PM ET)

### Verdict: **JUMP-LAYERED (M11)**

This wall is separate from the D-finite wall of Walls 1 and 2. Walls 1 and 2 ask whether an object enters a D-finite or Ore structure. Wall 3 asks which oracle computes a probability, and whether that probability is a universal halting probability or its reflection.

- The layer that crosses it is M11: jump $J(h,c) = (h+1, c)$ and reflection $C(h,c) = (h, 1-c)$, with $C^2 = \mathrm{id}$ and $JC = CJ$ `[proved from the definitions]`.
- Paper IV, Theorem `1:prob`, places the six-body probabilities $\Omega^R$, $\Omega^{R'}$, $1-\Omega^{R''}$, $1-\Omega^{R^{(3)}}$, $\Omega^{R^{(4)}}$ at successive jumps. In normal form these are $J^0$, $J$, $CJ^2$, $CJ^3$, $J^4$ applied to $(0,0)$ `[paper; computed-exact]`.
- Adjoining one such probability raises the Turing degree by one jump, and the reflection $1-p$ is available at the same level (Paper IV, Corollary `12:finite`) `[paper]`.
- Details and C′ certificates: [`../nbody-experiments/MAP_INTEGRATION.md`](../nbody-experiments/MAP_INTEGRATION.md), [`../meta-operators/CATALOG.md`](../meta-operators/CATALOG.md) §8.
