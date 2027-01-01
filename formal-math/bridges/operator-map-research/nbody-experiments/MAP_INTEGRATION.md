# Mapping the Six-Body Results into the Operator Map

**Workspace:** `/workspace/research/nbody-experiments/`
**Date:** 2027-01-01 4:25 PM ET
**Notation rule:** Exact fractions and symbolic forms only — zero mathematical decimals. Every claim is labeled `[proved]`, `[paper]`, `[literature]`, `[computed-exact]`, or `[interpretation]`.
**Sources:** Paper I, *Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape*; Paper IV, *Universal computation and algorithmic randomness in Newtonian gravity* (openai/math, commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`). Neither is peer reviewed.
**Companion files:** `map/flux_regions.py`, `map/ladder_JC.py`, `map/proofs/flux_regions.cprime`, `map/proofs/ladder_JC.cprime`, `map/proofs/tampered/`.

This note does not score predictions. It records the structure that the earlier experiments exposed, and places that structure in the operator map. The earlier scores stay in `EXPERIMENTS.md` and are not revised here.

---

## 1. Exit status of the C′ checks

`halt(code)` is a C′ builtin. The commutator checker already uses it: `if (errs != 0) { ratio z = halt(1); } ratio z0 = halt(0);`. The same ending was added wherever a checker printed a failed result and still exited 0.

| Program | Before | After, clean run | After, failure |
|---|---|---|---|
| `proofs/nbody_checks.cprime` | printed `1 1 1 1 1 1 1`, exit 0 | `1 1 1 1 1 1 1`, exit 0 | — |
| `proofs/tampered/T1_decoder` … `T7_ladder` (7 copies) | each printed one 0, exit 0 | — | each prints one 0 and exits 1 |
| `transfer-layer/transfer_proofs.cprime` | `1 1 1 1 1 0 0`, exit 0 | same output, exit 0 | forced `p5 = 0`: exit 1; forced tamper control `t1 = 1`: exit 1 |
| `remaining-walls/walls_proof.cprime` | `1 1 1 1 0`, exit 0 | same output, exit 0 | forced `p3 = 0`: exit 1; forced tamper control `t1 = 1`: exit 1 |
| `/workspace/cprime-compiler/hypergeom_proofs.cprime` | checks printed, exit 0 | exit 0 | — |
| `/workspace/cprime-compiler/hypergeom_tampered.cprime` | checks printed 0, exit 0 | — | exit 1 |

Already correct, left unchanged: `m1m2-commutator/check_commutator_identities.cprime`, `meta-operators/check_meta_identities.cprime`, `formal-completion/check_modular_identities.cprime`, `formal-completion/check_rhs_nonvanishing.cprime`, `/workspace/cprime-compiler/proofs/check_modular.cprime`, `/workspace/cprime-compiler/proofs/check_certs.cprime`. Each clean run exits 0, except that the two compiler checkers exit 2 when called with no input file, which is their usage error, not a passed check. `check_modular` exits 0 on `modular_odes.txt` (9/9) and on `heun_l5_l7.txt` (12/12).

The hypergeometric pair uses retained operations, so it does not compile with `--legacy-reduced`. It was rebuilt with the default `bin/cprime`. Every other program above was rebuilt with `--legacy-reduced`.

For `transfer_proofs` and `walls_proof`, the last printed values are internal tamper controls whose expected value is 0. The new exit test requires those controls to stay 0 and every proof result to be 1. The forced-failure copies are in `exit-fix/tamper-tests/`. Originals are in `exit-fix/originals/`.

`[computed-exact]`

---

## 2. Flux relation

### 2.1 The relation

Paper I, eq. (3:capacity), gives the sectional transfer flux, up to constants,

$$
V^{-f} L^{k_d}, \qquad q = \frac{d(d-1)}{2}, \qquad f = d(N-1) - 1 - q, \qquad k_d = d(N-4) - q + 1,
$$

with $L = r V^2$. On the schedules $L = V^p$ the paper assumes $p = 2 + \rho > 2$. The diameter of the $n$th flight is comparable to $V_n^{p-2}$ and its duration to $V_n^{p-3}$. The growth power is

$$
\gamma = \frac{p-2}{|p-3|}.
$$

For $p > 3$ the preceding flight times dominate, and the motion is superhyperbolic. For $p < 3$ the subsequent flight times dominate, they are summable, and the motion is explosive. At $p = 3$ the durations stay of constant order. The construction needs a strictly positive flux exponent $k_d - f/p$. `[paper: Paper I, §3, eq. (3:capacity) and the paragraph "Reading the powers from the flux"]`

### 2.2 Closed forms

| | $d = 2$ | $d = 3$ |
|---|---|---|
| $q$ | $1$ | $3$ |
| $f$ | $2(N-2)$ | $3N - 7$ |
| $k_d$ | $2(N-4)$ | $3N - 14$ |
| $p_* = f/k_d$ | $\dfrac{N-2}{N-4}$ | $\dfrac{3N-7}{3N-14}$ |
| $p_* - 3$ | $-\dfrac{2(N-5)}{N-4}$ | $-\dfrac{6N-35}{3N-14}$ |
| explosive endpoint $(p_*-2)/(3-p_*)$, where $2 \le p_* < 3$ | $-\dfrac{N-6}{2(N-5)}$ | $-\dfrac{3(N-7)}{6N-35}$ |
| superhyperbolic endpoint $(p_*-2)/(p_*-3)$, where $p_* > 3$ | $\dfrac{N-6}{2(N-5)}$ | $\dfrac{3(N-7)}{6N-35}$ |

`[computed-exact: map/flux_regions.py; finite instances in C′ F1, F2, F4, F5]`

Since $L = V^p$, the flux scales as $V^{p k_d - f}$. When $k_d > 0$ it grows exactly when $p > p_*$. When $k_d \le 0$ no schedule $p > 2$ makes it grow. `[proved: elementary from the exponent, given $k_d > 0$]`

### 2.3 Exact regions

Let $k_d > 0$, which holds for $N \ge 5$ in both dimensions and fails for $N \le 4$ ($k_d \le 0$).

- **Flux does not decay, explosive side (summable flight times):**
  $$
k_d > 0 \quad\text{and}\quad \max(2,\, p_*) < p < 3.
  $$
  This interval is nonempty exactly when $p_* < 3$. The resulting powers are
  $$
  \gamma \in \left( \frac{\max(2,p_*) - 2}{3 - \max(2,p_*)},\; \infty \right)
  \quad\text{when } p_* < 3,
  $$
  and the interval is empty when $p_* \ge 3$.
- **Flux does not decay, superhyperbolic side:**
  $$
k_d > 0 \quad\text{and}\quad p > \max(3,\, p_*).
  $$
  The resulting powers are
  $$
  \gamma \in \left( 1,\; \frac{\max(3,p_*) - 2}{\max(3,p_*) - 3} \right)
  $$
  when $p_* > 3$, and $\gamma \in (1, \infty)$ when $p_* \le 3$. As $p \to \infty$, $\gamma \to 1$.

The lower bound $\max(2, p_*)$ is the missing hypothesis from the earlier flux check. Without $p > 2$, a threshold $p_* < 2$ would admit schedules that the paper does not use. With it, the lower end of the explosive window is $2$ whenever $p_* \le 2$, and the explosive powers then fill $(0, \infty)$. `[interpretation: this is the structure behind the earlier mismatch, not a new score]`

### 2.4 The $5 \to 6$ boundary

$p_* < 3$ is the condition that the explosive window is nonempty.

- **$d = 2$:** $p_* - 3 = -2(N-5)/(N-4)$. So $p_* = 3$ at $N = 5$, and $p_* < 3$ for every $N \ge 6$.
- **$d = 3$:** $p_* - 3 = -(6N-35)/(3N-14)$. So $p_* > 3$ at $N = 5$ (value $8$), and $p_* < 3$ for every $N \ge 6$ (value $11/4$ at $N = 6$). The rational $35/6$ lies strictly between $5$ and $6$, so the sign change of $6N - 35$ happens between five and six bodies.

In both dimensions the explosive window opens at $N = 6$. `[computed-exact]`

| $N$ | $d$ | $k_d$ | $p_*$ | explosive $p$ | explosive $\gamma$ | superhyperbolic $p$ | superhyperbolic $\gamma$ |
|---|---|---|---|---|---|---|---|
| $2$–$4$ | $2,3$ | $\le 0$ | — | empty | empty | empty | empty |
| $5$ | $2$ | $2$ | $3$ | empty | empty | $p > 3$ | $(1, \infty)$ |
| $5$ | $3$ | $1$ | $8$ | empty | empty | $p > 8$ | $(1, 6/5)$ |
| $6$ | $2$ | $4$ | $2$ | $2 < p < 3$ | $(0, \infty)$ | $p > 3$ | $(1, \infty)$ |
| $6$ | $3$ | $4$ | $11/4$ | $11/4 < p < 3$ | $(3, \infty)$ | $p > 3$ | $(1, \infty)$ |
| $7$ | $2$ | $6$ | $5/3$ | $2 < p < 3$ | $(0, \infty)$ | $p > 3$ | $(1, \infty)$ |
| $7$ | $3$ | $7$ | $2$ | $2 < p < 3$ | $(0, \infty)$ | $p > 3$ | $(1, \infty)$ |
| $\ge 8$ | $2,3$ | $> 0$ | $< 2$ | $2 < p < 3$ | $(0, \infty)$ | $p > 3$ | $(1, \infty)$ |

### 2.5 Tie to Table 1

Paper I, Table `1:table`, lists closed support ranges:

| Bodies | Dimension | Superhyperbolic $A_s$ | Explosive $A_e$ |
|---|---|---|---|
| $2$–$4$ | $2,3$ | $\varnothing$ | $\varnothing$ |
| $5$ | $2$ | $[1, \infty]$ | $\varnothing$ |
| $5$ | $3$ | $[1, 6/5]$ | $\varnothing$ |
| $6$ | $2$ | $[1, \infty]$ | $[0, \infty]$ |
| $6$ | $3$ | $[1, \infty]$ | $[3, \infty]$ |
| $\ge 7$ | $2,3$ | $[1, \infty]$ | $[0, \infty]$ |

`[paper: Paper I, Table 1:table]`

The open ranges computed in §2.4 are the interiors of these entries. The endpoints $1$, $6/5$, $0$, $3$ and $\infty$ are the limiting values of $\gamma$ at the excluded ends of the schedule interval, and Table 1 includes them. Paper IV, Table `1:ranges`, lists the same interiors as open intervals, which is the form the flux windows produce directly. `[paper: Paper IV, Table 1:ranges]`

Paper I states the same thresholds in words after Fig. `3:fig`: for five bodies the flux grows for $p > 3$ in the plane and $p > 8$ in space; for six bodies in space, for $p > 11/4$; for six bodies in the plane and for seven or more, for every $p > 2$. "This gives exactly the finite interior power ranges of Table 1:table." `[paper]`

The introduction flux table gives five plane $r^2/V^2$, five space $r/V^6$, six space $r^4/V^3$. With $L = rV^2$ these are $r^{k_d} V^{2k_d - f}$. `[paper: Paper I, introduction flux table; computed-exact: C′ F6]`

Worked examples in Paper I: six spatial bodies, $p = 14/5$, $f = 11$, $k_d = 4$, flux grows as $L^{1/14} = V^{1/5}$, and $\gamma = 4$. Five spatial bodies, $p = 11$, $f = 8$, $k_d = 1$, flux grows as $V^3$, and $\gamma = 9/8$. `[paper; computed-exact: C′ F7]`

### 2.6 C′ certificate

`map/proofs/flux_regions.cprime`, compiled with `--legacy-reduced`:

| Check | Content | Result |
|---|---|---|
| F1 | closed forms of $f$ and $k_d$, $N = 2..40$ | 1 |
| F2 | closed forms and values of $p_*$ | 1 |
| F3 | sign of $k_d$ | 1 |
| F4 | $p_*$ against $3$ and against $2$ | 1 |
| F5 | endpoint powers, including $6/5$ and $3$ | 1 |
| F6 | introduction flux table | 1 |
| F7 | worked examples $1/5$, $1/14$, $4$, $3$, $9/8$ | 1 |
| F8 | schedule windows on a rational grid, including the predicate that keeps $p > 2$ | 1 |

Clean run: `1 1 1 1 1 1 1 1`, exit 0.

| Tamper | What changed | Output | Exit |
|---|---|---|---|
| TF1 | $k_d$ loses the $+1$ | `0 0 0 0 0 0 0 0` | 1 |
| TF2 | $(6,3)$ threshold written $11/3$ | `1 0 1 1 1 1 1 1` | 1 |
| TF3 | explosive predicate drops $p > 2$ | `1 1 1 1 1 1 1 0` | 1 |
| TF4 | five-space endpoint written $5/4$ | `1 1 1 1 0 1 1 1` | 1 |
| TF5 | five-space comparison with $3$ reversed | `1 1 1 0 1 1 1 1` | 1 |
| TF6 | worked flux written $L^{1/13}$ | `1 1 1 1 1 1 0 1` | 1 |

`[computed-exact]`

---

## 3. Jump ladder: the structure that produces the rungs

### 3.1 The two operators

Encode a rung by $(h, c)$, where $h$ is the jump level and $c = 0$ means $\Omega^{R^{(h)}}$, $c = 1$ means $1 - \Omega^{R^{(h)}}$. Define

$$
J(h, c) = (h+1,\, c), \qquad C(h, c) = (h,\, 1-c).
$$

$J$ is one jump. $C$ is reflection of the probability about $1/2$, written in the encoding as a flip of $c$. `[interpretation: the encoding is ours; the values are the paper's]`

Paper IV, Theorem `1:prob` (the theorem numbered 1.3), for $N \ge 6$:

| Rung | Event | Probability | $(h, c)$ |
|---|---|---|---|
| (i) | $T > 1$ | $\Omega^R$ | $(0, 0)$ |
| (ii) | $F$ | $\Omega^{R'}$ | $(1, 0)$ |
| (iii) | $F$, $0 < u = v < \infty$ | $1 - \Omega^{R''}$ | $(2, 1)$ |
| (iv) | $F$, $u = 4$, $v = \infty$ | $1 - \Omega^{R^{(3)}}$ | $(3, 1)$ |
| (v) | $F$, $4 < u < 5$, $u \in \mathbb{Q}$, $v = \infty$ | $\Omega^{R^{(4)}}$ | $(4, 0)$ |

`[paper]`

### 3.2 The word

The step from one rung to the next is $J$ when the polarity is unchanged, and $CJ$ when the polarity changes:

$$
(\mathrm{i}) \xrightarrow{\;J\;} (\mathrm{ii}) \xrightarrow{\;CJ\;} (\mathrm{iii}) \xrightarrow{\;J\;} (\mathrm{iv}) \xrightarrow{\;CJ\;} (\mathrm{v}).
$$

From rung (i), the cumulative words and their normal forms are

| Rung | Word from (i) | Normal form | $(h, c)$ |
|---|---|---|---|
| (i) | $\mathrm{id}$ | $J^0$ | $(0, 0)$ |
| (ii) | $J$ | $J$ | $(1, 0)$ |
| (iii) | $CJ \, J$ | $C J^2$ | $(2, 1)$ |
| (iv) | $J \, CJ \, J$ | $C J^3$ | $(3, 1)$ |
| (v) | $CJ \, J \, CJ \, J$ | $J^4$ | $(4, 0)$ |

So the rung at jump level $k$ is $C^{c_k} J^k$ applied to $(0, 0)$, with polarity sequence $c = (0, 0, 1, 1, 0)$. A single fixed operator cannot produce this sequence: $J$ fits the steps that keep $c$, and $CJ$ fits the steps that flip $c$. The pair does. `[computed-exact: map/ladder_JC.py and C′ L3, L4]`

### 3.3 Why each rung has its form

The polarity is the side on which the probability is a universal halting probability.

- **(iii).** Let $G$ be explosion with $0 < u = v < \infty$. The complement $D_0 \setminus G$ is, up to null sets, a union of tests $H_s$ that detect failure of a single finite limit (the Cauchy criterion) or a limit outside the target. Those tests are effectively $\Pi^0_2$ in $R$, and the measures of the resulting $B_s$ are computable in $R''$. The missed probability is therefore left-c.e. in $R''$ and is a universal halting probability $\Omega^{R''}$. The event $G$ itself is the complement, so its probability is $1 - \Omega^{R''}$. `[paper: Paper IV, §10, the definition of $H_s$ and the passage to the desired probability]`
- **(iv).** Theorem `11:fourth`: for a finite interior power $b$, the atom $D_0 \cap \{u = b\}$ has positive probability exactly when $b$ is left-c.e. in $R^{(h-1)}$, and then $1 - \mu(D_0 \cap \{u = b\})$ is a universal halting probability relative to $R^{(h)}$. For explosions, $N \ge 6$, $h = 3$. Hence the atom has probability $1 - \Omega^{R^{(3)}}$. The strict cut $\mu(D_0 \cap \{u < b\})$ is itself a universal halting probability, so the two sides of a threshold sit on opposite polarities. `[paper]`
- **(v).** Theorem `12:higher`: a $\Sigma^0_n(R)$ target has left-c.e. probability in $R^{(h)}$, $h = n + \kappa$, and some $\Sigma^0_n$ targets attain a universal halting probability. At rank $n = 2$ this includes the rationals. For explosions $\kappa = 2$, so $h = 4$, and the probability is $\Omega^{R^{(4)}}$. A target that attained universality at rank $n$ cannot be $\Pi^0_n(R)$. `[paper]`
- **(i), (ii).** Survival through time $1$ and finite lifetime are the events enumerated from below by the lifetime tests, and the paper gives them as $\Omega^R$ and $\Omega^{R'}$. `[paper: Theorem 1:prob]`

Lemma `12:pullback` explains the offset: the inverse image of a $\Sigma^0_n$ target is $\Sigma^0_{n+\kappa+1}$ on the lifetime class, and the explosive row costs an extra jump because a witness of small power can require an upper bound on the remaining time. Definition `12:family` builds the higher-rank targets by alternating quantifiers, with $(Q_m, \varepsilon_m) = (\forall, 1)$ for $m$ odd and $(\exists, 0)$ for $m$ even. That parity chooses the digit that makes the target $\Sigma^0_n$ rather than $\Pi^0_n$. It is the same kind of side choice, but it is not the step rule of the five-rung ladder: the ladder's flips occur where the event changes between a $\Sigma$-side probability and a reflected, $\Pi$-side probability. `[paper for the cited statements; interpretation for the separation of the two parities]`

Corollary `12:finite` states the choice directly: at each jump one takes a universal halting probability $p$ or its reflection $1 - p$. The operator $C$ is that reflection. `[paper]`

For $N = 5$ the same reading holds: $\mu(C) = 1 - \Omega^{R''}$ (polarity $1$ at jump $2$), and the probability of a superhyperbolic end with rational $1 < u < \infty$ is $\Omega^{R^{(3)}}$ (polarity $0$ at jump $3$). `[paper: Theorem 1:prob]`

The ratio example is consistent with the rule and shows that polarity belongs to the probability, not to the jump alone: $q = \mu(F \cap \{u = v = 4\}) = 1 - \Omega^{R''}$, $p = \mu(F \cap \{u = 4\}) = 1 - \Omega^{R^{(3)}}$, and $q/p = \Omega^{R^{(3)}}$. `[paper: the example after Corollary 11:decisive]`

**Rule.** Advance the jump by $J$. Apply $C$ on that step exactly when the next rung's probability lies on the opposite side (universal halting probability versus its reflection) from the current rung. `[interpretation, read off the derivations above]`

### 3.4 The algebra generated by $J$ and $C$

On the states $(h, c)$:

$$
C^2 = \mathrm{id}, \qquad JC = CJ, \qquad JC = CJ = (h, c) \mapsto (h+1,\, 1-c).
$$

$J$ has infinite order, since $J^k(0, 0) = (k, 0)$. The monoid generated by $J$ and $C$ is commutative, and every element has a unique normal form

$$
C^{\varepsilon} J^{k}, \qquad \varepsilon \in \{0, 1\}, \quad k \ge 0.
$$

It is isomorphic to $\mathbb{N} \times \mathbb{Z}/2\mathbb{Z}$, with $J \mapsto (1, 0)$ and $C \mapsto (0, 1)$. Among words of length at most $8$ there are exactly $17$ distinct elements, namely those with $k + \varepsilon \le 8$. `[proved: the relations are immediate from the definitions; normal form follows because $C^2 = \mathrm{id}$ and $JC = CJ$; computed-exact: C′ L1, L2, L6]`

### 3.5 C′ certificate

`map/proofs/ladder_JC.cprime`, compiled with `--legacy-reduced`. Clean run: `1 1 1 1 1 1`, exit 0.

| Check | Content | Result |
|---|---|---|
| L1 | $C^2 = \mathrm{id}$, and $C \ne \mathrm{id}$ | 1 |
| L2 | $JC = CJ = (h+1, 1-c)$ | 1 |
| L3 | step word $J, CJ, J, CJ$ | 1 |
| L4 | normal forms $J^0, J, CJ^2, CJ^3, J^4$ | 1 |
| L5 | polarity $(0,0,1,1,0)$, flips at steps $2$ and $4$, and the $N = 5$ polarities | 1 |
| L6 | every word of length $\le 8$ reduces to $C^{\varepsilon} J^k$; $17$ elements | 1 |

| Tamper | Output | Exit |
|---|---|---|
| TL1, $C$ replaced by the identity | `0 0 0 0 1 0` | 1 |
| TL2, $J$ made to flip $c$ | `1 0 0 0 1 0` | 1 |
| TL3, step 2 without the complement | `1 1 0 1 1 1` | 1 |
| TL4, polarity of rung (v) set to $1$ | `1 1 1 1 0 1` | 1 |
| TL5, element count set to $18$ | `1 1 1 1 1 0` | 1 |

`[computed-exact]`

---

## 4. M11 in the catalog

**M11 — Oracle jump layer.** The structure is a probability together with the oracle relative to which it is a universal halting probability, encoded as $(h, c)$. The generators are the jump $J$ and the reflection $C$, with the monoid of §3.4. A step of the layer is $J$ or $CJ$, chosen by whether the next event stays on the same side of the reflection.

**What it shares with M10.** Both layers act on measures rather than on a differential operator ring. M10 is a weighted sum over branches, adjoint to Koopman pullback under $\langle u, \mu \rangle = \int u\, d\mu$. M11 moves the oracle that computes a measure and, through $C$, replaces a measure by its complement in a normalized law. The shared object is the measure. The operations are different: M10 preserves the oracle and changes the branch system; M11 preserves the event data and changes the oracle level or the side. `[interpretation]`

**Which wall it sits on.** M11 sits on the wall between computable reals and Martin-Löf random reals. A universal halting probability is left-c.e. and Martin-Löf random relative to its oracle, and adjoining it raises the Turing degree by one jump (Paper IV, Corollary `12:finite`(ii), and the degree discussion after Theorem `10:triple`). This wall is separate from the wall between D-finite objects and objects that are not D-finite, which is the wall addressed by M1–M10. None of M1–M10 changes an oracle. `[paper for the degree statements; interpretation for the placement]`

**Flux relation as a bridge, not a layer.** The flux relation does not introduce an operator on oracles. It is a scaling bridge from the phase-volume exponents $(d, N)$ to the power ranges of Table 1, through the threshold $p_* = f/k_d$ compared with $2$ and with $3$. It is recorded in the catalog as a mapped relation beside M11, because the power ranges it produces are the interiors on which the jump-layer atoms are stated. `[interpretation]`

---

## 5. Map files changed

- `meta-operators/CATALOG.md`: section 8, M11, the computable/random wall, and the flux relation.
- `transfer-layer/TRANSFER.md`: section 8, how M11 sits next to M10.
- `remaining-walls/WALLS.md`: Wall 3, computable versus random.
- `/workspace/research/map/` contains only `closure.py` and `closure.txt`, a module listing, not a master map. It was not changed.
- `RESEARCH_LOG.md`: dated entry appended.

Nothing was committed or pushed. The pushed copy under `gfy-proofs/formal-math/bridges/operator-map-research/` is unchanged.
