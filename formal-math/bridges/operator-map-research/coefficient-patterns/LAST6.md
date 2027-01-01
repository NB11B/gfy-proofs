# Closing the Last 6 Open Fractal Words (943/943 Complete)

**Workspace:** `/workspace/research/coefficient-patterns/`  
**Date:** 2027-01-01 EST  
**Notation:** Exact fractions and symbols only (decimals appear only in timings). Every claim is labeled `[proved]`, `[verified on N=260 terms]`, or `[conjecture]`. Local work only; no existing result files were modified.

---

## 1. Summary

All **6/6** remaining open fractal words have been **symbolically derived** in exact integer arithmetic and **independently verified** via exact GMP Kronecker-substitution arithmetic (`gmpconv_big`) on all $N = 260$ coefficients (`first_nonzero = None`, `prep_ok = True`, `nontrivial = True`, 0 failures).

- **Open-129 closure:** **129/129** (= **1**) closed (123 from the first run + **6/6** here).
- **Grand total across the `G1_fractal` benchmark:** **943/943** (= **1**) confirmed nontrivial, **0** open, **0** counterexamples.
  - `DD_single_q`: **479/479** (= 1)
  - `DD_gamma_gauge`: **242/242** (= 1)
  - `DD_multi_base`: **192/192** (= 1)
  - `DD_refined_exp`: **30/30** (= 1)

---

## 2. Algorithmic Improvements

Three exact algorithmic upgrades eliminated the 210s symbolic nullspace bottleneck from the earlier run:

1. **Modular/CRT Cramer evaluation–interpolation nullspace (`last6_solver.py`):**
   - Replaces SymPy's bivariate `DomainMatrix` over $\mathbb{Q}(x, E)$ with exact Cramer cofactor computation over $\mathbb{F}_p$ at evaluation points $(x_a, E_b)$, bivariate Newton interpolation over $\mathbb{F}_p$, multi-modular CRT lifting across 30-bit primes, **exact polynomial verification** $v(x, E)^T A(x, E) \equiv 0$ in $\mathbb{Z}[x, E]$ `[proved]`, and primitive polynomial GCD reduction over $\mathbb{Q}[x, E]$.
   - Includes a sub-millisecond random-point rank screen mod $p_0$ so full-rank intermediate steps return `None` immediately.
2. **Mixed $(D^m S_q^n)$ Ore left-elimination (`elim_right_one_minus_Sq_mixed`):**
   - Previously, eliminating $(I - q^w S_q)$ on an order-$r$ operator with $K$ $q$-orbits used pure $S_q^0, \dots, S_q^{K(r+1)}$, blowing up the exponential degree $d_E$ to $q^{-K(r+1)}$ (e.g., $2^{10} = 1024$ for `Fix(Fix(cantor_egf; J2); Jq_1/2)` and $3^9 = 19683$ for `Fix(Fix(takagi_egf; J2); Jq_1/3)`).
   - Using $D^m S_q^n$ with $n \le K$ and $m \le K r$ satisfies $(K+1)(M+1) > K(r+M+1)$ at $M = K r$ `[proved]`, **bounding exponential refinement at $q^K$** ($d_E \le 4$ or $9$ instead of $1024$ or $19683$) and keeping the scale count at $\le 6$.
3. **One-shot $D^2$ elimination (`last2_oneshot.py`, `elim_right_D2`):**
   - For `Fix(Fix(·; Jq); J2)`, calling `elim_right_D` twice inflated the intermediate $(x, E)$-degrees by a factor of $6$ before the second nullspace. Eliminating both $i = 0$ and $i = 1$ terms simultaneously via a single $13 \times 12$ matrix kept entry degrees at the original $L_1$ level ($\deg_x \le 1, \deg_E \le 4$ for Cantor; $\deg_x \le 3, \deg_E \le 9$ for Takagi), solving both words in 16.57s and 57.61s.

---

## 3. Exact Reproduction Check on Solved Neighbors

Before running the last 6, `last6_solver.py` was verified against already-solved equations:

| Neighbor Word | Method | Time | Nonzero Terms | Exact Match / Result |
| --- | --- | --- | --- | --- |
| `Fix(Fix(cantor_egf; Jq_1/2); J)` | Modular CRT Cramer (same elim) | 17.94s | 1468 | **Identical term-for-term** to `open_129_closed_equations.jsonl` |
| `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/2)` | Modular CRT Cramer (same elim) | 6.01s | 1291 | **Identical term-for-term** to `open_129_closed_equations.jsonl` |
| `Fix(Fix(cantor_egf; J2); Jq_1/3)` | Modular CRT Cramer (same elim) | 129.63s | 20702 | **Identical term-for-term** to `open_129_closed_equations.jsonl` |
| `Fix(cantor_ogf; Jq_1/2)` | Mixed $(D^m S_q^n)$ + Modular CRT | 0.15s | 135 | Reproduces the minimal 135-term $(r=4, d_x=0, 6\text{ scales})$ equation |
| `Fix(Fix(cantor_egf; J2); Jq_1/3)` | Mixed $(D^m S_q^n)$ + Modular CRT | 3.59s | 800 | 34x faster & 26x sparser $(r=8, d_x=1, 3\text{ scales})$ than pure $S_q^n$ |

---

## 4. Results on the Last 6 Open Words

### Exactness & Verification Labeling
Each of the 6 equations has **more nonzero terms than 260** (1095 to 21911). Accordingly, each is certified at two levels:
1. **Exact by symbolic Ore-algebra derivation `[proved]`:** Derived from the exact seed equation by certified formal power series operator identities and exact polynomial nullvectors verified identically in $\mathbb{Z}[x, E]$, with **0 parameters fitted to the series**.
2. **Exact GMP prefix check `[verified on N=260 terms]`:** Independently evaluated against the first $N = 260$ exact series coefficients (`n = 0..259`) via `gmpconv_big` in exact integer arithmetic (260 independent checks with 0 fitted degrees of freedom; note that $N = 260$ is an exact prefix check smaller than `n_nonzero`).

| Word | Status | Method | Derive Time | $r$ | $d_x$ | Scales | Exp Groups | Nonzero Terms | Grid Cols | GMP Prefix Check ($N=260$) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Fix(Fix(cantor_egf; J2); Jq_1/2)` | **Closed** | Mixed $(D^m S_q^n)$ + CRT | 33.98s | 12 | 1 | 6 (`1, 1/2, 1/3, 1/4, 1/6, 1/12`) | 40 | 4964 | 6240 | **PASS** (`first_nz=None`, 32.7s) |
| `Fix(Fix(cantor_egf; Jq_1/2); J2)` | **Closed** | One-shot $D^2$ + CRT | 16.57s | 12 | 1 | 6 (`1, 1/2, 1/3, 1/4, 1/6, 1/12`) | 11 | 1095 | 1716 | **PASS** (`first_nz=None`, 8.88s) |
| `Fix(Fix(takagi_egf; J2); Jq_1/3)` | **Closed** | Mixed $(D^m S_q^n)$ + CRT | 144.30s | 12 | 15 | 6 (`1, 1/2, 1/3, 1/6, 1/9, 1/18`) | 97 | 12254 | 111376 | **PASS** (`first_nz=None`, 75.99s) |
| `Fix(Fix(takagi_egf; Jq_1/3); J2)` | **Closed** | One-shot $D^2$ + CRT | 57.61s | 12 | 15 | 6 (`1, 1/2, 1/3, 1/6, 1/9, 1/18`) | 38 | 3116 | 40544 | **PASS** (`first_nz=None`, 22.67s) |
| `Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)` | **Closed** | Mixed $(D^m S_q^n)$ + CRT | 188.90s | 6 | 9 | 12 (`1..1/108`) | 184 | 21911 | 133720 | **PASS** (`first_nz=None`, 180.19s) |
| `Fix(cantor_ogf; J+Jq_1/2)` | **Closed** | Mixed $(D^m S_q^n)$ + CRT | 289.33s | 8 | 40 | 6 (`1, 1/2, 1/3, 1/4, 1/6, 1/12`) | 9 | 15099 | 19926 | **PASS** (`first_nz=None`, 34.47s) |

Notice the striking structural symmetry between the two commuting-style pairs:
- `Fix(Fix(cantor_egf; J2); Jq_1/2)` and `Fix(Fix(cantor_egf; Jq_1/2); J2)` share the exact same $(r = 12, d_x = 1)$ and the exact same 6 scales `{1, 1/2, 1/3, 1/4, 1/6, 1/12}`, while the `Jq`-inner order is ~45/10 (= 9/2) times sparser (1095 vs 4964 terms) with far fewer exponential groups (11 vs 40).
- `Fix(Fix(takagi_egf; J2); Jq_1/3)` and `Fix(Fix(takagi_egf; Jq_1/3); J2)` likewise share the exact same $(r = 12, d_x = 15)$ and the exact same 6 scales `{1, 1/2, 1/3, 1/6, 1/9, 1/18}`, with the `Jq`-inner order ~4 times sparser (3116 vs 12254 terms, 38 vs 97 exp groups).

---

## 5. Output Files (all in `/workspace/research/coefficient-patterns/`)

- `LAST6.md` — this report
- `last6_solver.py` — exact modular/CRT Cramer nullspace & mixed $(D^m S_q^n)$ Ore elimination
- `last6_run.py` — parallel runner for mixed $(D^m S_q^n)$ elimination
- `last2_oneshot.py` — one-shot $D^2$ elimination for `Fix(Fix(·; Jq); J2)`
- `last6_verify.py` — GMP exact prefix verifier ($N = 260$)
- `last6_predicted.jsonl` — all 6 normalized primitive-integer exact equations
- `last6_gmp_results.jsonl` — GMP verification records for all 6 equations (6/6 passed)
