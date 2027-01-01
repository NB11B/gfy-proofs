# C11 + GMP Exact Proof Checkers (`PROOFS_C.md`)

**Workspace:** `/workspace/research/cgmp-proofs/`  
**Date:** 2027-01-01 EST  
**Trusted implementation:** Plain C11 + GMP (`-std=c11 -O2 -Wall -Wextra -Werror -lgmp`), zero floating-point types or format specifiers anywhere, zero RNG, deterministic exact-rational output only.

---

## 1. Trusted Base & Architecture

The trusted proof-checking path consists solely of:
1. **GCC C11 compiler** (`gcc 14.2.0`) and **GNU MP (`libgmp-dev 6.3.0`)**.
2. **Ten C11 source/header files (4,423 lines total):**
   - `poly.h` (81), `poly.c` (687): dense univariate polynomials over $\mathbb{Q}$ (`Poly`) and canonical reduced rational functions over $\mathbb{Q}(x)$ (`Rat`, monic denominator, Euclidean polynomial GCD).
   - `ore.h` (91), `ore.c` (823): exact Ore multiplication and RHS action in both:
     - **Dilation-exponential algebra** $K\langle D, S_a \rangle$ with $K = \mathbb{Q}(x)[e^{rx} : r \in \mathbb{Q}]$, $D S_a = a S_a D$, $D(f(x)e^{rx}) = (f'(x) + rf(x))e^{rx}$, $S_a(f(x)e^{rx}) = f(ax)e^{arx}$.
     - **Mahler non-constant-twist algebra** $\mathbb{Q}(x)\langle D, \sigma_k \rangle$ with $D \sigma_k = k x^{k-1} \sigma_k D$ and $\sigma_k(f(x)) = f(x^k)$.
   - `seeds.h` (15), `seeds.c` (416): hard-coded trusted table of all 36 seed equations $(L_0, R_0)$ (4 fractal, 24 universality, 8 modular-bridge).
   - `steps.h` (42), `steps.c` (770): C recursive-descent parser for nested fractal words (`steps_parse_fractal_word`) and trusted C derivation of exact step operators $(B_s, A_s)$ for every operator in Dilation (EGF & OGF with exact rational $\beta$-tracking) and Mahler($k$).
   - `check_modular.c` (665): Part 1 all-coefficient ODE proof checker.
   - `check_certs.c` (833): Part 2 fail-closed operator-certificate checker verifying trusted seeds, C-parsed word structure, C-derived $(B, A)$ step semantics, exact Ore identities, and independent claims-file comparison.
3. **Written mathematical reductions** (Sections 2–4 below) linking each checked finite algebraic identity to the corresponding all-coefficient theorem.

Python + SymPy (`gen_*.py`, `cert_gen_lib.py`) are **untrusted certificate generators** only. `gen_claims.py` uses only the Python standard library (`json`, `fractions`) and shares zero code with certificate generation, converting the original JSON/JSONL records into independent `.claims` files.

---

## 2. Part 1 — Modular ODEs Proved for ALL Coefficients

Run command: `./check_modular certs/modular_odes.txt` (log: `logs/check_modular.log`).  
**Result: 9/9 PROVED, 0 FAILED.**

| Object | Coordinate | Definition | Order | Method | Verdict |
|---|---|---|---:|---|---|
| `y_E4_quarter` | $t = 1728/j$ | $y = {}_2F_1(\tfrac{1}{12}, \tfrac{5}{12}; 1; t)$ | 2 | All-$n$ polynomial identity in $\mathbb{Q}[n]$ + $n=0$ boundary | **PROVED** |
| `E4` | $t = 1728/j$ | $y^4$ | 5 | $\mathbb{Q}(t)$-module $V_4$, gauge $0$ | **PROVED** |
| `E6` | $t = 1728/j$ | $(1-t)^{1/2} y^6$ | 7 | $\mathbb{Q}(t)$-module $V_6$, gauge $\tfrac{-1}{2(1-t)}$ | **PROVED** |
| `Delta` | $t = 1728/j$ | $\tfrac{t}{1728} y^{12}$ | 13 | $\mathbb{Q}(t)$-module $V_{12}$, gauge $\tfrac{1}{t}$ | **PROVED** |
| `E2` | $t = 1728/j$ | $(1-t)^{1/2}(y^2 + 12 t y y')$ | 3 | $\mathbb{Q}(t)$-module $V_2$, gauge $\tfrac{-1}{2(1-t)}$ | **PROVED** |
| `Sigma1` | $t = 1728/j$ | $\tfrac{1 - E_2}{24}$ | 3 (inhom), 4 (hom) | $L_{E_2}(\Sigma_1) = \tfrac{1}{24}$ and $D \cdot L_{E_2} = L_{\Sigma_1,\text{hom}}$ | **PROVED** |
| `theta3_sq` | $\lambda$ | $y_\lambda = {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; \lambda)$ | 2 | All-$n$ polynomial identity in $\mathbb{Q}[n]$ + $n=0$ boundary | **PROVED** |
| `eta_sq` | $\lambda$ | $(\lambda(1-\lambda))^{1/6} y_\lambda$ | 2 | $\mathbb{Q}(\lambda)$-module $V_1$, gauge $\tfrac{1-2\lambda}{6\lambda(1-\lambda)}$ | **PROVED** |
| `eta_sq_ps` | $\lambda$ | $(1-\lambda)^{1/6} y_\lambda$ | 2 | $\mathbb{Q}(\lambda)$-module $V_1$, gauge $\tfrac{-1}{6(1-\lambda)}$ | **PROVED** |

**What Part 1 does NOT prove (`[literature]`):** The classical analytic identities linking $q$-expansions to the Hauptmodul expressions ($E_4(q) = y(t(q))^4$, $E_6(q)$, $\Delta(q)$, $E_2(q)$, $\theta_3^2(\lambda)$) remain `[literature]` (Stiller, Zagier, Ramanujan; cross-checked on 65 terms in `/workspace/research/modular-bridge/verify_identities.py`).

---

## 3. Trusted Seed Table & Provenance (`seeds.c`)

Every certificate's `SEED_L` and `SEED_R` are checked identically against the hard-coded table in `seeds.c`:

| Seed(s) | Mode | Equation $L_0 f_0 = R_0$ | Provenance |
|---|---|---|---|
| `cantor_egf`, `cantor_ogf` (Borel) | DILATION | $(1 - \tfrac{1+e^{2x/3}}{2} S_{1/3}) C = 0$ | **Proved in Lean:** `ore-lean/OreSeedsAndCommutation.lean`, `cantorEGF_seed_eq` |
| `takagi_egf`, `takagi_ogf` (Borel) | DILATION | $(1 - \tfrac{1+e^{x/2}}{4} S_{1/2}) T = \tfrac{(1-e^{x/2})^2}{x^2}$ | **Proved in Lean:** `ore-lean/OreSeedsAndCommutation.lean`, `takagiEGF_seed_eq`, `takagiEGF_unique` |
| `C1_thue_morse` | MAHLER(2) | $(1 - (1-x)\sigma_2) T = 0$ | **Proved in Lean:** `ore-lean-general/MahlerExample.lean`, `thueMorsePS_mahler_eq`, `thueMorsePS_unique` |
| `M1_y_E4_quarter` | DILATION | $(144 t(t-1) D^2 + (216t-144)D + 5) y = 0$ | **Proved in Part 1 (`check_modular`) & Lean:** `modular-bridge/lean/ModularBridge.lean`, `e4Quarter_picard_fuchs_ode` |
| `M6_theta3_sq` | DILATION | $(4\lambda(\lambda-1) D^2 + (8\lambda-4)D + 1) y_\lambda = 0$ | **Proved in Part 1 (`check_modular`) & Lean:** `modular-bridge/lean/ModularBridge.lean`, `theta3Sq_picard_fuchs_ode` |
| `M2_E4`, `M3_E6`, `M4_E2`, `M5_Sigma1_inhom`, `M7_eta_sq_ps`, `M8_Delta` | DILATION | Exact ODEs from `odes.json` (orders 2–13; `M5` RHS $= 1/24$) | **Proved for all $n$ in Part 1 (`check_modular`)** (Hauptmodul-to-$q$ links `[literature]`) |
| `A1_unequal_cantor_p1_3`, `A2_incommensurate_IFS_1_2_and_1_3`, `A3_weierstrass_ps_analog`, `A4_derham_lebesgue_p1_3` | DILATION | Self-similar measure / IFS functional equations | `[paper]` (direct pushforward of measure invariance) |
| `B1_bivariate_partition_P_x_q`, `B2_partial_jacobi_theta`, `B3a_rogers_ramanujan_G`, `B3b_rogers_ramanujan_H`, `B4a_q_exp_little_eq`, `B4b_q_exp_big_Eq` | DILATION | $q$-difference equations at $q = 1/2$ | `[literature]` (classical $q$-hypergeometric recurrences) |
| `C2_lacunary_sum_x_2n`, `C3_stern_diatomic`, `C4_baum_sweet`, `C5_rudin_shapiro` | MAHLER(2) | Mahler functional equations ($k=2$) | `[literature]` (Mahler / automatic sequences) |
| `D1_exp`, `D2_bessel_J0`, `D3_airy_Ai1`, `D4_hypergeom_2F1_half`, `D5_legendre_nu_1_2`, `D6a_central_binomial`, `D6b_catalan` | DILATION | Classical holonomic / D-finite ODEs | `[literature]` (classical special functions) |
| `E1a_smooth_2_3`, `E1b_smooth_2_3_5` | DILATION | $(D-1)\prod_{p\in S}(1 - p^{-2} S_{1/p}) f = 0$ | `[paper]` (finite $B$-smooth Euler product EGF) |

---

## 4. Trusted Step Semantics Derivation (`steps.c`)

Each step transforms a function $f$ satisfying $L f = R$ into $g$ via an operator relation $A g = B f$ derived directly in `steps.c` from the operator definition. Given $Q L = \tilde{L} B$ and $L_{\text{next}} = \tilde{L} A$, action compatibility $\mathrm{eval}(P\cdot Q) = \mathrm{eval}(P)\circ\mathrm{eval}(Q)$ (Lean: `ore-lean/MultiBaseOre.lean`, `eval_multiOreMul`) yields:
$$L_{\text{next}}(g) = \tilde{L}(A g) = \tilde{L}(B f) = (\tilde{L} B)(f) = (Q L)(f) = Q(L f) = Q(R) = R_{\text{next}}.$$

**Initial-condition caveat:** The operator relation $A g = B f$ is a *consequence* of the formal power-series definition of $g$ (for instance, $g = J f = \int_0^x f(t)\,dt$ satisfies $D g = f$ AND $g(0)=0$, whereas $D g = f$ alone holds up to an additive constant). Because the derived theorem says *"for every formal power series $g$ satisfying $A g = B f$, we have $L_{\text{next}} g = R_{\text{next}}$"*, it covers the uniquely defined series $g$ with its canonical initial conditions without requiring uniqueness of solutions to $A g = B f$.

### Dilation Operators (EGF space; for OGF seeds, conjugated by Borel $B$: $B D B^{-1} = D x D = x D^2 + D$, $B J B^{-1} = (D x D)^{-1}$, $B M_x B^{-1} = J$)

| Operator | Definition | EGF $(B, A)$ | OGF (Borel-conjugated) $(B, A)$ |
|---|---|---|---|
| `J` ($\beta=0$) | $g = \int_0^x f$ | $(1,\; D)$ | $(1,\; x D^2 + D)$ |
| `J2` ($\beta=0$) | $g = J^2 f$ | $(1,\; D^2)$ | 2 steps: $(1,\; xD^2+D)$ twice |
| `J12`, `J13` (and `J`, `J2` with $\beta>0$) | $\Gamma$-unweighted fractional integral; $\beta \mapsto \beta + \alpha = m + \beta'$ | $m$ steps of $(1,\; D)$ | $m$ steps of $(1,\; xD^2+D)$ |
| `H` | $g_n = f_n / (n + \beta)$ | $(1,\; x D + \beta)$ | $(1,\; x D + \beta)$ |
| `Mx` ($\beta=0$) | $g = x f$ (EGF) / $B(xf) = J(Bf)$ (OGF) | $(1,\; 1/x)$ | $(1,\; D)$ |
| `Mx` ($\beta>0$) | $(xD + \beta + 1) f = D g$ (EGF) or $(DxD)g$ (OGF) | $(xD + \beta + 1,\; D)$ | $(xD + \beta + 1,\; xD^2 + D)$ |
| `D` | $g = f'$ | $(D,\; 1)$ | 2 steps: $(D,\; 1/x)$ then $(D,\; 1)$ ($B_{\text{eff}} = D x D$) |
| `S_a` | $g(x) = f(ax)$ | $(S_a,\; 1)$ | $(S_a,\; 1)$ |
| `Jq_q` | $g(x) = (1-q) x \sum_{k\ge 0} q^k f(q^k x)$ | $(1,\; \tfrac{1}{(1-q)x}(1 - S_q))$ | $(1,\; \tfrac{1}{1-q}(D - q S_q D))$ |
| `Dq_q` | $g(x) = \tfrac{f(x)-f(qx)}{(1-q)x}$ | $(1 - S_q,\; (1-q)x)$ | — |
| `Fix:Mx` / `Fix:Mx∘S_a` | $g = f + x S_a g$ | $(1,\; 1 - x S_a)$ | $(D,\; D - S_a)$ |
| `Fix:J` / `Fix:J∘S_a` | $g = f + J S_a g$ | $(D,\; D - S_a)$ | 2 steps: $(D, 1/x)$, $(D, DxD - S_a)$ |
| `Fix:J+J∘S_a` | $g = f + J(1+S_a)g$ | $(D,\; D - 1 - S_a)$ | 2 steps: $(D, 1/x)$, $(D, DxD - 1 - S_a)$ |
| `Fix:J2` / `Fix:J2∘S_a` | $g = f + J^2 S_a g$ | 2 steps $(D,1),(D,D^2-S_a)$ OR 1-step $(D^2, D^2-1)$ | 4 steps: $(D,1/x),(D,1),(D,1/x),(D,(DxD)^2-S_a)$ |
| `Fix:H∘J` | $g = f + H J g$ | 2 steps: $(D,1/x)$, $(D, DxD - 1)$ | 3 steps: $(D,1/x)$, $(D,1/x)$, $(D, D(xD)^2 - 1)$ |
| `Fix:Jq_q` / `Fix:Jq_q∘S_a` | $g = f + J_q S_a g$ | $(1 - S_q,\; 1 - S_q - (1-q)x S_a)$ | 2 steps: $(D,1)$, $(1 - qS_q,\; D - qS_q D - (1-q)S_a)$ |
| `Fix:J+Jq_1/2` | $g = f + (J + J_{1/2})g$ | 2 steps: $(D,1)$, $(1-\tfrac{1}{2}S_{1/2},\; (1-\tfrac{1}{2}S_{1/2})(D-1)-\tfrac{1}{2}(1+xD))$ | 3 steps: $(D,1/x)$, $(D,1)$, $(1-\tfrac{1}{2}S_{1/2},\; (1-\tfrac{1}{2}S_{1/2})(DxD-1)-\tfrac{1}{2}(1+xD))$ |

### Mahler Operators ($\mathbb{Q}(x)\langle D, \sigma_k \rangle$, $k=2$)
`J`: $(1, D)$; `J2`: $(1, D^2)$; `Mx`: $(1, 1/x)$; `H`: $(1, xD)$; `D`: $(D, 1)$; `sigma`: $(\sigma_2, 1)$; `Fix:Mx`: $(1, 1-x)$; `Fix:J`: $(D, D-1)$; `Fix:J2`: $(D, 1)$ then $(D, D^2-1)$; `Fix:Mx∘sigma`: $(1, 1 - x\sigma_2)$; `Fix:J∘sigma`: $(D, D - \sigma_2)$.

---

## 5. Part 2 Coverage Counts (1,415 / 1,415 — 0 Skipped, 0 Failed)

Run command: `./run_all.sh` (log: `logs/check_certs.log`).  
All 27 previously skipped large words (21 in `open_123` + 6 in `last6`) were certified using `last6_solver.py`'s exact modular/CRT Cramer nullspace, mixed $(D^m S_q^n)$ elimination, and one-shot $D^2$ elimination (`Fix:J2_D2`, $B = D^2, A = D^2 - 1$).

| Category | Cert + Claims Files | Mode | PROVED & Matches Claim | PROVED Different Valid Eq | PROVED Word (No Stored Eq) | Skipped | Failed |
|---|---|---|---:|---:|---:|---:|---:|
| (i) Corpus 78 (24 `saved_close` + 1 `saved_retry` + 53 `sampled`) | `corpus_78.{cert,claims}` | DILATION | 60 | 18 | 0 | 0 | 0 |
| (iv) Remaining of confirmed 814 | `confirmed_736.{cert,claims}` | DILATION | 0 | 0 | 736 | 0 | 0 |
| (ii-a) Previously open 123 | `open_123.{cert,claims}` | DILATION | 123 | 0 | 0 | 0 | 0 |
| (ii-b) Previously open last 6 | `last6.{cert,claims}` | DILATION | 6 | 0 | 0 | 0 | 0 |
| *(Subtotal: entire fractal 943)* | | DILATION | *189* | *18* | *736* | *0* | *0* |
| (iii-a) Structure universality (Families A, B, D, E) | `universality.{cert,claims}` | DILATION | 0 | 0 | 277 | 0 | 0 |
| (iii-a) Structure universality (Family C, Mahler $k=2$) | `universality.{cert,claims}` | MAHLER(2) | 0 | 0 | 75 | 0 | 0 |
| (iii-b) Modular bridge (8 objects $\times$ 15 words) | `modular_bridge.{cert,claims}` | DILATION | 0 | 0 | 120 | 0 | 0 |
| **TOTAL PART 2** | | | **189** | **18** | **1,208** | **0** | **0** |

**Note on the 18 `PROVED_DIFF` equations in `corpus_78`:** `corpus.jsonl` recorded equations discovered by empirical nullspace fitting (`dd_sweep`/`dd_close`), which occasionally found a different valid annihilator (e.g. different order or non-minimal left multiple) than `ore_engine_v2`'s canonical Ore pushforward. For all 18, `check_certs` verified the exact seed, C-parsed word, C-derived step semantics, and all Ore identities, proving a valid exact equation for the word while honestly reporting that it differs from the stored fitted equation. Every single equation in `open_123` (**123/123**) and `last6` (**6/6**) matches its stored claimed equation identically up to a nonzero left scalar in $\mathrm{Frac}(K)$.

---

## 6. Tamper Controls (17/17 Rejected)

Run command: `python3 run_tamper_tests.py` (log: `logs/tamper_tests.log`).  
All 17 tampered inputs were rejected with non-zero exit codes:
- **Part 1 (`check_modular`, 6 tests):** `T01`–`T06` (wrong-but-plausible off-by-one ODEs on `y_E4_quarter`, `E4`, `Delta`, `E2` gauge flip, `Sigma1` RHS and homogeneous coeff) — **6/6 REJECTED**.
- **Part 2 (`check_certs`, 11 tests):**
  - `T07`–`T14`: single-coefficient flips in `Q`, `L_TILDE`, `L_NEXT`, Takagi `R_NEXT`, modular-bridge `FINAL_L`, `MAHLER` `Q`/`L_NEXT`, and `Q=0, L_TILDE=0` forgery — **8/8 REJECTED**.
  - `T15` **(a) Forged seed with consistent steps:** `D1_exp` seed forged ($D-1 \to D-2$) with `L_TILDE`, `L_NEXT`, `FINAL_L` updated so all Ore identities still hold — **REJECTED** (`rc=1`, `SEED_L/SEED_R do not match trusted seed 'D1_exp'`).
  - `T16` **(b) Swapped B/A with valid Ore identities:** `D1_exp__J` step swapped from $A = D$ to $A = 1$ with all Ore identities $Q L = \tilde{L} B, L_{\text{next}} = \tilde{L} A$ still holding — **REJECTED** (`rc=1`, `A does not match C-derived step semantics`).
  - `T17` **(c) Final equation differing from claim:** `open123_000` `CLAIM_L` perturbed by $+1$ under `--require-claim-match` — **REJECTED** (`rc=1`, `proved equation differs from stored claim`).

---

## 7. Notes for Porting to C′

The C11 implementation uses `mpq_t`/`mpz_t` exclusively (verified zero `float`/`double` types or `%f/%e/%g` formats across all 10 trusted C/H files), no RNG, no external dependencies beyond `-lgmp`, and fail-closed exact parsing.
