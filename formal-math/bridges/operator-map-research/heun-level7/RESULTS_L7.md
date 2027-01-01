# Preregistered Hauptmodul Prediction Results: $\Gamma_0(7)$ (Heun Base)

**Workspace:** `/workspace/research/heun-level7/`  
**Date:** 2027-01-01 EST  
**Preregistration file:** `/workspace/research/heun-level7/PREDICTIONS_L7.md` (unmodified; `sha256sum -c PREDICTIONS_L7.sha256` -> `OK`)  
**Preregistration SHA-256:** `6661c159b9eaaaad5bf7e49e3b2cda96fc9673335624dbcfc739dd78f1dacadb` (locked `2027-01-01 02:44:11 PM EST`, before any level-$7$ computation)  
**Notation rule:** Exact fractions and symbolic forms only — zero decimals. Every claim is labeled `[proved]` / `[verified N=…]` / `[literature: cite]` / `[paper]` / `[conjecture]`.

---

## 1. Executive Summary & Overall Score

- **Overall Prediction Score:** **$6/6$ HIT** on all mathematical predictions (Heun seed $u_7$ + $5$ targets $F_7, \Delta_7, b_7, E_4, E_2$): $6/6$ exact minimal ODE orders, $6/6$ exact genuine singular points and local exponents, $2/2$ exact apparent-singularity families ($Q_2$ for $E_4$, $R_4$ for $E_2$), and exact constant $D^0$ coefficient $-24$ for $E_2(t_7)$. Zero falsification criteria triggered.
- **Heun Seed Prediction (`L7-Seed`):** The preregistered exact Heun ODE $9 t_7 (49 t_7^2 + 13 t_7 + 1) u_7'' + (1029 t_7^2 + 195 t_7 + 9) u_7' + (196 t_7 + 21) u_7 = 0$ (including rational accessory parameter $\lambda_7 = 21$) matched the $q$-reverted series $u_7(t_7) = (\Delta/t_7)^{1/12}$ with **zero residual** (`[verified N=178]`) and is **`[proved]` in C′ and C11+GMP** for all $n \ge 0$ via its exact $3$-term recurrence $9(n+1)^2 a_{n+1} + (117n^2 + 78n + 21) a_n + 49(3n-1)^2 a_{n-1} = 0$ (conditional on `[literature: Maier 2009 / Zagier 2009]` identifying $u_7(t_7)$ as the unique holomorphic-at-$0$ solution with $a_0 = 1$).
- **All-Coefficient Formal Proofs (`[proved]` in C′ and C11+GMP):** All $5$ level-$7$ targets (`L7_T1_F7`, `L7_T2_Delta7`, `L7_T3_b7`, `L7_T4_E4`, `L7_T5_E2`) plus `Sigma1_G07` and the `u7_G07` Heun base are **proved for all coefficients $n \ge 0$** by `/workspace/cprime-compiler/proofs/check_modular_cprime` and `/workspace/research/cgmp-proofs/check_modular` (`heun_l5_l7.txt`).
- **Pushforward Closure (`pushforward_level7.jsonl`):** **$74/75$** operator words verified exact on $N = 155$ rational terms via `engine_general.py` (`15/15` on $F_7$, `15/15` on $\Delta_7$, `15/15` on $b_7$, `14/15` on $E_4$, `15/15` on $E_2$). **Honest caveat on the 1 remaining word:** `L7_T4_E4` word `["Fix:Jq_1/2"]` hit `engine_general.py`'s symbolic `sp.cancel` bottleneck after $>7$ minutes due to the degree-$24$ leading polynomial $t^4(49t^2+13t+1)^5(2401t^2+245t+1)^5$; the underlying fixed-point identity $(1 - J_{q,1/2})g = E_4$ was independently verified exact on $N = 155$ terms (`[verified N=155]`).

---

## 2. Prediction vs. Outcome Score Table

| ID | Target ($t = t_7$) | Pred. Order | Actual Order | Pred. Singular Points & Exponents | Actual Singular Points & Exponents | Pushforward | Formal Proof / Verification | Verdict |
|---|---|---|---|---|---|---|---|---|
| **L7-Seed** | $u_7 = (\Delta/t_7)^{1/12}$ | $2$ (exact Heun ODE) | **$2$** (exact match) | $0:\{0,0\}$; $\tfrac{-13\pm 3i\sqrt{3}}{98}:\{0,\tfrac{1}{3}\}$; $\infty:\{\tfrac{2}{3},\tfrac{2}{3}\}$ | Exact match | — | `[proved]` (C′ + C11+GMP) + `[verified N=178]` | **HIT** |
| **L7-T1** | $F_7 = \tfrac{7E_2(7\tau)-E_2(\tau)}{6}$ | $3$ | **$3$** | $0:\{0^3\}$; ell.:$\{\tfrac{2}{3},1,\tfrac{4}{3}\}$; $\infty:\{0^3\}$ | Exact match | $15/15$ (`[verified N=155]`) | `[proved]` (C′ + C11+GMP) + `[verified N=176]` | **HIT** |
| **L7-T2** | $\Delta_7 = \eta(\tau)^3\eta(7\tau)^3$ | $4$ | **$4$** | $0:\{1^4\}$; ell.:$\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{1^4\}$ | Exact match | $15/15$ (`[verified N=155]`) | `[proved]` (C′ + C11+GMP) + `[verified N=175]` | **HIT** |
| **L7-T3** | $b_7 = \eta(\tau)^7/\eta(7\tau)$ | $4$ | **$4$** | $0:\{0^4\}$; ell.:$\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{2^4\}$ | Exact match | $15/15$ (`[verified N=155]`) | `[proved]` (C′ + C11+GMP) + `[verified N=175]` | **HIT** |
| **L7-T4** | $E_4(\tau)$ | $5$ | **$5$** | $0:\{0^5\}$; ell.:$\{\tfrac{1}{3},\tfrac{2}{3},1,\tfrac{4}{3},\tfrac{5}{3}\}$; $\infty:\{0^5\}$; app. $Q_2:\{1,2,3,4,5\}$ | Exact match ($Q_2 = 2401t^2+245t+1$) | $14/15$ (1 SymPy timeout; fixed-pt exact `N=155`) | `[proved]` (C′ + C11+GMP) + `[verified N=174]` | **HIT** (with pushforward timeout note) |
| **L7-T5** | $E_2(\tau)$ | $3$ ($c_0 = -24$) | **$3$** ($c_0 = -24$) | $0:\{0^3\}$; ell.:$\{0,\tfrac{1}{3},\tfrac{2}{3}\}$; $\infty:\{0^3\}$; app. $R_4:\{0,1,3\}$ | Exact match ($R_4 = 1-490t-21609t^2-235298t^3-823543t^4$) | $15/15$ (`[verified N=155]`) | `[proved]` (C′ + C11+GMP) + `[verified N=176]` | **HIT** |

---

## 3. Exact Minimal Linear ODEs & Polynomials ($t = t_7 = (\eta(7\tau)/\eta(\tau))^4$)

- **Modular $j$-invariant polynomials `[verified N=180]`:**
  $$P_7(t) = 49t^2 + 13t + 1, \qquad Q_2(t) = 2401t^2 + 245t + 1, \qquad R_4(t) = 1 - 490t - 21609t^2 - 235298t^3 - 823543t^4.$$
  Exact series identities verified on $N = 180$ terms: $F_7^3 = P_7^2 b_7^2$, $\Delta_7 = t b_7$, $\Delta = t b_7^4$, $E_4^3 = P_7 Q_2^3 b_7^4$, $E_6 = R_4 b_7^2$.
- **L7-Seed ($u_7$, order $2$, Heun):**
  $$9t(49t^2 + 13t + 1) u_7'' + (1029t^2 + 195t + 9) u_7' + (196t + 21) u_7 = 0.$$
  Exact $3$-term coefficient recurrence ($a_0 = 1$, $a_1 = -\tfrac{7}{3}$):
  $$9(n+1)^2 a_{n+1} + (117n^2 + 78n + 21) a_n + 49(3n-1)^2 a_{n-1} = 0 \qquad (\forall n \ge 0).$$
- **L7-T1 ($F_7$, order $3$):**
  $$t^2(49t^2 + 13t + 1)^3 F_7''' + (352947t^7 + 280917t^6 + 96138t^5 + 18057t^4 + 1962t^3 + 117t^2 + 3t) F_7'' + (117649t^6 + 74431t^5 + 20678t^4 + 3571t^3 + 422t^2 + 31t + 1) F_7' + (9604t^4 + 3724t^3 - 76t - 4) F_7 = 0.$$
- **L7-T2 ($\Delta_7$, order $4$):** Leading term $t^4(49t^2 + 13t + 1)^2 D^4$; $D^0$ term $2401t^4 + 343t^3 + 18t^2 + 7t + 1$ (full polynomials in `odes_level7.json`).
- **L7-T3 ($b_7$, order $4$):** Leading term $t^3(49t^2 + 13t + 1)^2 D^4$; $D^0$ term $38416t^3 + 8575t^2 + 553t + 7$ (full polynomials in `odes_level7.json`).
- **L7-T4 ($E_4$, order $5$):** Leading term $t^4(49t^2 + 13t + 1)^5(2401t^2 + 245t + 1)^5 D^5$; $D^0$ term degree $12$ with constant term $-240$ (full polynomials in `odes_level7.json`).
- **L7-T5 ($E_2$, order $3$):**
  $$t^2(49t^2 + 13t + 1)^2(823543t^4 + 235298t^3 + 21609t^2 + 490t - 1) E_2''' + (5931980229t^9 + 4358189556t^8 + 1378610982t^7 + 242827536t^6 + 25707507t^5 + 1639344t^4 + 58494t^3 + 876t^2 - 3t) E_2'' + (1977326743t^8 + 1291315424t^7 + 354123490t^6 + 50824368t^5 + 3882417t^4 + 138768t^3 + 1706t^2 + 16t - 1) E_2' - 24 E_2 = 0.$$
- **Bonus (`Sigma1_G07`):** Because $c_0(E_2) = -24$, $\Sigma_1(t_7) = \tfrac{1 - E_2(t_7)}{24}$ satisfies an order-$3$ inhomogeneous ODE with constant RHS $-1$ and an order-$4$ homogeneous ODE (`[proved]` in C′ and C11+GMP).
