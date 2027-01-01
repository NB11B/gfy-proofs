# Preregistered Hauptmodul Prediction Results ($\Gamma_0(N)$, $N \in \{2, 4, 3, 5\}$)

**Workspace:** `/workspace/research/preregistered/`  
**Date:** 2027-01-01 EST  
**Preregistration file:** `/workspace/research/preregistered/PREDICTIONS.md` (unmodified; `sha256sum -c PREDICTIONS.sha256` -> `OK`)  
**Preregistration SHA-256:** `427a53de436c335227c018027c8e20c5003e31191107dae1398d72d9fbba60b9`  
**Notation rule:** Exact fractions and symbolic forms only — zero decimals. Every claim is labeled `[proved in C11+GMP]`, `[verified on N terms]`, or `[literature]`.

---

## 1. Executive Summary & Overall Score

- **Overall Hit Rate:** **$14/14$** (14 **HIT**, 0 **PARTIAL**, 0 **MISS**, 0 falsification criteria triggered).
- **Minimal ODE Orders:** **$14/14$** exact match ($k + 1$ for every weight-$k$ modular form; $3$ for quasimodular $E_2(\tau)$ in every Hauptmodul $t_2, t_3, t_5$).
- **Genuine Singular Points & Local Exponents:** **$14/14$** exact match, including the complex conjugate elliptic points $t_5 = \tfrac{-11 \pm 2i}{125}$ on $\Gamma_0(5)$ and the predicted apparent singularity at $t_2 = -\tfrac{1}{256}$ for $E_4(\tau)$.
- **Genuinely Risky Heun Test ($\Gamma_0(5)$, T12–T14):** **3/3 HIT.** The $4$-singular-point Picard–Fuchs seed $u_5(t_5)$ satisfies an exact **Heun ODE** over $\mathbb{Z}[t_5]$ with rational accessory parameter $\tfrac{5}{2} \in \mathbb{Q}$ (`[verified on N=178 terms, 12 unknowns]`), and $F_5$ (order $3$), $\Delta_5$ (order $5$), and $E_2$ (order $3$) all follow from its symmetric powers with exact rational coefficients.
- **Pushforward Closure:** **$210/210$** operator words ($15/15$ per target across all $14$ targets) verified with zero residuals on $N = 155$ exact rational terms (`[verified on N=155]`, `pushforward_results.jsonl`).
- **C11+GMP Formal Proofs (T1–T11):** All $11$ hypergeometric-backed targets plus the $3$ hypergeometric Picard–Fuchs bases ($u_2, u_4, u_3$) are **proved for all coefficients $n \ge 0$** by the unmodified binary `/workspace/research/cgmp-proofs/check_modular` (`SUMMARY: 14/14 PROVED, 0 FAILED`, `prereg_modular.txt`), conditional on the classical $q$-expansion hypergeometric identities (`[literature; verified on N=180 exact q-reverted terms]`).

---

## 2. Prediction vs. Outcome Score Table (14 Targets)

| ID | Target (Coord) | Pred. Order | Actual Order | Pred. Singular Points & Exponents | Actual Singular Points & Exponents | Pushforward | Proof / Verification Status | Verdict |
|---|---|---|---|---|---|---|---|---|
| **T1** | $F_2 = 2E_2(2\tau)-E_2(\tau)$ ($t_2$) | $3$ | **$3$** | $0:\{0^3\}$; $-\tfrac{1}{64}:\{\tfrac{1}{2},1,\tfrac{3}{2}\}$; $\infty:\{0^3\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=177]` | **HIT** |
| **T2** | $F_2(\tau)^2$ ($t_2$) | $5$ | **$5$** | $0:\{0^5\}$; $-\tfrac{1}{64}:\{1,\tfrac{3}{2},2,\tfrac{5}{2},3\}$; $\infty:\{0^5\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=175]` | **HIT** |
| **T3** | $E_4(\tau)$ ($t_2$) | $5$ | **$5$** | $0:\{0^5\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},1,\tfrac{3}{2},2\}$; $\infty:\{0^5\}$; app. $-\tfrac{1}{256}:\{1,2,3,4,5\}$ | Exact match (incl. app. $-\tfrac{1}{256}$) | $15/15$ | `[proved in C11+GMP]` + `[verified N=175]` | **HIT** |
| **T4** | $\Delta_2 = \eta(\tau)^8\eta(2\tau)^8$ ($t_2$) | $9$ | **$9$** | $0:\{1^9\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},\dots,4\}$; $\infty:\{1^9\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=171]` | **HIT** |
| **T5** | $E_2(\tau)$ ($t_2$) | $3$ | **$3$** | $0:\{0^3\}$; $-\tfrac{1}{64}:\{0,\tfrac{1}{2},\tfrac{3}{2}\}$; $\infty:\{0^3\}$ (+ poss. app.) | Exact match + app. $\tfrac{1}{512}:\{0,1,3\}$ | $15/15$ | `[proved in C11+GMP]` + `[verified N=177]` | **HIT** |
| **T6** | $\theta_3(2\tau)^4$ ($t_4$) | $3$ | **$3$** | $0:\{0^3\}$; $-\tfrac{1}{16}:\{1,1,1\}$; $\infty:\{0^3\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=177]` | **HIT** |
| **T7** | $a(q)$ ($t_3$) | $2$ | **$2$** | $0:\{0,0\}$; $-\tfrac{1}{27}:\{\tfrac{1}{3},\tfrac{2}{3}\}$; $\infty:\{0,0\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=178]` | **HIT** |
| **T8** | $a(q)^2$ ($t_3$) | $3$ | **$3$** | $0:\{0^3\}$; $-\tfrac{1}{27}:\{\tfrac{2}{3},1,\tfrac{4}{3}\}$; $\infty:\{0^3\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=177]` | **HIT** |
| **T9** | $b(q)^3 = \eta(\tau)^9/\eta(3\tau)^3$ ($t_3$) | $4$ | **$4$** | $0:\{0^4\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{1^4\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=176]` | **HIT** |
| **T10** | $\tilde{c}_3(q) = \eta(3\tau)^9/\eta(\tau)^3$ ($t_3$) | $4$ | **$4$** | $0:\{1^4\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3},1\}$; $\infty:\{0^4\}$ | Exact match | $15/15$ | `[proved in C11+GMP]` + `[verified N=176]` | **HIT** |
| **T11** | $E_2(\tau)$ ($t_3$) | $3$ | **$3$** | $0:\{0^3\}$; $-\tfrac{1}{27}:\{0,\tfrac{1}{3},\tfrac{2}{3}\}$; $\infty:\{0^3\}$ (+ poss. app.) | Exact match + app. $\tfrac{-3 \pm 2\sqrt{3}}{243}:\{0,1,3\}$ | $15/15$ | `[proved in C11+GMP]` + `[verified N=177]` | **HIT** |
| **T12** | $F_5 = \tfrac{5E_2(5\tau)-E_2(\tau)}{4}$ ($t_5$) | $3$ | **$3$** | $0:\{0^3\}$; $\tfrac{-11\pm 2i}{125}:\{\tfrac{1}{2},1,\tfrac{3}{2}\}$; $\infty:\{0^3\}$ | Exact match | $15/15$ | `[verified N=177, 29 unk., min. checked]` | **HIT** |
| **T13** | $\Delta_5 = \eta(\tau)^4\eta(5\tau)^4$ ($t_5$) | $5$ | **$5$** | $0:\{1^5\}$; $\tfrac{-11\pm 2i}{125}:\{0,\tfrac{1}{2},1,\tfrac{3}{2},2\}$; $\infty:\{1^5\}$ | Exact match | $15/15$ | `[verified N=175, 45 unk., min. checked]` | **HIT** |
| **T14** | $E_2(\tau)$ ($t_5$) | $3$ | **$3$** | $0:\{0^3\}$; $\tfrac{-11\pm 2i}{125}:\{0,\tfrac{1}{2},\tfrac{3}{2}\}$; $\infty:\{0^3\}$ (+ poss. app.) | Exact match + app. $\tfrac{-2 \pm \sqrt{5}}{125}:\{0,1,3\}$ | $15/15$ | `[verified N=177, 25 unk., min. checked]` | **HIT** |

**Note on apparent singularities of $E_2(t_N)$ (T5, T11, T14):** In `PREDICTIONS.md`, we flagged `(+ possible apparent)` for $E_2(t_N)$ because the differential map $u_N^2 \mapsto u_N^2 + 6 t_N (u_N^2)'$ can introduce apparent singularities where its Wronskian vanishes. Computation reveals a clean modular interpretation: in all three levels, those apparent singularities (with integer exponents $\{0, 1, 3\}$) lie at the **exact non-elliptic zeros of $E_6(\tau)$** on $X_0(N)$: $512 t_2 - 1 = 0$ on $X_0(2)$, $19683 t_3^2 + 486 t_3 - 1 = 0$ on $X_0(3)$, and $15625 t_5^2 + 500 t_5 - 1 = 0$ on $X_0(5)$ (matching the double-root factor $(1 - 512 t_2)^2$ and $(1 - 500 t_5 - 15625 t_5^2)^2$ in $j - 1728$). Also, in all three levels, the $D^0$ coefficient of $E_2$'s ODE is the constant **$-24$**, so the divisor-sum Lambert series $\Sigma_1(t_N) = \tfrac{1 - E_2(t_N)}{24}$ satisfies an order-$3$ inhomogeneous ODE with constant RHS $1$ (and order-$4$ homogeneous ODE) in every level $N \in \{2, 3, 5\}$.

---

## 3. Exact Minimal Linear ODEs

All polynomials below are primitive in $\mathbb{Z}[t]$ (with $t = t_N$). Full JSON is in `odes_prereg.json`.

### 3.1 $\Gamma_0(2)$ ($t = t_2 = (\eta(2\tau)/\eta(\tau))^{24}$)
- **T1 ($F_2$, order $3$):**
  $$t^2(64t+1)^3 F_2''' + t(64t+1)^2(192t+3) F_2'' + (262144t^3 + 9216t^2 + 144t + 1) F_2' + (1536t - 24) F_2 = 0.$$
- **T2 ($F_2^2$, order $5$):** Leading term $t^4(64t+1)^5 D^5$; $D^0$ term $12582912t^3 - 2752512t^2 + 43008t - 48$ (full 6 polynomials in `odes_prereg.json`).
- **T3 ($E_4$, order $5$):** Leading term $t^4(64t+1)^2(256t+1)^5 D^5$; $D^0$ term $2061584302080t^4 + 20132659200t^3 - 707788800t^2 + 1413120t - 240$ (full 6 polynomials in `odes_prereg.json`).
- **T4 ($\Delta_2$, order $9$):** Leading term $t^9(64t+1)^4 D^9$; $D^0$ term $16777216t^4 + 131072t^3 - 32t - 1$ (full 10 polynomials in `odes_prereg.json`).
- **T5 ($E_2$, order $3$):**
  $$t^2(64t+1)^2(512t-1) E_2''' + (6291456t^4 + 147456t^3 + 576t^2 - 3t) E_2'' + (2097152t^3 + 36864t^2 - 144t - 1) E_2' - 24 E_2 = 0.$$

### 3.2 $\Gamma_0(4)$ ($t = t_4 = (\eta(4\tau)/\eta(\tau))^8$)
- **T6 ($\theta_3(2\tau)^4$, order $3$):**
  $$t^2(16t+1)^3 f''' + (12288t^4 + 2304t^3 + 144t^2 + 3t) f'' + (4096t^3 + 512t^2 + 32t + 1) f' + (128t - 8) f = 0.$$

### 3.3 $\Gamma_0(3)$ ($t = t_3 = (\eta(3\tau)/\eta(\tau))^{12}$)
- **T7 ($a(q)$, order $2$):**
  $$t(27t+1)^2 a'' + (729t^2 + 54t + 1) a' - 6 a = 0.$$
- **T8 ($a(q)^2$, order $3$):**
  $$t^2(27t+1)^3 f''' + (59049t^4 + 6561t^3 + 243t^2 + 3t) f'' + (19683t^3 + 1539t^2 + 57t + 1) f' + (324t - 12) f = 0.$$
- **T9 ($b(q)^3$, order $4$):**
  $$t^3(27t+1)^2 f^{(4)} + (7290t^4 + 432t^3 + 6t^2) f''' + (18225t^3 + 804t^2 + 7t) f'' + (10935t^2 + 312t + 1) f' + (729t + 9) f = 0.$$
- **T10 ($\tilde{c}_3(q)$, order $4$):**
  $$t^4(27t+1)^2 f^{(4)} + (4374t^5 + 216t^4 + 2t^3) f''' + (5103t^4 + 156t^3 + t^2) f'' + (729t^3 - t) f' + (9t + 1) f = 0.$$
- **T11 ($E_2$, order $3$):**
  $$t^2(27t+1)^2(19683t^2 + 486t - 1) E_2''' + (43046721t^5 + 3542940t^4 + 94770t^3 + 756t^2 - 3t) E_2'' + (14348907t^4 + 944784t^3 + 16038t^2 - 48t - 1) E_2' - 24 E_2 = 0.$$

### 3.4 $\Gamma_0(5)$ ($t = t_5 = (\eta(5\tau)/\eta(\tau))^6$, Heun)
- **Heun Picard–Fuchs seed $u_5(t)$ (order $2$, accessory parameter $\tfrac{5}{2} \in \mathbb{Q}$):**
  $$4t(125t^2 + 22t + 1) u_5'' + (1000t^2 + 132t + 4) u_5' + (125t + 10) u_5 = 0.$$
- **T12 ($F_5$, order $3$):**
  $$t^2(125t^2 + 22t + 1)^3 F_5''' + (5859375t^7 + 3093750t^6 + 685125t^5 + 81444t^4 + 5481t^3 + 198t^2 + 3t) F_5'' + (1953125t^6 + 843750t^5 + 160875t^4 + 18076t^3 + 1287t^2 + 54t + 1) F_5' + (93750t^4 + 18000t^3 - 144t - 6) F_5 = 0.$$
- **T13 ($\Delta_5$, order $5$):** Leading term $t^5(125t^2 + 22t + 1)^2 D^5$; $D^0$ term $15625t^4 + 1250t^3 - 10t - 1$ (full 6 polynomials in `odes_prereg.json`).
- **T14 ($E_2$, order $3$):**
  $$t^2(125t^2 + 22t + 1)^2(15625t^2 + 500t - 1) E_2''' + (732421875t^7 + 246093750t^6 + 32484375t^5 + 2107500t^4 + 67689t^3 + 846t^2 - 3t) E_2'' + (244140625t^6 + 70312500t^5 + 7453125t^4 + 333500t^3 + 5355t^2 - 1) E_2' - 24 E_2 = 0.$$

---

## 4. Artifacts

- `PREDICTIONS.md` & `PREDICTIONS.sha256` (locked preregistration, unmodified)
- `phase2_check.py` (exact integer $q$-expansions, Newton series reversion, symbolic $\operatorname{Sym}^k$ + Heun derivation, singularity/exponent solver)
- `odes_prereg.json` & `series_prereg.json` (all 14 exact ODEs + $u_5$ Heun seed + 180-term exact integer series)
- `gen_cgmp_prereg.py` & `prereg_modular.txt` (C11+GMP formal proof input; `check_modular` -> `14/14 PROVED, 0 FAILED`)
- `run_pushforward_prereg.py` & `pushforward_results.jsonl` ($210/210$ pushforward words verified exact on $N = 155$ terms)
- `RESULTS.md` (this file)
