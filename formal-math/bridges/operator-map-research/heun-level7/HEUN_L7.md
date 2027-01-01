# Heun C′ / C11+GMP Proofs ($\Gamma_0(5)$ & $\Gamma_0(7)$) and Preregistered Level-$7$ Test (`HEUN_L7.md`)

**Workspace:** `/workspace/research/heun-level7/`  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact fractions and symbolic forms only — zero decimals. No Mathlib used anywhere.

---

## 1. Goal A — Heun 4-Singular-Point Base Support in C′ and C11+GMP

### 1.1 Extension Implemented
Both `/workspace/cprime-compiler/proofs/check_modular.cprime` (compiled with `/workspace/cprime-compiler/bin/cprime --legacy-reduced`) and `/workspace/research/cgmp-proofs/check_modular.c` (compiled with `gcc -std=c11 -O2 -Wall -Wextra -Werror`) were extended with a `HEUN` block verifier (`check_heun`):
- **Input:** `HEUN <name> <a1> 2` with `REC_P`, `REC_0`, `REC_M` (the claimed $3$-term recurrence polynomials $R_+(n) a_{n+1} + R_0(n) a_n + R_-(n) a_{n-1} = 0$ in $\mathbb{Q}[n]$) and `COEFF 0/1/2` ($c_0(t), c_1(t), c_2(t)$).
- **All-$n$ Proof Method `[proved]`:**
  1. Checks genuinely $4$ distinct regular singular points: $c_2(0) = 0$, $\deg(c_2) = 3$, $\deg(c_1) \le 2$, $\deg(c_0) \le 1$, $p_{21} \ne 0$, $p_{23} \ne 0$, and discriminant $p_{22}^2 - 4 p_{21} p_{23} \ne 0$.
  2. Checks non-vanishing of the leading recurrence coefficient $P_+(n) = (n+1)(p_{21} n + p_{10})$ for all integers $n \ge 0$ ($\gamma = p_{10}/p_{21} \notin \mathbb{Z}_{\le 0}$), so the $3$-term recurrence uniquely determines $a_n$ for all $n \ge 1$ from $a_0 = 1, a_{-1} = 0$.
  3. Extracts $(P_+(n), P_0(n), P_-(n)) \in \mathbb{Q}[n]^3$ directly from $(c_2, c_1, c_0)$ and verifies exact polynomial proportionality $(P_+, P_0, P_-) \sim (R_+, R_0, R_-)$ in $\mathbb{Q}[n]$ via the three cross-product identities $P_+ R_0 - P_0 R_+ \equiv 0$, $P_+ R_- - P_- R_+ \equiv 0$, $P_0 R_- - P_- R_0 \equiv 0$.
  4. Verifies the $n = 0$ boundary condition $P_+(0) a_1 + P_0(0) = 0$ and $R_+(0) a_1 + R_0(0) = 0$.
  5. Exports $A = -c_1/c_2$ and $B = -c_0/c_2$ to `check_module_ode`, which proves every $\operatorname{Sym}^k$ / gauge-transformed target ODE identically over $\mathbb{Q}(t)$ for all $n \ge 0$.

### 1.2 Proof Results (`heun_l5_l7.txt`)
- **Both `check_modular_cprime` and `check_modular`:** `SUMMARY: 12/12 PROVED, 0 FAILED`.
  - **$\Gamma_0(5)$ (5/5 PROVED):** `u5_G05` (`HEUN`), `T12_G05_F5` (`order=3, k=2`), `T13_G05_Delta5` (`order=5, k=4`), `T14_G05_E2` (`order=3, k=2`), `Sigma1_G05` (`inhom_order=3, RHS=-1, hom_order=4`).
    - Exact $3$-term recurrence of $u_5(t_5)$ ($a_0 = 1, a_1 = -\tfrac{5}{2}$):
      $$4(n+1)^2 a_{n+1} + (88n^2 + 44n + 10) a_n + 125(2n-1)^2 a_{n-1} = 0 \qquad (\forall n \ge 0).$$
  - **$\Gamma_0(7)$ (7/7 PROVED):** `u7_G07` (`HEUN`), `L7_T1_F7` (`order=3, k=2`), `L7_T2_Delta7` (`order=4, k=3`), `L7_T3_b7` (`order=4, k=3`), `L7_T4_E4` (`order=5, k=4`), `L7_T5_E2` (`order=3, k=2`), `Sigma1_G07` (`inhom_order=3, RHS=-1, hom_order=4`).
    - Exact $3$-term recurrence of $u_7(t_7)$ ($a_0 = 1, a_1 = -\tfrac{7}{3}$):
      $$9(n+1)^2 a_{n+1} + (117n^2 + 78n + 21) a_n + 49(3n-1)^2 a_{n-1} = 0 \qquad (\forall n \ge 0).$$
- **Zero regressions:** Original `modular_odes.txt` (`9/9 PROVED`) and `prereg_modular.txt` (`14/14 PROVED`) continue to pass identically on both checkers.
- **Tamper controls (`run_heun_tamper_tests.py`):** **`20/20` tampered runs REJECTED** ($10/10$ distinct mutations $\times$ $2$ checkers: perturbed `a1`, `REC_0`, `REC_M`, `REC_P`, Heun accessory parameter, `T12` $c_0$, `L7_T5` $c_0$, degenerate $p_{23} = 0$, and zero-discriminant singular points).

### 1.3 Conditional Literature Dependencies
The C′ / C11+GMP proofs establish unconditionally that the unique holomorphic-at-$0$ power series solution ($a_0 = 1$) of each $3$-term Heun recurrence satisfies the Heun ODE and that every target expression in its symmetric-power differential module satisfies its exact minimal ODE for **all $n \ge 0$**. Identifying those power series with the modular $q$-expansions rests on:
- **$\Gamma_0(5)$ `[literature: Beukers 1983, Zagier 2009, Maier 2009]`:** $u_5(t_5) = (\Delta(\tau)/t_5)^{1/12}$ satisfies $4t(125t^2+22t+1)u_5'' + (1000t^2+132t+4)u_5' + (125t+10)u_5 = 0$ (also `[verified N=178]` by exact $q$-reversion), together with the modular identities $F_5 = (125t^2+22t+1)^{1/2}u_5^2$, $\Delta_5 = t u_5^4$, $E_2 = (125t^2+22t+1)^{1/2}(u_5^2 + 12 t u_5 u_5')$.
- **$\Gamma_0(7)$ `[literature: Maier 2009, Zagier 2009]`:** $u_7(t_7) = (\Delta(\tau)/t_7)^{1/12}$ satisfies $9t(49t^2+13t+1)u_7'' + (1029t^2+195t+9)u_7' + (196t+21)u_7 = 0$ (also `[verified N=178]` by exact $q$-reversion), together with the modular identities $F_7 = P_7^{2/3}u_7^2$, $\Delta_7 = t u_7^3$, $b_7 = u_7^3$, $E_4 = P_7^{1/3} Q_2 u_7^4$, $E_2 = P_7^{2/3}(u_7^2 + 12 t u_7 u_7')$ (`[verified N=180]`).

---

## 2. Goal B & C — Level-$7$ Preregistration, Scoring & Pushforward

- **Preregistration hash:** `6661c159b9eaaaad5bf7e49e3b2cda96fc9673335624dbcfc739dd78f1dacadb` (`PREDICTIONS_L7.md`, locked `2027-01-01 02:44:11 PM EST`, verified unmodified).
- **Score:** **$6/6$ HIT** (L7-Seed + L7-T1..T5). Full details in `RESULTS_L7.md`.
- **Pushforward words:** **$74/75$** exact passes in `pushforward_level7.jsonl` (`15/15` on $F_7, \Delta_7, b_7, E_2$; `14/15` on $E_4$ with `["Fix:Jq_1/2"]` timing out in `engine_general.py`'s symbolic `sp.cancel` on the degree-$24$ leading term, while $(1 - J_{q,1/2})g = E_4$ is verified exact on $N = 155$ terms).

---

## 3. Artifacts

- `/workspace/cprime-compiler/proofs/check_modular.cprime` & `check_modular_cprime` (extended with `HEUN`)
- `/workspace/research/cgmp-proofs/check_modular.c` & `check_modular` (extended with `HEUN`)
- `/workspace/research/heun-level7/PREDICTIONS_L7.md` & `PREDICTIONS_L7.sha256` (locked preregistration)
- `/workspace/research/heun-level7/phase2_level7.py`, `odes_level7.json`, `series_level7.json`
- `/workspace/research/heun-level7/gen_heun_proofs.py`, `heun_l5_l7.txt`, `run_heun_tamper_tests.py`
- `/workspace/research/heun-level7/run_pushforward_level7.py`, `pushforward_level7.jsonl`
- `/workspace/research/heun-level7/RESULTS_L7.md`, `HEUN_L7.md`
