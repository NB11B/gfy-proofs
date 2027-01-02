# Research Log Entry — M10–M11 Spectral and Koopman Bridge

**Date:** 2027-01-01 EST  
**Folder:** `/workspace/research/m11-spectral/`  
**Main write-up:** `M11_SPECTRAL.md`  
**Exact computations:** `compute_exact.py` (SymPy, exit `0`, zero decimals)  
**Formal proofs:**
- `proofs/M11Spectral.lean` (Core Lean 4.34.1, zero imports, zero Mathlib, zero `sorry`, zero `Classical.choice`, exit `0`) + tampered `proofs/tampered/TL_bad_spectral.lean` (exit `1`).
- `proofs/m11_spectral_checks.cprime` (C′ `--legacy-reduced`, 8/8 checks S1–S8 pass, exit `0`) + 6 tampered copies `proofs/tampered/TS1`–`TS6` (all 6 exit `1`).

## Summary of Findings
- **M10–M11 bridge established:** M11's jump $J$ (and $CJ$) arises on the M10 transfer/Koopman side from two exact mechanisms:
  1. **Substochastic iterate limit $\mathrm{Lim} \circ \mathrm{M10}^\infty$ when the spectral gap at $\lambda = 1$ collapses:** Every finite rational substochastic matrix $M$ satisfies $M^n - P_1 = (M - P_1)^n$ (`spectral_error_pow`, `[proved: Lean 4]`), giving geometric convergence and exact rational $S(\infty) = \mathbf{1}^\top P_1 \mu_0 \in \mathbb{Q}$ (residue at $z = 1$ of $\mathbf{1}^\top (I - zM)^{-1} \mu_0$). Passing to an infinite-state computable substochastic transfer operator $\mathcal{L}_U$ for a prefix-free universal Turing machine yields $S_U(\infty) = \inf_n \langle \mathbf{1}, \mathcal{L}_U^n \mu_0 \rangle = 1 - \Omega_U$ and $E_U(\infty) = \Omega_U$ `[literature: Chaitin 1975]`, crossing Wall W3 because no computable modulus of convergence exists (`modulus_gives_rapid_cauchy`, `[proved: Lean 4]`).
  2. **Symbolic dynamics SFT $\to$ Sofic $\to$ Effective:** SFT and sofic shifts both have rational Artin–Mazur zeta functions $\zeta(z) \in \mathbb{Q}(z)$ and Perron spectral radii $\rho \in \mathbf{Alg} \subset \mathbf{Comp}$ (no jump at SFT $\to$ sofic; verified on full $2$-shift, golden mean, $3$-state Perrin SFT, $7$-state SFT, and even shift `[computed-exact: C′ S1–S4]`). Passing to effective ($\Pi^0_1$) $1$D subshifts (or $2$D $\mathbb{Z}^2$ SFTs) takes the monotone infimum $\rho(X_F) = \inf_N \rho(A_N)$, crossing Wall W3 to right-c.e. reals ($CJ$) `[literature: Hochman–Meyerovitch 2010]`.
- **Spectral meaning of $C$:** Complementary Koopman projection $C(P) = I - P$ ($C^2 = \mathrm{id}$, preserves idempotence, De Morgan commutation with monotone limits gives $CJ = JC$ and swaps $\Sigma^0_n \leftrightarrow \Pi^0_n$, explaining why Paper IV's survival probability is $\Omega^R$ while discrete open-escape survival is $1 - \Omega_U$).
- **Adler / flux-routing counterexample:** Concrete $3 \times 3$ substochastic matrices $M_1, M_2$ have identical $\det(I - zM) = 1 - \frac{7}{4}z + \frac{5}{6}z^2 - \frac{1}{12}z^3$ yet $S_1(\infty) = \frac{7}{8} \ne \frac{5}{8} = S_2(\infty)$ (`[proved: Lean 4 (zero axioms) + C′ S7]`). Survival depends on the spectral projection $P_1$ (flux routing), not eigenvalues alone.
- **Caveat:** A single $\mathrm{Lim} \circ \mathrm{M10}^\infty$ reaches only level $1$ ($J$ / $CJ$, degree $\le \mathbf{0}'$); higher rungs ($J^2$–$J^4$ in Paper IV) require iterated limits ($\liminf$/$\limsup$) or oracle-relative operators.
