## Genus-2 Hyperelliptic Modular Bridge (`X_0(23)» and `X_0(31)») — 2027-01-01 EST

- **Workspace:** `/workspace/research/genus-two/» (see `GENUS_TWO.md»).
- **Models verified:**
  - $X_0(23)$: $Y^2 = H_{23}(x) = (x^3 - x + 1)(x^3 - 8x^2 + 3x - 7)$, $\operatorname{disc}(H_{23}) = 2^{12} \cdot 23^6$, $x = f_1/f_2$, $Y = \theta_q(x)/f_2$, $u_{23} = \eta(\tau)\eta(23\tau) = f_2^{1/2}$, $\delta^2 u_{23} = \frac{1}{2} R_{23}(x) u_{23}$ with $R_{23}(x) = -2(x^4 - 5x^3 + x^2 - 1) \in \mathbb{Q}[x]$ (zero finite poles, zero apparent singularities).
  - $X_0(31)$: $Y^2 = H_{31}(x) = (x^3 - 6x^2 - 5x - 1)(x^3 - 2x^2 - x + 3)$, $\operatorname{disc}(H_{31}) = 2^{12} \cdot 31^4$, $R_{31}(x) = -2(x^6 - 9x^5 + 25x^4 - 22x^3 - 9x^2 + 14x + 2)/(x - 2)^2$ (poles only at the two order-$3$ elliptic points $(2, \pm 3\sqrt{-3})$, local exponents $\{\frac{1}{3}, \frac{2}{3}\}$).
- **Universal $E_2$ law confirmed at genus $2$:** $W_\delta(E_2) = 4 (E_6 / f_2^3) \in K_N$ on both $X_0(23)$ and $X_0(31)$, so the apparent singularities of $E_2$ in $K_N\langle\delta\rangle$ are all $12$ zeros of $E_6$ on $X_0(23)$ and all $16$ zeros of $E_6$ on $X_0(31)$.
- **Formal & exact verification:**
  - **Core Lean 4.34.1** (`lean/HyperellipticOre.lean»): constructive non-square theorem for any $H \in \mathbb{Q}[x]$ with $H(0) < 0$ (`[propext, Quot.sound]», zero `Classical.choice»), `CoreField» for $K_{23}, K_{31}$ (`[propext, Quot.sound]»), `LeftOreAlgebra» + all-words pushforward for $K_{23}\langle\delta\rangle, K_{31}\langle\delta\rangle$ (`[propext, Classical.choice, Quot.sound]» via `EllipticOre.olean»); tampered square sextic `TL_bad_square_H.lean» rejected (exit 1).
  - **C11+GMP** (`check_modular.c» extended with `HYPERELLIPTIC_BASE» / `HYPERELLIPTIC_ODE»): `genus2_l23_l31.txt» **10/10 PROVED**; 5/5 tampers rejected (exit 1); regressions **9/9** `modular_odes», **14/14** `prereg_modular», **12/12** `heun_l5_l7», **9/9** `genus1_l11_l15».
  - **C′** (`proofs/genus2_identities.cprime»): **6/6 PASS (exit 0)**; 6/6 tampers (`T1»–`T6») rejected (exit 1).
