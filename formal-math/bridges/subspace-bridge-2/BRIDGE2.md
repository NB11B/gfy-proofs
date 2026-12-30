# Subspace Bridge 2 — Frontier Proofs

Standalone Lean 4.34.1 / Mathlib `d13f23b` extension of the subspace bridge.
Its Lean modules import only Mathlib and each other.

## Files & Theorem Counts

| File | Public Theorems | Scope |
|---|---:|---|
| `SubspaceBridge2/Base.lean` | 18 | Orthogonal projectors, frames, Frobenius & chordal geometry, 4-block Pythagoras |
| `SubspaceBridge2/PowerSubspaceIter.lean` | 14 | Priority 1: General Fin n power iteration & Gr(k,n) subspace iteration |
| `SubspaceBridge2/Perturbation.lean` | 14 | Priority 2: Davis-Kahan sin-Theta Frobenius bound, continuity, Sylvester tangent & conditional quadratic remainder bound |
| `SubspaceBridge2/GeometricPhase.lean` | 30 | Priority 3: Complex Bargmann/Pancharatnam phase, real Z_2 holonomy, DTBR Delta^3 & pairProj4 loops |
| `SubspaceBridge2/ComplexShadows.lean` | 16 | Priority 4: Complex Hermitian projector/coherence core & ClassicalShadows.lean Pauli bridge |
| **Total** | **92** | **Zero sorry, zero warnings, standard axioms only** |

## Verification

Run `python3 verify_bridge.py` from this directory.
It compiles `SubspaceBridge2.lean` and `AuditAxioms.lean`, checks zero `sorry`/`admit`/`native_decide`/custom axioms, verifies every theorem depends only on `{propext, Classical.choice, Quot.sound}`, and verifies every `Proved bridge` / `Created bridge` entry in `bridge_links.json` against real compiled Lean theorem names.

## Modeling Choices

- Standalone directory formal-math/bridges/subspace-bridge-2/; its Lean modules import only Mathlib and each other.
- Real symmetric matrices are parameterized in explicit spectral form C = U * diag(lam) * U^T with orthogonal U (U^T U = I, U U^T = I) rather than invoking the abstract Mathlib spectral theorem inside every bound; all algebraic/analytic conclusions hold for any real symmetric matrix via its eigenbasis.
- Subspace iteration tracks the exact orthogonal projector P_m = W_m (W_m^T W_m)^{-1} W_m^T onto span(C^m V_0), which equals the projector produced by QR/Gram-Schmidt orthogonal iteration at every step.
- Conditional quadratic remainder bound: Under the separation delta > 0 between the leading k eigenvalues of C and its remaining eigenvalues, the explicit linear map H |-> X_H = sylvesterSol U lam hk H is the unique off-diagonal solution to [C, X_H] = [P, H] and is symmetric for symmetric H. projector_frechet_quadratic_bound assumes a given orthogonal projector P' that commutes with C + H. If, in addition, ||P' - P||_F^2 <= (8 / delta^2) * ||H||_F^2, then ||P' - P - X_H||_F <= (sqrt(160) / delta^2) * ||H||_F^2. The theorem does not prove existence of such a P', nor does it prove unconditional Fréchet differentiability of the spectral-projector map. The bound is derived from the projector equation and the Sylvester equation (no complex contour integration).
- DTBR tetrahedron geometric-phase links use exact normalized centered simplex vertices in (I - J_4/4) R^4 and exact rank-1 antisymmetric edge-mode kernels of pairProj4; existing DTBR Lean files do not discuss geometric phase, so these are labeled Created bridge.
- ClassicalShadows.lean definitions (pauli, sgn, proj, wt, cexp, snap) are copied verbatim into SubspaceBridge2/ComplexShadows.lean to keep this directory standalone.

## Perturbation Bounds

- Davis–Kahan: For real symmetric matrices C = U diag(lam) U^T and C' = V diag(mu) V^T with orthogonal U and V, let P and P' be their leading k spectral projectors. If delta > 0 and delta <= |lam_i - mu_j| for every i < k <= j, then davis_kahan_frob proves chordalDist(P, P') <= frobNorm(C - C') / delta. Consequently, if a sequence C'_m converges to C in Frobenius norm while maintaining a uniform separation delta > 0, the corresponding leading projectors converge to P in chordal distance (projector_continuous_under_gap).
- Fréchet remainder: Under the separation delta > 0 between the leading k eigenvalues of C and its remaining eigenvalues, the explicit linear map H |-> X_H = sylvesterSol U lam hk H is the unique off-diagonal solution to [C, X_H] = [P, H] and is symmetric for symmetric H. projector_frechet_quadratic_bound assumes a given orthogonal projector P' that commutes with C + H. If, in addition, ||P' - P||_F^2 <= (8 / delta^2) * ||H||_F^2, then ||P' - P - X_H||_F <= (sqrt(160) / delta^2) * ||H||_F^2. The theorem does not prove existence of such a P', nor does it prove unconditional Fréchet differentiability of the spectral-projector map.

## Open Frontier

- Packaging `projector_frechet_quadratic_bound` as a Mathlib `HasFDerivAt` on the open set of gapped symmetric matrices (requires existence of the perturbed spectral projector `P'` for small `‖H‖_F`, e.g., via implicit function theorem or Riesz contour integral).
- Arbitrary-length `m`-gon Bargmann loops and continuous Berry-connection limit.
- Multi-qubit (`n`-qubit) complex Clifford shadows and complex Hermitian Davis–Kahan perturbation bounds.
