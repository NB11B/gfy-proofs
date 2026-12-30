import SubspaceBridge.Core
import SubspaceBridge.Tightenings
import SubspaceBridge.DTBRBridge
import SubspaceBridge.Expansions

/-!
# SubspaceBridge

Top-level aggregator for the Lean 4 bridge between:
* N. J. Bocker, "Geometric Decomposition of Infinitesimal Motion: Evolving Spectral
  Subspaces on the Grassmann Manifold" (The Leibniz–Bocker Framework, 2025),
* `gfy-proofs` DTBR shadow-operator constructions (`AdapterTetrahedron.lean`,
  `GraphHolonomyMaster.lean`, `mix_mid_commute_and_boundary.lean`),
* Real quantum density matrices, projective measurements, and Kato/Heisenberg commutator
  evolution, and
* The recursion layer (power iteration and Oja's rule).

Lean 4.34.1, Mathlib d13f23b. Zero `sorry`, zero `native_decide`, standard axioms only.
-/
