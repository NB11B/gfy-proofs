# Subspace Bridge: Leibniz–Bocker Framework ↔ DTBR ↔ Quantum Math ↔ Recursion

**Toolchain:** Lean 4.34.1, Mathlib `d13f23b` (prebuilt in `/workspace/gln-verify/repo`).  
**Verification:** 114 public theorems across 4 modules, zero `sorry`, zero `native_decide`, zero custom axioms — all 114 audited via `#print axioms` (`propext`, `Classical.choice`, `Quot.sound` only).  
**Primary reference (cited and paraphrased; copyrighted):** N. J. Bocker, *"Geometric Decomposition of Infinitesimal Motion: Evolving Spectral Subspaces on the Grassmann Manifold (The Leibniz–Bocker Framework)"*, 2025.  
**Connected codebase:** `gfy-proofs` (`AdapterTetrahedron.lean`, `GraphHolonomyMaster.lean`, `mix_mid_commute_and_boundary.lean`) and `operator-map-recursion/`.

---

## 1. Files & Verification

| File | Role | Public Theorems |
| --- | --- | ---: |
| `SubspaceBridge/Core.lean` | Orthogonal projectors `P = E Eᵀ`, Pythagorean decomposition, empirical covariance `E[α_i²] = λ_i`, real density matrix `ρ = C / tr(C)`, coherence `ρ_k = tr(P_k ρ)`, expected residual share `1 - ρ_k` | 42 |
| `SubspaceBridge/Tightenings.lean` | Formalized tightenings and explicit counterexamples for all 6 flagged issues in the paper | 20 |
| `SubspaceBridge/DTBRBridge.lean` | `J₄ / 4`, `ω`-conservation = residual confinement, `S₄` swaps & `leakyOp`, `pair2Mat4 / 2` rank-3 projectors, `k64 = J₄/4` vs `k48`, holonomy/non-commutativity, and `mixMid01` spectral decomposition | 27 |
| `SubspaceBridge/Expansions.lean` | Grassmann chordal distance metric, Determination-map quotient `Gr(k,n) = Frame / O(k)`, Kato/Heisenberg commutator evolution `Ṗ = [K, P]`, Sylvester `[C, Ṗ] = [P, Ċ]`, power iteration convergence, and Oja's rule | 25 |
| `SubspaceBridge.lean` | Top-level aggregator (ready to merge into `formal-math/bridges`) | — |
| `AuditAxioms.lean` | `#print axioms` audit for all 114 public theorems | — |
| `bridge_links.json` | Machine-checked link manifest tying each claim to its Lean theorem(s) | — |
| `compile.sh` | Incremental compiler using prebuilt Mathlib `.olean`s (never runs full `lake build`) | — |
| `verify_bridge.py` | Automated checker: forbidden tokens, theorem existence, build, and axiom audit | — |

Run the full check:
```bash
python3 verify_bridge.py
```

---

## 2. Modeling Choices (Grok Bot's Choices, Not in the Papers)

1. **Finite-window empirical expectation:** Sliding-window expectations are modeled as uniform averages over `Fin K` (`empCov φ = (K : ℝ)⁻¹ • ∑ s, outerProd (φ s)`), matching §2.2's empirical estimator without measure-theoretic overhead.
2. **Real density matrices:** Modeled as `Matrix (Fin n) (Fin n) ℝ` satisfying `PosSemidef ρ ∧ trace ρ = 1`. Complex phases are not modeled here; this captures the real-symmetric sector of quantum states.
3. **Real lift of DTBR operators:** `gfy-proofs` defines `DTBR4` over `Int` and `BaryState` over `Q`. Here `J4Proj`, `pairProj4`, `swap01/12/23`, `leakyOp4`, and `mixMid01Mat` are lifted to `Matrix (Fin 4) (Fin 4) ℝ` and `Fin 4 → ℝ`, with explicit scaling identities matching `k4CentroidScaled` (`×4`) and `centroid64` (`×64`).
4. **Effective dimensionality diagnostic:** Participation ratio `PR(λ) = (∑ λ_i)² / ∑ λ_i²` and quantum purity `tr(ρ²) = 1 / PR(λ)` are used to witness that equal `ρ_k` and zero curvature do not determine effective dimensionality.
5. **Closed-form `2×2` regularity:** Theorem 4.3 is proved in closed form for `2×2` symmetric matrices via `topProj2` rather than general `N×N` Riesz contour integration (listed under Frontier).

---

## 3. Link Inventory (Honest Labels)

### Proved Bridges
| ID | Link | Key Lean Theorems |
| --- | --- | --- |
| `LB-Q-01` | Nonzero real PSD covariance `C` has `tr(C) > 0`, and `ρ = C / tr(C)` is a real density matrix | `Core.posSemidef_trace_pos_of_ne_zero`, `Core.densityOfCov_isDensityMatrix` |
| `LB-Q-02` | Coherence `ρ_k` equals Born-rule probability `tr(P_k ρ) ∈ [0, 1]`; expected residual share equals `tr((I - P_k) ρ) = 1 - ρ_k` | `Core.coherence_eq_born_prob`, `Core.residual_share_eq_one_sub_coherence`, `Core.coherence_mem_Icc`, `Core.empCov_expected_residual_share` |
| `LB-CORE-01` | Orthogonal decomposition `φ = E a + r`, Pythagorean identity `‖r‖² = ‖φ‖² - ‖a‖²`, and `E[α_i²] = λ_i` | `Core.frame_decomp_pythagoras`, `Core.orthProj_pythagoras`, `Core.empCov_eigen_expected_sq_coord` |
| `LB-DTBR-01` | `J₄ / 4` is the rank-1 centroid orthogonal projector `u uᵀ` and a pure real density matrix; matches `k4CentroidScaled` & `centroid64` | `DTBRBridge.J4Proj_isOrthProj`, `DTBRBridge.J4Proj_trace`, `DTBRBridge.J4Proj_isDensityMatrix`, `DTBRBridge.J4Proj_matches_k4CentroidScaled`, `DTBRBridge.J4Proj_matches_centroid64` |
| `LB-DTBR-02` | Any `ω`-conserving move (including `S₄` swaps) has its increment 100% in the residual `(I - J₄/4) ℝ⁴`; `leakyOp` leaks `1/4` into the centroid | `DTBRBridge.omega_conserving_increment_in_residual`, `DTBRBridge.swap01_increment_in_residual`, `DTBRBridge.leakyOp4_nonzero_centroid_projection` |
| `LB-DTBR-03` | Pairwise averaging matrices `pair2Mat4 / 2` are rank-3 orthogonal projectors `I - (1/2)(e_i - e_j)(e_i - e_j)ᵀ`; `k64 = J₄/4`, `k48` non-idempotent, adjacent pairs non-commuting, disjoint pairs commuting | `DTBRBridge.pairProj4_isOrthProj`, `DTBRBridge.pairProj4_trace`, `DTBRBridge.k64_eq_J4Proj`, `DTBRBridge.k48_not_idempotent`, `DTBRBridge.pairProj4_noncomm_adjacent`, `DTBRBridge.pairProj4_comm_disjoint` |
| `LB-DTBR-04` | `mixMid01Mat p = P_{01} + ((p-2)/p)(I - P_{01})` explains universal commutation (`p, q ≠ 0`), projector collapse (`p = 2`), and `swap01` reflection (`p = 1`) | `DTBRBridge.mixMid01Mat_spectral`, `DTBRBridge.mixMid01Mat_comm`, `DTBRBridge.mixMid01Mat_two_eq_pairProj`, `DTBRBridge.mixMid01Mat_one_eq_swap01` |
| `LB-TIGHT-01` | Essential spectral gap is `λ_k > λ_{k+1}`: §2.4 (`i < k`) fails on `diag(3,1,1)`, while any boundary gap `λ_i > μ > λ_j` (`i < k ≤ j`) uniquely determines `P_k` (even with internal degeneracies) | `Tightenings.section24_gap_not_sufficient_for_unique_subspace`, `Tightenings.boundary_gap_unique_top_projector` |
| `LB-TIGHT-02` | `P = E Eᵀ` is `O(k)`-gauge invariant; Appendix A.2 violates `E₂ᵀ Ė₂ = 0` on `diag(3,1,0)`, while horizontal projection `(I - P) Ė` satisfies `Eᵀ Ė_hor = 0` with identical `Ṗ` | `Tightenings.frameProj_gauge_invariant`, `Tightenings.frame_deriv_inblock_cancels`, `Tightenings.appendix_A2_violates_horizontal_condition` |
| `LB-TIGHT-04` | Concentration holds in expectation (Markov bound), not per increment (`K - 1` copies of `e₀` + 1 of `e₁` gives `ρ₁ = (K-1)/K → 1` with one 100%-residual increment) | `Tightenings.concentration_fails_per_increment`, `Tightenings.markov_residual_fraction` |
| `LB-TIGHT-06` | Closed-form `2×2` projector `topProj2` is differentiable wherever `C(t)` is differentiable with `Δ > 0`; counterexample `[[1, |t|], [|t|, 0]]` has `Δ ≥ 1` and is a.e. differentiable yet `P(t)` is not differentiable at `0` | `Tightenings.topProj2_eigen`, `Tightenings.topProj2_differentiableAt`, `Tightenings.ae_diff_cov_not_diff_proj` |

### Analogies with Proved Separating Facts
| ID | Claim & Separating Fact | Key Lean Theorems |
| --- | --- | --- |
| `LB-TIGHT-03` | §2.8 equates `max θ_i` with Grassmann geodesic distance `√(∑ θ_i²)` and §2.8.1 writes `arccos ⟨e₁(t), e₁(t+Δt)⟩`. Proved: `max(θ₁, θ₂) < √(θ₁² + θ₂²)` whenever `θ₁, θ₂ > 0`, and `arccos ⟨e, -e⟩ = π ≠ 0` despite `(-e)(-e)ᵀ = e eᵀ` (requires `|⟨e, f⟩|`). | `Tightenings.max_angle_lt_geodesic_k2`, `Tightenings.rank1_sign_flip_needs_abs` |
| `LB-TIGHT-05` | Theorems 10.1 & 12.1 claim coherence and curvature fully characterize effective dimensionality. Proved: static spectra `(5,1,1,1)` and `(3,3,2,0)` share `ρ₂ = 3/4` and zero curvature, yet have participation ratios `16/7 ≠ 32/11` and quantum purities `7/16 ≠ 11/32`. | `Tightenings.spectralPurity_eq_trace_sq`, `Tightenings.coherence_does_not_determine_effective_rank` |

### Created Bridges (Expansions)
| ID | Link | Key Lean Theorems |
| --- | --- | --- |
| `LB-EXP-01` | Grassmann chordal distance `d_chord(P, Q) = √((1/2)‖P - Q‖_F²)` is a gauge-invariant metric, equals `√((tr P + tr Q)/2 - tr(P Q))`, and equals `sin(arccos |⟨u, v⟩|)` in rank 1 | `Expansions.chordalSq_orthProj`, `Expansions.chordalDist_rank1_eq_sin_arccos`, `Expansions.chordalDist_triangle` |
| `LB-EXP-02` | Determination-map quotient: `frameProj E₁ = frameProj E₂ ↔ ∃ Q ∈ O(k), E₂ = E₁ Q`, so a readout on orthonormal `k`-frames factors through `Gr(k, n)` iff it is `O(k)`-invariant | `Expansions.frameProj_eq_iff_orth_orbit`, `Expansions.factor_through_grassmann_iff_orth_invariant` |
| `LB-EXP-03` | Kato/Heisenberg commutator evolution: any projector tangent `Ṗ` is off-diagonal (`P Ṗ P = 0`) and satisfies `Ṗ = [K, P]` for skew-symmetric `K = [Ṗ, P]`; differentiating `[C, P] = 0` gives Sylvester `[C, Ṗ] = [P, Ċ]` | `Expansions.projTangent_off_diagonal`, `Expansions.katoGenerator_skew`, `Expansions.kato_commutator_evolution`, `Expansions.sylvester_commutator_identity` |
| `LB-EXP-04` | Recursion layer: `2×2` power iteration converges geometrically at rate `(l₁/l₀)^{2m}` in both Rayleigh quotient and Grassmann chordal distance; general-`n` Oja update is tangent-orthogonal on `S^{n-1}` and fixes all unit eigenvectors | `Expansions.powerIter_rayleigh_error`, `Expansions.powerIter_rayleigh_tendsto`, `Expansions.powerIter_chordalSq_tendsto`, `Expansions.ojaStep_tangent_orth`, `Expansions.ojaStep_fixed_point_of_unit_eigen` |

### Frontier (Unformalized)
- `LB-FRONTIER-01`: General `N × N` Kato `C¹` perturbation theory (Riesz resolvent contour integral).
- `LB-FRONTIER-02`: Global Riemannian Grassmannian exponential map and continuous closed-loop parallel-transport holonomy (Berry phase).
- `LB-FRONTIER-03`: General `N × N` non-diagonal power iteration and stochastic Oja convergence with decaying step sizes `η_t`.

---

## 4. Note on `AdapterTetrahedron.tripleFace23`

In `gfy-proofs/formal-math/dtbr_core_spine/AdapterTetrahedron.lean`, `tripleFace23 s = ⟨2 * ω(s), ω(s), 0, 0⟩`, so `ω(tripleFace23 s) = 3 * ω(s)`. It is therefore **not** `ω`-conserving (unless `ω(s) = 0`) and is intentionally excluded from the `ω`-conserving residual-confinement theorem, which applies to `swap01`, `swap12`, `swap23`, `pairProj4`, and any general `ω`-conserving map.
