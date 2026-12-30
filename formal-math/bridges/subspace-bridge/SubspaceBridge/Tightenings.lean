import SubspaceBridge.Core
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SubspaceBridge.Tightenings

Formalizes the tightened statements and explicit counterexamples for the six issues
flagged in N. J. Bocker, "Geometric Decomposition of Infinitesimal Motion: Evolving
Spectral Subspaces on the Grassmann Manifold" (2025):

1. **Essential spectral gap (§2.4 vs A3):** §2.4 states `λ_i - λ_{i+1} ≥ ε` only for
   `i = 1, ..., k - 1`, omitting the boundary gap `λ_k - λ_{k+1}`. We give an explicit
   `ℝ³` counterexample showing §2.4 does not uniquely determine the top-2 subspace, and
   prove in full generality (any `n, k`, allowing internal degeneracies `λ_1 = ... = λ_k`)
   that the boundary gap `λ_i > λ_j` (`i < k ≤ j`) uniquely determines the top-`k`
   projector `P_k` as the unique maximizer of `tr(P C)`.
2. **Projector gauge invariance & Appendix A.2 (§3.2, A.2):** The A.2 eigenvector derivative
   formula includes in-block rotations that violate `E_kᵀ Ė_k = 0` for `k > 1` (explicit
   `3 × 3`, `k = 2` witness). Passing to the projector `P = E Eᵀ` (or taking the horizontal
   projection `(I - P) Ė`) cancels all skew-symmetric in-block rotations identically.
3. **Principal angles vs geodesic distance & rank-1 sign flip (§2.8, §2.8.1):** For `k > 1`,
   `max θ_i` is strictly smaller than the Grassmann geodesic distance `√(∑ θ_i²)` whenever
   at least two principal angles are positive. For `k = 1`, `arccos ⟨e, -e⟩ = π ≠ 0` even
   though `e` and `-e` span the same 1D subspace, so `arccos |⟨e, f⟩|` is required.
4. **Concentration holds in expectation, not per increment (Prop. 4.1, A.1):** Explicit
   family of `K`-increment windows in `ℝ²` with coherence `ρ_1 = (K - 1) / K → 1` where
   one increment has 100% residual energy, alongside a rigorous finite-window Markov bound.
5. **Coherence and curvature do not determine effective dimensionality (Thms. 10.1, 12.1):**
   Explicit `ℝ⁴`, `k = 2` spectra with identical `ρ_2 = 3/4` (and zero curvature) but
   distinct participation ratios (`16/7 ≠ 32/11`) and quantum purities (`7/16 ≠ 11/32`).
6. **Differentiability under A4 vs `C¹` (Thm. 4.3):** Closed-form `2 × 2` leading
   eigenprojector `P(t)`: proved differentiable whenever `C(t)` is differentiable and has
   positive spectral gap `Δ(t) > 0`, paired with an explicit counterexample where `C(t)`
   has uniform spectral gap `≥ 1` and is differentiable everywhere except `t = 0` (a.e.),
   yet `P(t)` is not differentiable at `t = 0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge.Tightenings

open Matrix Finset SubspaceBridge.Core
open scoped BigOperators

/-! ## 1. Essential spectral gap: `λ_k - λ_{k+1}` vs §2.4 -/

/-- Counterexample to §2.4's gap condition (`i = 1, ..., k - 1`): in `ℝ³` with `k = 2`,
`C = diag(3, 1, 1)` satisfies `λ₀ - λ₁ = 2 > 0`, yet admits two distinct orthonormal
top-2 eigenframes with distinct projectors. -/
theorem section24_gap_not_sufficient_for_unique_subspace :
    let lam : Fin 3 → ℝ := ![3, 1, 1]
    let topLam : Fin 2 → ℝ := ![3, 1]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let E1 : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![0, 0]]
    let E2 : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 0], ![0, 1]]
    lam 0 - lam 1 ≥ 2 ∧
    IsFrame E1 ∧ IsFrame E2 ∧
    C * E1 = E1 * Matrix.diagonal topLam ∧
    C * E2 = E2 * Matrix.diagonal topLam ∧
    frameProj E1 ≠ frameProj E2 := by
  intro lam topLam C E1 E2
  refine ⟨by norm_num [lam], ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsFrame; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [E1, Matrix.transpose, Matrix.one_apply, Fin.sum_univ_three]
  · unfold IsFrame; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [E2, Matrix.transpose, Matrix.one_apply, Fin.sum_univ_three]
  · ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [C, E1, lam, topLam, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [C, E2, lam, topLam, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    rw [frameProj, frameProj, Matrix.mul_apply, Matrix.mul_apply] at h11
    simp [E1, E2, Matrix.transpose, Fin.sum_univ_two] at h11

/-- Helper: for any orthogonal projector `Q`, every diagonal entry satisfies `0 ≤ Q i i ≤ 1`. -/
theorem orthProj_diag_mem_Icc {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthProj Q)
    (i : Fin n) : 0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have h1 : 0 ≤ Q i i := posSemidef_diag_nonneg (orthProj_posSemidef hQ) i
  have h2 : 0 ≤ (1 - Q) i i := posSemidef_diag_nonneg (orthProj_posSemidef (orthProj_complement hQ)) i
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h2
  exact ⟨h1, by linarith⟩

/-- Helper: if an orthogonal projector `Q` has `Q i i = 0`, its `i`-th row and column vanish. -/
theorem orthProj_eq_zero_of_diag_eq_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthProj Q) {i : Fin n} (hii : Q i i = 0) :
    ∀ j : Fin n, Q j i = 0 ∧ Q i j = 0 := by
  have hsum : ∑ j : Fin n, (Q j i) ^ 2 = 0 := by
    have hsq := congrFun (congrFun hQ.2 i) i
    simp only [Matrix.mul_apply] at hsq
    rw [hii] at hsq
    have hsym : ∀ j, Q i j = Q j i := fun j => by
      have := congrFun (congrFun hQ.1 j) i
      simpa [Matrix.transpose] using this
    calc
      ∑ j : Fin n, (Q j i) ^ 2 = ∑ j : Fin n, Q i j * Q j i := by
        refine Finset.sum_congr rfl fun j _ => by rw [hsym j, sq]
      _ = 0 := hsq
  intro j
  have hj0 : (Q j i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hsum j (Finset.mem_univ j)
  have hji : Q j i = 0 := sq_eq_zero_iff.mp hj0
  have hij : Q i j = 0 := by
    have := congrFun (congrFun hQ.1 j) i
    simp only [Matrix.transpose_apply] at this
    rw [this, hji]
  exact ⟨hji, hij⟩

/-- **Tightened Theorem (Ky Fan Maximization & Uniqueness under Boundary Gap `λ_k > λ_{k+1}`):**
For ANY orthogonal eigenbasis `U` (`Uᵀ U = 1`, `U Uᵀ = 1`), ANY eigenvalues `lam`, and ANY
threshold `μ` strictly separating the leading `k` eigenvalues from the trailing `n - k`
eigenvalues (`∀ i < k, lam i > μ` and `∀ j ≥ k, lam j < μ`, permitting internal degeneracies
`λ_1 = ... = λ_k`), the leading projector `P_k = frameProj (leadingFrame U hk)` is the
**unique** orthogonal projector of trace `k` maximizing `tr(P C)`. -/
theorem boundary_gap_unique_top_projector {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {μ : ℝ} (htop : ∀ i : Fin n, i.val < k → μ < lam i)
    (hbot : ∀ j : Fin n, k ≤ j.val → lam j < μ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (htrP : P.trace = (k : ℝ)) :
    (P * spectralMat U lam).trace ≤ ∑ i : Fin k, lam (Fin.castLE hk i) ∧
    ((P * spectralMat U lam).trace = ∑ i : Fin k, lam (Fin.castLE hk i) →
      P = frameProj (leadingFrame U hk)) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Uᵀ * P * U
  have hQ : IsOrthProj Q := by
    constructor
    · unfold Q Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.1,
          Matrix.mul_assoc]
    · unfold Q
      calc
        Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * (U * Uᵀ) * P * U := by simp [Matrix.mul_assoc]
        _ = Uᵀ * (P * P) * U := by rw [hU']; simp [Matrix.mul_assoc]
        _ = Uᵀ * P * U := by rw [hP.2]
  have htrQ : Q.trace = (k : ℝ) := by
    unfold Q
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', one_mul, htrP]
  have htrPC : (P * spectralMat U lam).trace = ∑ m : Fin n, lam m * Q m m := by
    unfold spectralMat Q
    calc
      (P * (U * Matrix.diagonal lam * Uᵀ)).trace
        = ((P * (U * Matrix.diagonal lam)) * Uᵀ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᵀ * (P * (U * Matrix.diagonal lam))).trace := by rw [Matrix.trace_mul_comm]
      _ = (Uᵀ * P * U * Matrix.diagonal lam).trace := by simp [Matrix.mul_assoc]
      _ = ∑ m : Fin n, (Uᵀ * P * U) m m * lam m := by
            unfold Matrix.trace Matrix.diag
            refine Finset.sum_congr rfl fun m _ => by simp [Matrix.mul_apply, Matrix.diagonal_apply]
      _ = ∑ m : Fin n, lam m * (Uᵀ * P * U) m m :=
            Finset.sum_congr rfl fun m _ => mul_comm _ _
  let topSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  let botSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ (i.val < k)
  have hbij : topSet = Finset.univ.image (Fin.castLE hk) := by
    ext i
    simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact a.isLt
  have hcard_top : (topSet.card : ℝ) = (k : ℝ) := by
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  have hsum_top_lam : ∑ i : Fin k, lam (Fin.castLE hk i) = ∑ i ∈ topSet, lam i := by
    rw [hbij, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
  have hpart : ∀ f : Fin n → ℝ, ∑ m : Fin n, f m = (∑ m ∈ topSet, f m) + ∑ m ∈ botSet, f m := by
    intro f
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k) f).symm
  have hbal : ∑ m ∈ topSet, (1 - Q m m) = ∑ m ∈ botSet, Q m m := by
    have h1 : (∑ m ∈ topSet, Q m m) + ∑ m ∈ botSet, Q m m = (k : ℝ) := by
      rw [← hpart (fun m => Q m m)]; exact htrQ
    have h2 : ∑ m ∈ topSet, (1 - Q m m) = (topSet.card : ℝ) - ∑ m ∈ topSet, Q m m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, hcard_top]
    linarith
  have hgap_id :
      (∑ i ∈ topSet, lam i) - (∑ m : Fin n, lam m * Q m m) =
        (∑ m ∈ topSet, (lam m - μ) * (1 - Q m m)) + ∑ m ∈ botSet, (μ - lam m) * Q m m := by
    rw [hpart (fun m => lam m * Q m m)]
    have ht : ∑ m ∈ topSet, (lam m - μ) * (1 - Q m m) =
        (∑ m ∈ topSet, lam m) - (∑ m ∈ topSet, lam m * Q m m) - μ * ∑ m ∈ topSet, (1 - Q m m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hb : ∑ m ∈ botSet, (μ - lam m) * Q m m =
        μ * (∑ m ∈ botSet, Q m m) - ∑ m ∈ botSet, lam m * Q m m := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [ht, hb, hbal]
    ring
  have htop_nn : ∀ m ∈ topSet, 0 ≤ (lam m - μ) * (1 - Q m m) := by
    intro m hm
    have hlt : μ < lam m := htop m (Finset.mem_filter.mp hm).2
    have hle1 := (orthProj_diag_mem_Icc hQ m).2
    exact mul_nonneg (by linarith) (by linarith)
  have hbot_nn : ∀ m ∈ botSet, 0 ≤ (μ - lam m) * Q m m := by
    intro m hm
    have hge : k ≤ m.val := Nat.le_of_not_lt (Finset.mem_filter.mp hm).2
    have hlt : lam m < μ := hbot m hge
    have hge0 := (orthProj_diag_mem_Icc hQ m).1
    exact mul_nonneg (by linarith) hge0
  have hdiff_nn : 0 ≤ (∑ i ∈ topSet, lam i) - ∑ m : Fin n, lam m * Q m m := by
    rw [hgap_id]
    exact add_nonneg (Finset.sum_nonneg htop_nn) (Finset.sum_nonneg hbot_nn)
  refine ⟨by rw [htrPC, hsum_top_lam]; linarith, ?_⟩
  intro heq
  rw [htrPC, hsum_top_lam] at heq
  have hzero : (∑ m ∈ topSet, (lam m - μ) * (1 - Q m m)) +
      ∑ m ∈ botSet, (μ - lam m) * Q m m = 0 := by
    rw [← hgap_id, heq, sub_self]
  have htop_sum0 : ∑ m ∈ topSet, (lam m - μ) * (1 - Q m m) = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg hbot_nn]) (Finset.sum_nonneg htop_nn)
  have hbot_sum0 : ∑ m ∈ botSet, (μ - lam m) * Q m m = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg htop_nn]) (Finset.sum_nonneg hbot_nn)
  have hQ_eq : Q = Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) := by
    ext i j
    by_cases hi : i.val < k
    · have hi_mem : i ∈ topSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg htop_nn).mp htop_sum0 i hi_mem
      have hpos : 0 < lam i - μ := sub_pos.mpr (htop i hi)
      have h1Q : 1 - Q i i = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
      have h1Q_diag : (1 - Q) i i = 0 := by simp [Matrix.sub_apply, h1Q]
      have hrow := (orthProj_eq_zero_of_diag_eq_zero (orthProj_complement hQ) h1Q_diag j).2
      simp only [Matrix.sub_apply, Matrix.one_apply] at hrow
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, hi, ↓reduceIte]
        linarith
      · simp only [Matrix.diagonal_apply_ne _ hij]
        simp only [hij, ↓reduceIte] at hrow
        linarith
    · have hi_mem : i ∈ botSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hbot_nn).mp hbot_sum0 i hi_mem
      have hpos : 0 < μ - lam i := sub_pos.mpr (hbot i (Nat.le_of_not_lt hi))
      have hQii : Q i i = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
      have hrow := (orthProj_eq_zero_of_diag_eq_zero hQ hQii j).2
      by_cases hij : i = j
      · subst hij; simp [hi, hrow]
      · simp [hi, hij, hrow]
  have hPU : P = U * Q * Uᵀ := by
    unfold Q
    calc
      P = 1 * P * 1 := by simp
      _ = (U * Uᵀ) * P * (U * Uᵀ) := by rw [hU']
      _ = U * (Uᵀ * P * U) * Uᵀ := by simp [Matrix.mul_assoc]
  rw [hPU, hQ_eq]
  ext a b
  simp only [frameProj, leadingFrame, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose, Matrix.of_apply]
  have hL : ∑ x : Fin n, (∑ y : Fin n, U a y * if y = x then (if y.val < k then (1 : ℝ) else 0) else 0) * U b x =
      ∑ x ∈ topSet, U a x * U b x := by
    have hsimp : ∀ x : Fin n,
        (∑ y : Fin n, U a y * if y = x then (if y.val < k then (1 : ℝ) else 0) else 0) * U b x =
        if x.val < k then U a x * U b x else 0 := by
      intro x
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul]
    simp_rw [hsimp]
    simp [topSet, Finset.sum_filter]
  rw [hL, hbij, Finset.sum_image (fun c _ d _ h => Fin.castLE_injective hk h)]

/-! ## 2. Projector gauge invariance and Appendix A.2 violation of `E_kᵀ Ė_k = 0` -/

/-- Orthogonal gauge invariance: right-multiplying an orthonormal frame `E` by any orthogonal
`Q ∈ O(k)` (`Q Qᵀ = I_k`) leaves the projector `P = E Eᵀ` unchanged. -/
theorem frameProj_gauge_invariant {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1) :
    frameProj (E * Q) = frameProj E := by
  unfold frameProj
  calc
    E * Q * (E * Q)ᵀ = E * Q * (Qᵀ * Eᵀ) := by rw [Matrix.transpose_mul]
    _ = E * (Q * Qᵀ) * Eᵀ := by simp [Matrix.mul_assoc]
    _ = E * (1 : Matrix (Fin k) (Fin k) ℝ) * Eᵀ := by rw [hQ]
    _ = E * Eᵀ := by simp

/-- **Tightened Theorem (In-Block Rotation Drops Out of `Ṗ`):**
Let `E` be an orthonormal `k`-frame and `Edot` any tangent vector to the Stiefel manifold
(`Eᵀ Edot + Edotᵀ E = 0`). Its horizontal projection `Edot_hor = (I - E Eᵀ) Edot` satisfies
the Grassmann tangent condition `Eᵀ Edot_hor = 0`, AND yields the exact same projector
derivative `Ṗ = Edot Eᵀ + E Edotᵀ`. -/
theorem frame_deriv_inblock_cancels {n k : ℕ} {E Edot : Matrix (Fin n) (Fin k) ℝ}
    (hE : IsFrame E) (hStiefel : Eᵀ * Edot + Edotᵀ * E = 0) :
    let Edot_hor := ((1 : Matrix (Fin n) (Fin n) ℝ) - frameProj E) * Edot
    Eᵀ * Edot_hor = (0 : Matrix (Fin k) (Fin k) ℝ) ∧
    Edot * Eᵀ + E * Edotᵀ = Edot_hor * Eᵀ + E * Edot_horᵀ := by
  intro Edot_hor
  have hhor : Eᵀ * Edot_hor = 0 := by
    dsimp [Edot_hor, frameProj]
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hE,
        Matrix.one_mul, sub_self, Matrix.zero_mul]
  refine ⟨hhor, ?_⟩
  have hcancel : E * (Eᵀ * Edot) * Eᵀ + E * (Edotᵀ * E) * Eᵀ = 0 := by
    calc
      E * (Eᵀ * Edot) * Eᵀ + E * (Edotᵀ * E) * Eᵀ
        = E * (Eᵀ * Edot + Edotᵀ * E) * Eᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = E * (0 : Matrix (Fin k) (Fin k) ℝ) * Eᵀ := by rw [hStiefel]
      _ = 0 := by simp
  have hEdot_hor : Edot_hor = Edot - E * (Eᵀ * Edot) := by
    dsimp [Edot_hor, frameProj]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hEdot_hor_T : Edot_horᵀ = Edotᵀ - (Edotᵀ * E) * Eᵀ := by
    rw [hEdot_hor, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hEdot_hor_T, hEdot_hor, Matrix.sub_mul, Matrix.mul_sub]
  have hrearr :
      (Edot * Eᵀ - E * (Eᵀ * Edot) * Eᵀ) + (E * Edotᵀ - E * (Edotᵀ * E * Eᵀ)) =
      (Edot * Eᵀ + E * Edotᵀ) - (E * (Eᵀ * Edot) * Eᵀ + E * (Edotᵀ * E) * Eᵀ) := by
    simp only [Matrix.mul_assoc]
    abel
  rw [hrearr, hcancel, sub_zero]

/-- **Counterexample to Appendix A.2's compatibility with `E_kᵀ Ė_k = 0` for `k > 1`:**
For `n = 3, k = 2`, `C = diag(3, 1, 0)` and symmetric `Ċ` with `(0, 1)`-entry `1`,
Appendix A.2's eigenvector perturbation formula `ė_i = ∑_{j ≠ i} e_j (e_jᵀ Ċ e_i)/(λ_i - λ_j)`
gives `(E₂ᵀ Ė₂)_{0,1} = -1/2 ≠ 0` and `(E₂ᵀ Ė₂)_{1,0} = 1/2 ≠ 0`, violating §3.2's
horizontal condition `E₂ᵀ Ė₂ = 0`. -/
theorem appendix_A2_violates_horizontal_condition :
    let lam : Fin 3 → ℝ := ![3, 1, 0]
    let E2 : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![0, 0]]
    let Cdot : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    let EdotA2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j i =>
      if (j : ℕ) = (i : ℕ) then 0 else Cdot j (Fin.castLE (by decide : 2 ≤ 3) i) /
        (lam (Fin.castLE (by decide : 2 ≤ 3) i) - lam j)
    Cdot.IsSymm ∧
    E2ᵀ * EdotA2 + EdotA2ᵀ * E2 = 0 ∧
    (E2ᵀ * EdotA2) 0 1 = -1 / 2 ∧
    (E2ᵀ * EdotA2) 1 0 = 1 / 2 ∧
    E2ᵀ * EdotA2 ≠ 0 := by
  intro lam E2 Cdot EdotA2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm; ext i j; rw [Matrix.transpose]; fin_cases i <;> fin_cases j <;> simp [Cdot]
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [E2, EdotA2, Cdot, lam, Matrix.transpose, Fin.sum_univ_three]; try norm_num)
  · rw [Matrix.mul_apply]
    simp [E2, EdotA2, Cdot, lam, Matrix.transpose, Fin.sum_univ_three]; norm_num
  · rw [Matrix.mul_apply]
    simp [E2, EdotA2, Cdot, lam, Matrix.transpose, Fin.sum_univ_three]; norm_num
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply] at h01
    simp [E2, EdotA2, Cdot, lam, Matrix.transpose, Fin.sum_univ_three] at h01
    norm_num at h01

/-! ## 3. Principal angles vs geodesic distance (`k > 1`) and rank-1 sign flip -/

/-- For `k = 2` with two positive principal angles, `max(θ₁, θ₂) < √(θ₁² + θ₂²)`,
so §2.8's claim that `max θ_i` and the Grassmann geodesic distance `d_Gr = √(∑ θ_i²)`
are equivalent is false for `k > 1`. -/
theorem max_angle_lt_geodesic_k2 {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : 0 < θ₂) :
    max θ₁ θ₂ < Real.sqrt (θ₁ ^ 2 + θ₂ ^ 2) := by
  have hmax_pos : 0 ≤ max θ₁ θ₂ := le_of_lt (lt_of_lt_of_le h1 (le_max_left _ _))
  rw [← Real.sqrt_sq hmax_pos]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rcases le_total θ₁ θ₂ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- Explicit `k = 2` witness at `θ₁ = θ₂ = π / 4`: `max = π / 4 ≠ √2 · (π / 4) = d_Gr`. -/
theorem max_angle_ne_geodesic_witness :
    max (Real.pi / 4) (Real.pi / 4) < Real.sqrt ((Real.pi / 4) ^ 2 + (Real.pi / 4) ^ 2) :=
  max_angle_lt_geodesic_k2 (by positivity) (by positivity)

/-- **Tightened §2.8.1 (Rank-1 Sign Flip):**
For any unit vector `e`, `e` and `-e` define the same 1D subspace (`outerProd (-e) = outerProd e`),
yet `arccos ⟨e, -e⟩ = π ≠ 0`, whereas `arccos |⟨e, -e⟩| = 0`. -/
theorem rank1_sign_flip_needs_abs {n : ℕ} {e : Fin n → ℝ} (hunit : sqNorm e = 1) :
    outerProd (-e) = outerProd e ∧
    Real.arccos (dotProduct e (-e)) = Real.pi ∧
    Real.arccos |dotProduct e (-e)| = 0 := by
  have hdot : dotProduct e (-e) = -1 := by
    rw [dotProduct_neg]
    change -(sqNorm e) = -1
    rw [hunit]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; simp [outerProd, Matrix.vecMulVec]
  · rw [hdot, Real.arccos_neg_one]
  · rw [hdot, abs_neg, abs_one, Real.arccos_one]

/-! ## 4. Concentration holds in expectation, not per increment -/

/-- **Counterexample to per-increment concentration (Prop. 4.1 / A.1):**
For any window size `K ≥ 2`, the window with `K - 1` copies of `e₀ = (1, 0)` and `1` copy
of `e₁ = (0, 1)` has coherence `ρ₁ = (K - 1) / K` (arbitrarily close to 1), yet the single
increment `e₁` has 100% of its energy in the orthogonal residual. -/
theorem concentration_fails_per_increment (K : ℕ) (hK : 2 ≤ K) :
    let φ : Fin K → Fin 2 → ℝ := fun s =>
      if s.val + 1 < K then ![1, 0] else ![0, 1]
    let P1 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    IsOrthProj P1 ∧
    (P1 * densityOfCov (empCov φ)).trace = ((K : ℝ) - 1) / (K : ℝ) ∧
    let sLast : Fin K := ⟨K - 1, by omega⟩
    sqNorm ((1 - P1).mulVec (φ sLast)) / sqNorm (φ sLast) = 1 := by
  intro φ P1
  have hP1 : IsOrthProj P1 := by
    constructor
    · unfold Matrix.IsSymm; ext i j; rw [Matrix.transpose]; fin_cases i <;> fin_cases j <;> simp [P1]
    · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [P1, Fin.sum_univ_two]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hcount : ∑ s : Fin K, sqNorm (P1.mulVec (φ s)) = (K : ℝ) - 1 := by
    have hterm : ∀ s : Fin K, sqNorm (P1.mulVec (φ s)) = if s.val + 1 < K then (1 : ℝ) else 0 := by
      intro s
      by_cases hs : s.val + 1 < K
      · simp [φ, hs, P1, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      · simp [φ, hs, P1, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun s : Fin K => s.val + 1 < K).card = K - 1 := by
      have hcompl : (Finset.univ.filter fun s : Fin K => ¬ (s.val + 1 < K)) = {⟨K - 1, by omega⟩} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      have htot : (Finset.univ.filter fun s : Fin K => s.val + 1 < K).card +
          (Finset.univ.filter fun s : Fin K => ¬ (s.val + 1 < K)).card = K := by
        have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
          (fun s : Fin K => s.val + 1 < K) (fun _ => (1 : ℕ))
        simpa using hs
      rw [hcompl, Finset.card_singleton] at htot
      omega
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have htot_sum : ∑ s : Fin K, sqNorm (φ s) = (K : ℝ) := by
    have hterm : ∀ s : Fin K, sqNorm (φ s) = 1 := by
      intro s
      by_cases hs : s.val + 1 < K <;>
        simp [φ, hs, sqNorm, dotProduct, Fin.sum_univ_two]
    simp_rw [hterm]
    simp
  have htr : (empCov φ).trace = 1 := by
    rw [empCov_trace, htot_sum, inv_mul_cancel₀ hKne]
  have hcoh : (P1 * densityOfCov (empCov φ)).trace = ((K : ℝ) - 1) / (K : ℝ) := by
    unfold densityOfCov
    rw [htr, inv_one, one_smul, empCov_trace_proj φ hP1, hcount, div_eq_inv_mul]
  refine ⟨hP1, hcoh, ?_⟩
  intro sLast
  have hnot : ¬ (sLast.val + 1 < K) := by dsimp [sLast]; omega
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [φ, hnot, P1, sqNorm, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- **Tightened Proposition 4.1 (Finite-Window Markov Residual Bound):**
For any `ε > 0`, the fraction of increments in a window `Fin K` whose squared residual
exceeds `ε` is at most `tr((I - P) Ĉ) / ε`. -/
theorem markov_residual_fraction {K n : ℕ} (φ : Fin K → Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter fun s : Fin K => ε ≤ sqNorm ((1 - P).mulVec (φ s))).card : ℝ) / (K : ℝ) ≤
      ((1 - P) * empCov φ).trace / ε := by
  by_cases hK : K = 0
  · subst hK; simp [empCov]
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    let S := Finset.univ.filter fun s : Fin K => ε ≤ sqNorm ((1 - P).mulVec (φ s))
    have h1 : (S.card : ℝ) * ε ≤ ∑ s ∈ S, sqNorm ((1 - P).mulVec (φ s)) := by
      calc
        (S.card : ℝ) * ε = ∑ _s ∈ S, ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ S, sqNorm ((1 - P).mulVec (φ s)) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ S, sqNorm ((1 - P).mulVec (φ s)) ≤
        ∑ s : Fin K, sqNorm ((1 - P).mulVec (φ s)) :=
      Finset.sum_le_univ_sum_of_nonneg fun s => sqNorm_nonneg _
    have h3 : (S.card : ℝ) * ε ≤ (K : ℝ) * ((1 - P) * empCov φ).trace := by
      rw [empCov_trace_proj φ (orthProj_complement hP), ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hKpos), one_mul]
      exact le_trans h1 h2
    rw [div_le_div_iff₀ hKpos hε]
    linarith

/-! ## 5. Equal coherence does NOT determine effective dimensionality (Thms. 10.1, 12.1) -/

/-- Participation ratio `PR(λ) = (∑ λ_i)² / (∑ λ_i²)`, a standard effective-rank measure. -/
def participationRatio {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lam i) ^ 2 / ∑ i : Fin n, (lam i) ^ 2

/-- Quantum purity `tr(ρ²) = (∑ λ_i²) / (∑ λ_i)² = 1 / PR(λ)`. -/
def spectralPurity {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (lam i) ^ 2) / (∑ i : Fin n, lam i) ^ 2

/-- Bridge: `spectralPurity lam` equals `tr(ρ²)` for `ρ = densityOfCov (spectralMat U lam)`. -/
theorem spectralPurity_eq_trace_sq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (lam : Fin n → ℝ) :
    let ρ := densityOfCov (spectralMat U lam)
    (ρ * ρ).trace = spectralPurity lam := by
  intro ρ
  have hsq : (spectralMat U lam * spectralMat U lam).trace = ∑ i : Fin n, (lam i) ^ 2 := by
    unfold spectralMat
    calc
      (U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)).trace
        = (U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ).trace := by
            simp [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ).trace := by
            rw [hU]; simp [Matrix.mul_assoc]
      _ = (Uᵀ * U * (Matrix.diagonal lam * Matrix.diagonal lam)).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (Matrix.diagonal lam * Matrix.diagonal lam).trace := by rw [hU, one_mul]
      _ = ∑ i : Fin n, (lam i) ^ 2 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            exact Finset.sum_congr rfl fun i _ => by ring
  dsimp [ρ, densityOfCov, spectralPurity]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      hsq, spectralMat_trace hU lam, div_eq_inv_mul, ← mul_inv, sq]

/-- **Counterexample to Theorems 10.1 & 12.1 ("fully characterize effective dimensionality"):**
Two static (zero-curvature) spectra in `ℝ⁴` with `k = 2` have identical total trace `8`,
identical coherence `ρ₂ = 3/4`, and identical residual share `1/4`, yet distinct
participation ratios (`16/7 ≠ 32/11`) and distinct quantum purities (`7/16 ≠ 11/32`). -/
theorem coherence_does_not_determine_effective_rank :
    let lamA : Fin 4 → ℝ := ![5, 1, 1, 1]
    let lamB : Fin 4 → ℝ := ![3, 3, 2, 0]
    (∀ i, 0 ≤ lamA i) ∧ (∀ i, 0 ≤ lamB i) ∧
    coherence lamA (by decide : 2 ≤ 4) = 3 / 4 ∧
    coherence lamB (by decide : 2 ≤ 4) = 3 / 4 ∧
    participationRatio lamA = 16 / 7 ∧
    participationRatio lamB = 32 / 11 ∧
    participationRatio lamA ≠ participationRatio lamB ∧
    spectralPurity lamA ≠ spectralPurity lamB := by
  intro lamA lamB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [lamA]
  · intro i; fin_cases i <;> norm_num [lamB]
  · simp [coherence, lamA, Fin.sum_univ_two, Fin.sum_univ_four]; norm_num
  · simp [coherence, lamB, Fin.sum_univ_two, Fin.sum_univ_four]; norm_num
  · simp [participationRatio, lamA, Fin.sum_univ_four]; norm_num
  · simp [participationRatio, lamB, Fin.sum_univ_four]; norm_num
  · simp [participationRatio, lamA, lamB, Fin.sum_univ_four]; norm_num
  · simp [spectralPurity, lamA, lamB, Fin.sum_univ_four]; norm_num

/-! ## 6. Closed-form `2 × 2` analysis for Assumption A4 and Theorem 4.3 -/

/-- General `2 × 2` real symmetric matrix `[[a, b], [b, d]]`. -/
def sym2 (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a, b], ![b, d]]

/-- Spectral gap `Δ = λ₁ - λ₂ = √((a - d)² + 4 b²)` of `sym2 a b d`. -/
def gap2 (a b d : ℝ) : ℝ :=
  Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)

/-- Closed-form rank-1 leading eigenprojector of `sym2 a b d` (valid whenever `gap2 a b d > 0`). -/
def topProj2 (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := gap2 a b d
  ![![(1 + (a - d) / Δ) / 2, b / Δ], ![b / Δ, (1 - (a - d) / Δ) / 2]]

theorem gap2_sq (a b d : ℝ) : (gap2 a b d) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem topProj2_isOrthProj {a b d : ℝ} (hΔ : 0 < gap2 a b d) :
    IsOrthProj (topProj2 a b d) := by
  have hne : gap2 a b d ≠ 0 := ne_of_gt hΔ
  have hsq : (gap2 a b d) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := gap2_sq a b d
  constructor
  · unfold Matrix.IsSymm; ext i j; rw [Matrix.transpose]; fin_cases i <;> fin_cases j <;> simp [topProj2]
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [topProj2, Fin.sum_univ_two]; field_simp [hne]; nlinarith [hsq])

theorem topProj2_trace (a b d : ℝ) : (topProj2 a b d).trace = 1 := by
  simp [topProj2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem topProj2_eigen {a b d : ℝ} (hΔ : 0 < gap2 a b d) :
    sym2 a b d * topProj2 a b d = (((a + d) + gap2 a b d) / 2) • topProj2 a b d := by
  have hne : gap2 a b d ≠ 0 := ne_of_gt hΔ
  have hsq : (gap2 a b d) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := gap2_sq a b d
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp [sym2, topProj2, Fin.sum_univ_two]; field_simp [hne]; nlinarith [hsq])

/-- **Tightened Theorem 4.3 (2×2 Differentiable Spectral Evolution):**
If the entries `a, b, d : ℝ → ℝ` of a `2 × 2` symmetric covariance path are differentiable
at `t₀` and the spectral gap is strictly positive at `t₀`, then every entry of the leading
eigenprojector `P(t) = topProj2 (a t) (b t) (d t)` is differentiable at `t₀`. -/
theorem topProj2_differentiableAt {a b d : ℝ → ℝ} {t₀ : ℝ}
    (ha : DifferentiableAt ℝ a t₀) (hb : DifferentiableAt ℝ b t₀) (hd : DifferentiableAt ℝ d t₀)
    (hgap : 0 < (a t₀ - d t₀) ^ 2 + 4 * (b t₀) ^ 2) (i j : Fin 2) :
    DifferentiableAt ℝ (fun t => topProj2 (a t) (b t) (d t) i j) t₀ := by
  have hrad : DifferentiableAt ℝ (fun t => (a t - d t) ^ 2 + 4 * (b t) ^ 2) t₀ :=
    ((ha.sub hd).pow 2).add ((hb.pow 2).const_mul 4)
  have hΔ_diff : DifferentiableAt ℝ (fun t => gap2 (a t) (b t) (d t)) t₀ :=
    hrad.sqrt (ne_of_gt hgap)
  have hΔ_ne : gap2 (a t₀) (b t₀) (d t₀) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hgap)
  fin_cases i <;> fin_cases j
  · simp only [topProj2, Matrix.cons_val_zero, Matrix.head_cons]
    exact (((ha.sub hd).div hΔ_diff hΔ_ne).const_add 1).div_const 2
  · simp only [topProj2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hb.div hΔ_diff hΔ_ne
  · simp only [topProj2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hb.div hΔ_diff hΔ_ne
  · simp only [topProj2, Matrix.cons_val_one, Matrix.head_cons]
    exact (((ha.sub hd).div hΔ_diff hΔ_ne).const_sub 1).div_const 2

private theorem abs_not_differentiableAt_zero : ¬ DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
  intro h
  have hL : HasDerivAt (fun t : ℝ => |t|) (deriv (fun t : ℝ => |t|) 0) 0 := h.hasDerivAt
  have hR : HasDerivWithinAt (fun t : ℝ => |t|) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun x hx => abs_of_nonneg hx) abs_zero
  have hL1 : (1 : ℝ) = deriv (fun t : ℝ => |t|) 0 := by
    rw [← hR.derivWithin (uniqueDiffWithinAt_Ici 0),
        hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hNeg : HasDerivWithinAt (fun t : ℝ => |t|) (-1) (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr (fun x hx => abs_of_nonpos hx) (by simp)
  have hLneg1 : (-1 : ℝ) = deriv (fun t : ℝ => |t|) 0 := by
    rw [← hNeg.derivWithin (uniqueDiffWithinAt_Iic 0),
        hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
  linarith

/-- **Counterexample to Assumption A4 (a.e. differentiability does NOT imply `C¹` projector):**
For `C(t) = [[1, |t|], [|t|, 0]]`:
1. The spectral gap satisfies `Δ(t) = √(1 + 4 t²) ≥ 1 > 0` for all `t ∈ ℝ`.
2. `C(t)` is differentiable at every `t ≠ 0` (hence almost everywhere, satisfying A4).
3. Yet the `(0, 1)`-entry of its leading eigenprojector `P(t) = topProj2 1 |t| 0` is
   `|t| / √(1 + 4 t²)`, which is NOT differentiable at `t = 0`. -/
theorem ae_diff_cov_not_diff_proj :
    (∀ t : ℝ, 1 ≤ gap2 1 |t| 0) ∧
    (∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ (fun s : ℝ => |s|) t) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => topProj2 1 |t| 0 0 1) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold gap2
    have h1 : (1 : ℝ) ≤ (1 - 0) ^ 2 + 4 * |t| ^ 2 := by nlinarith [sq_nonneg |t|]
    simpa using Real.sqrt_le_sqrt h1
  · intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact (differentiableAt_id.neg).congr_of_eventuallyEq
        ((eventually_lt_nhds hlt).mono fun s hs => abs_of_neg hs)
    · exact differentiableAt_id.congr_of_eventuallyEq
        ((eventually_gt_nhds hgt).mono fun s hs => abs_of_pos hs)
  · intro hdiff
    have hrad : DifferentiableAt ℝ (fun t : ℝ => (1 - 0 : ℝ) ^ 2 + 4 * t ^ 2) 0 :=
      (differentiableAt_const _).add ((differentiableAt_id.pow 2).const_mul 4)
    have hsqrt : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * t ^ 2)) 0 :=
      hrad.sqrt (by norm_num)
    have hprod : DifferentiableAt ℝ
        (fun t : ℝ => topProj2 1 |t| 0 0 1 * Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * t ^ 2)) 0 :=
      hdiff.mul hsqrt
    have heq : (fun t : ℝ => topProj2 1 |t| 0 0 1 * Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * t ^ 2)) =
        fun t : ℝ => |t| := by
      ext t
      have hpos : 0 < Real.sqrt ((1 - 0 : ℝ) ^ 2 + 4 * t ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      simp only [topProj2, gap2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        sq_abs]
      exact div_mul_cancel₀ _ (ne_of_gt hpos)
    rw [heq] at hprod
    exact abs_not_differentiableAt_zero hprod

end SubspaceBridge.Tightenings
