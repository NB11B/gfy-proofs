import SubspaceBridge2.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# SubspaceBridge2.PowerSubspaceIter

General-dimension (`Fin n`) convergence proofs linking spectral subspace tracking to the
recursion layer:

1. **General-dimension Power Iteration (`Fin n`):** For any real symmetric matrix
   `C = U diag(λ) Uᵀ` with leading eigenvalue `λ₀ > 0`, spectral ratio
   `∀ i ≠ 0, |λ_i| ≤ r λ₀` (`0 ≤ r < 1`), and any initial vector `v₀` with nonzero
   leading component `c₀ = (Uᵀ v₀)₀ ≠ 0`, both the squared Grassmann chordal distance
   `d_chord²(normalizedProj (Cᵐ v₀), u₀ u₀ᵀ)` and the Rayleigh quotient error
   `|λ₀ - R_C(Cᵐ v₀)|` decay at the explicit geometric rate `r^{2m} → 0`.
2. **General-dimension Subspace (Orthogonal) Iteration (`Gr(k, n)`):** For any `k ≤ n`,
   boundary spectral ratio `|λ_j| ≤ r λ_i` (`i < k ≤ j`, `0 ≤ r < 1`), and any initial
   `n × k` basis `V₀` whose top-`k` projection `A = E_kᵀ V₀` is invertible, the exact
   orthogonal projector `P_m = W_m (W_mᵀ W_m)⁻¹ W_mᵀ` onto `span(Cᵐ V₀)` is well-defined
   (symmetric, idempotent, trace `k`, fixes `span(Cᵐ V₀)`) and converges in Grassmann
   chordal distance to `P_k = E_k E_kᵀ` at geometric rate `r^{2m} → 0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge2.PowerSubspaceIter

open Matrix Finset Filter Topology SubspaceBridge2.Base
open scoped BigOperators

/-! ## 1. Powers of a spectral matrix -/

theorem spectralMat_pow {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (lam : Fin n → ℝ) (m : ℕ) :
    (spectralMat U lam) ^ m = spectralMat U (fun i => (lam i) ^ m) := by
  induction m with
  | zero =>
      simp [spectralMat, hU']
  | succ m ih =>
      rw [pow_succ, ih]
      unfold spectralMat
      calc
        U * Matrix.diagonal (fun i => lam i ^ m) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)
          = U * Matrix.diagonal (fun i => lam i ^ m) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
              simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ m) * Matrix.diagonal lam) * Uᵀ := by
              rw [hU]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp [pow_succ]

/-! ## 2. General-dimension Power Iteration (`Fin n`) -/

/-- `m`-step power iterate `Cᵐ v₀`. -/
def powerIter {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v₀ : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  (C ^ m).mulVec v₀

/-- Rayleigh quotient `R_C(v) = (vᵀ C v) / ‖v‖²`. -/
def rayleigh {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (C.mulVec v) / sqNorm v

/-- Normalized rank-1 projector `(v vᵀ) / ‖v‖²`. -/
def normalizedProj {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (sqNorm v)⁻¹ • outerProd v

theorem orth_mulVec_sqNorm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (w : Fin n → ℝ) : sqNorm (U.mulVec w) = sqNorm w := by
  unfold sqNorm
  calc
    dotProduct (U.mulVec w) (U.mulVec w)
      = dotProduct (Matrix.vecMul (U.mulVec w) U) w := by rw [Matrix.dotProduct_mulVec]
    _ = dotProduct (Uᵀ.mulVec (U.mulVec w)) w := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((Uᵀ * U).mulVec w) w := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct w w := by rw [hU, Matrix.one_mulVec]

theorem powerIter_coords {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (lam : Fin n → ℝ) (v₀ : Fin n → ℝ) (m : ℕ) :
    powerIter (spectralMat U lam) v₀ m =
      U.mulVec (fun i => (lam i) ^ m * (Uᵀ.mulVec v₀) i) := by
  unfold powerIter
  rw [spectralMat_pow hU hU']
  unfold spectralMat
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

theorem powerIter_sqNorm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (lam : Fin n → ℝ) (v₀ : Fin n → ℝ) (m : ℕ) :
    sqNorm (powerIter (spectralMat U lam) v₀ m) =
      ∑ i : Fin n, (lam i) ^ (2 * m) * ((Uᵀ.mulVec v₀) i) ^ 2 := by
  rw [powerIter_coords hU hU', orth_mulVec_sqNorm hU]
  unfold sqNorm dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm 2 m, pow_mul]
  ring

theorem powerIter_quadForm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (lam : Fin n → ℝ) (v₀ : Fin n → ℝ) (m : ℕ) :
    let C := spectralMat U lam
    dotProduct (powerIter C v₀ m) (C.mulVec (powerIter C v₀ m)) =
      ∑ i : Fin n, (lam i) ^ (2 * m + 1) * ((Uᵀ.mulVec v₀) i) ^ 2 := by
  intro C
  have hCw : C.mulVec (powerIter C v₀ m) =
      U.mulVec (fun i => (lam i) ^ (m + 1) * (Uᵀ.mulVec v₀) i) := by
    have h1 : C.mulVec (powerIter C v₀ m) = powerIter C v₀ (m + 1) := by
      unfold powerIter
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [h1, powerIter_coords hU hU']
  rw [hCw, powerIter_coords hU hU']
  calc
    dotProduct (U.mulVec fun i => lam i ^ m * (Uᵀ.mulVec v₀) i)
        (U.mulVec fun i => lam i ^ (m + 1) * (Uᵀ.mulVec v₀) i)
      = dotProduct ((Uᵀ * U).mulVec fun i => lam i ^ m * (Uᵀ.mulVec v₀) i)
          (fun i => lam i ^ (m + 1) * (Uᵀ.mulVec v₀) i) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct (fun i => lam i ^ m * (Uᵀ.mulVec v₀) i)
          (fun i => lam i ^ (m + 1) * (Uᵀ.mulVec v₀) i) := by rw [hU, Matrix.one_mulVec]
    _ = ∑ i : Fin n, lam i ^ (2 * m + 1) * ((Uᵀ.mulVec v₀) i) ^ 2 := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp : lam i ^ m * lam i ^ (m + 1) = lam i ^ (2 * m + 1) := by
            rw [← pow_add]; congr 1; omega
          calc
            lam i ^ m * (Uᵀ.mulVec v₀) i * (lam i ^ (m + 1) * (Uᵀ.mulVec v₀) i)
              = (lam i ^ m * lam i ^ (m + 1)) * ((Uᵀ.mulVec v₀) i) ^ 2 := by ring
            _ = lam i ^ (2 * m + 1) * ((Uᵀ.mulVec v₀) i) ^ 2 := by rw [hp]

theorem normalizedProj_isOrthProj {n : ℕ} {v : Fin n → ℝ} (hv : 0 < sqNorm v) :
    IsOrthProj (normalizedProj v) := by
  have hne : sqNorm v ≠ 0 := ne_of_gt hv
  constructor
  · unfold Matrix.IsSymm normalizedProj outerProd
    ext i j; simp [Matrix.vecMulVec, mul_comm]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [normalizedProj, outerProd, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    calc
      ∑ k : Fin n, (sqNorm v)⁻¹ * (v i * v k) * ((sqNorm v)⁻¹ * (v k * v j))
        = (sqNorm v)⁻¹ * (sqNorm v)⁻¹ * (v i * v j) * (∑ k : Fin n, v k * v k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (sqNorm v)⁻¹ * (sqNorm v)⁻¹ * (v i * v j) * sqNorm v := rfl
      _ = (sqNorm v)⁻¹ * (v i * v j) := by field_simp [hne]

theorem normalizedProj_trace {n : ℕ} {v : Fin n → ℝ} (hv : 0 < sqNorm v) :
    (normalizedProj v).trace = 1 := by
  unfold normalizedProj outerProd
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.vecMulVec v v).trace = sqNorm v := rfl
  rw [htr, inv_mul_cancel₀ (ne_of_gt hv)]

/-- **Proved Bridge (General-Dimension Power Iteration Grassmann Convergence Bound):**
For ANY dimension `n`, ANY real symmetric matrix `C = U diag(λ) Uᵀ` with leading eigenvalue
`λ_{i₀} > 0` and spectral gap `∀ i ≠ i₀, |λ_i| ≤ r λ_{i₀}` (`r ≥ 0`), and ANY initial
vector `v₀` with nonzero leading component `c_{i₀} = (Uᵀ v₀)_{i₀} ≠ 0`, the squared
Grassmann chordal distance between `normalizedProj (Cᵐ v₀)` and `u_{i₀} u_{i₀}ᵀ` satisfies
`d_chord² ≤ ((∑_{i ≠ i₀} c_i²) / c_{i₀}²) · r^{2m}`. -/
theorem powerIter_chordalSq_bound {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} {v₀ : Fin n → ℝ}
    (i₀ : Fin n) {r : ℝ} (hlam0 : 0 < lam i₀)
    (hgap : ∀ i : Fin n, i ≠ i₀ → |lam i| ≤ r * lam i₀)
    (hc0 : (Uᵀ.mulVec v₀) i₀ ≠ 0) (m : ℕ) :
    let C := spectralMat U lam
    let u₀ : Fin n → ℝ := fun a => U a i₀
    let c := Uᵀ.mulVec v₀
    chordalSq (normalizedProj (powerIter C v₀ m)) (outerProd u₀) ≤
      ((∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) / (c i₀) ^ 2) * (r ^ 2) ^ m := by
  intro C u₀ c
  have hsq_pos : 0 < sqNorm (powerIter C v₀ m) := by
    rw [powerIter_sqNorm hU hU']
    have hterm_pos : 0 < (lam i₀) ^ (2 * m) * (c i₀) ^ 2 :=
      mul_pos (pow_pos hlam0 _) (sq_pos_of_ne_zero hc0)
    have hle := Finset.single_le_sum
      (f := fun i : Fin n => (lam i) ^ (2 * m) * (c i) ^ 2)
      (fun i _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        (sq_nonneg _)) (Finset.mem_univ i₀)
    linarith
  have hu0_unit : sqNorm u₀ = 1 := by
    have h := congrFun (congrFun hU i₀) i₀
    simpa [u₀, sqNorm, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hPu0 : IsOrthProj (outerProd u₀) := by
    have h1 := normalizedProj_isOrthProj (v := u₀) (by rw [hu0_unit]; norm_num)
    simpa [normalizedProj, hu0_unit] using h1
  have htru0 : (outerProd u₀).trace = 1 := hu0_unit
  have htr_prod : (normalizedProj (powerIter C v₀ m) * outerProd u₀).trace =
      (dotProduct (powerIter C v₀ m) u₀) ^ 2 / sqNorm (powerIter C v₀ m) := by
    unfold normalizedProj
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    congr 1
    unfold Matrix.trace Matrix.diag outerProd Matrix.vecMulVec dotProduct
    simp only [Matrix.mul_apply]
    calc
      ∑ a : Fin n, ∑ b : Fin n, powerIter C v₀ m a * powerIter C v₀ m b * (u₀ b * u₀ a)
        = (∑ a : Fin n, powerIter C v₀ m a * u₀ a) * ∑ b : Fin n, powerIter C v₀ m b * u₀ b := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a : Fin n, powerIter C v₀ m a * u₀ a) ^ 2 := (sq _).symm
  have hdot_u0 : dotProduct (powerIter C v₀ m) u₀ = (lam i₀) ^ m * c i₀ := by
    rw [powerIter_coords hU hU']
    calc
      dotProduct (U.mulVec fun i => lam i ^ m * c i) u₀
        = dotProduct (fun i => lam i ^ m * c i) (Uᵀ.mulVec u₀) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = lam i₀ ^ m * c i₀ := by
            have hUu0 : Uᵀ.mulVec u₀ = Pi.single i₀ 1 := by
              ext j
              have h := congrFun (congrFun hU j) i₀
              simpa [u₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.one_apply, Pi.single_apply, eq_comm] using h
            rw [hUu0]
            simp [dotProduct, Pi.single_apply]
  rw [chordalSq_orthProj (normalizedProj_isOrthProj hsq_pos) hPu0,
      normalizedProj_trace hsq_pos, htru0, htr_prod, hdot_u0]
  have h1 : (1 + 1) / 2 - ((lam i₀) ^ m * c i₀) ^ 2 / sqNorm (powerIter C v₀ m) =
      (∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2) / sqNorm (powerIter C v₀ m) := by
    have hsplit : sqNorm (powerIter C v₀ m) =
        (lam i₀) ^ (2 * m) * (c i₀) ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2 := by
      rw [powerIter_sqNorm hU hU', ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hpow : ((lam i₀) ^ m * c i₀) ^ 2 = (lam i₀) ^ (2 * m) * (c i₀) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2]
    rw [hpow]
    have hne : sqNorm (powerIter C v₀ m) ≠ 0 := ne_of_gt hsq_pos
    field_simp [hne]
    linarith [hsplit]
  rw [h1]
  have hden_ge : (lam i₀) ^ (2 * m) * (c i₀) ^ 2 ≤ sqNorm (powerIter C v₀ m) := by
    rw [powerIter_sqNorm hU hU']
    exact Finset.single_le_sum
      (f := fun i : Fin n => (lam i) ^ (2 * m) * (c i) ^ 2)
      (fun i _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        (sq_nonneg _)) (Finset.mem_univ i₀)
  have hnum_le : ∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2 ≤
      (lam i₀) ^ (2 * m) * (r ^ 2) ^ m * ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hsq : (lam i) ^ 2 ≤ (r * lam i₀) ^ 2 := by
      rw [← sq_abs (lam i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgap i hne) 2
    have hp : (lam i) ^ (2 * m) ≤ ((r * lam i₀) ^ 2) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq m
    have hrew : ((r * lam i₀) ^ 2) ^ m = (lam i₀) ^ (2 * m) * (r ^ 2) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [hrew] at hp
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg (c i))
    linarith
  have hpos_den : 0 < (lam i₀) ^ (2 * m) * (c i₀) ^ 2 :=
    mul_pos (pow_pos hlam0 _) (sq_pos_of_ne_zero hc0)
  have hstep1 : (∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2) /
      sqNorm (powerIter C v₀ m) ≤
      (∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2) /
      ((lam i₀) ^ (2 * m) * (c i₀) ^ 2) :=
    div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
      hpos_den hden_ge
  have hstep2 : (∑ i ∈ Finset.univ.erase i₀, (lam i) ^ (2 * m) * (c i) ^ 2) /
      ((lam i₀) ^ (2 * m) * (c i₀) ^ 2) ≤
      ((lam i₀) ^ (2 * m) * (r ^ 2) ^ m * ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) /
      ((lam i₀) ^ (2 * m) * (c i₀) ^ 2) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_den)
  have hstep3 : ((lam i₀) ^ (2 * m) * (r ^ 2) ^ m * ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) /
      ((lam i₀) ^ (2 * m) * (c i₀) ^ 2) =
      ((∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) / (c i₀) ^ 2) * (r ^ 2) ^ m := by
    have hlam_ne : (lam i₀) ^ (2 * m) ≠ 0 := ne_of_gt (pow_pos hlam0 _)
    have hc_ne : (c i₀) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    field_simp [hlam_ne, hc_ne]
  linarith

/-- **Proved Bridge (General-Dimension Power Iteration Grassmann Convergence):**
Under `0 ≤ r < 1`, `chordalSq (normalizedProj (Cᵐ v₀)) (u₀ u₀ᵀ) → 0` as `m → ∞`. -/
theorem powerIter_chordalSq_tendsto {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} {v₀ : Fin n → ℝ}
    (i₀ : Fin n) {r : ℝ} (hlam0 : 0 < lam i₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgap : ∀ i : Fin n, i ≠ i₀ → |lam i| ≤ r * lam i₀)
    (hc0 : (Uᵀ.mulVec v₀) i₀ ≠ 0) :
    let C := spectralMat U lam
    let u₀ : Fin n → ℝ := fun a => U a i₀
    Tendsto (fun m => chordalSq (normalizedProj (powerIter C v₀ m)) (outerProd u₀)) atTop (nhds 0) := by
  intro C u₀
  let c := Uᵀ.mulVec v₀
  let K : ℝ := (∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) / (c i₀) ^ 2
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hup : Tendsto (fun m : ℕ => K * (r ^ 2) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt).const_mul K
  exact squeeze_zero
    (fun m => mul_nonneg (by norm_num) (frobSq_nonneg _))
    (fun m => powerIter_chordalSq_bound hU hU' i₀ hlam0 hgap hc0 m)
    hup

/-- **Proved Bridge (General-Dimension Power Iteration Rayleigh Convergence):**
Under the same spectral gap `0 ≤ r < 1`, `rayleigh C (Cᵐ v₀) → λ_{i₀}` as `m → ∞`. -/
theorem powerIter_rayleigh_tendsto {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} {v₀ : Fin n → ℝ}
    (i₀ : Fin n) {r : ℝ} (hlam0 : 0 < lam i₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgap : ∀ i : Fin n, i ≠ i₀ → |lam i| ≤ r * lam i₀)
    (hc0 : (Uᵀ.mulVec v₀) i₀ ≠ 0) :
    let C := spectralMat U lam
    Tendsto (fun m => rayleigh C (powerIter C v₀ m)) atTop (nhds (lam i₀)) := by
  intro C
  let c := Uᵀ.mulVec v₀
  let K : ℝ := (∑ i ∈ Finset.univ.erase i₀, |lam i₀ - lam i| * (c i) ^ 2) / (c i₀) ^ 2
  have hbound : ∀ m : ℕ, |rayleigh C (powerIter C v₀ m) - lam i₀| ≤ K * (r ^ 2) ^ m := by
    intro m
    have hsq_pos : 0 < sqNorm (powerIter C v₀ m) := by
      rw [powerIter_sqNorm hU hU']
      have hterm_pos : 0 < (lam i₀) ^ (2 * m) * (c i₀) ^ 2 :=
        mul_pos (pow_pos hlam0 _) (sq_pos_of_ne_zero hc0)
      have hle := Finset.single_le_sum
        (f := fun i : Fin n => (lam i) ^ (2 * m) * (c i) ^ 2)
        (fun i _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
          (sq_nonneg _)) (Finset.mem_univ i₀)
      linarith
    have hdiff : rayleigh C (powerIter C v₀ m) - lam i₀ =
        (∑ i ∈ Finset.univ.erase i₀, (lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2) /
        sqNorm (powerIter C v₀ m) := by
      unfold rayleigh
      rw [powerIter_quadForm hU hU', powerIter_sqNorm hU hU']
      have hne : ∑ i : Fin n, (lam i) ^ (2 * m) * (c i) ^ 2 ≠ 0 := by
        rw [← powerIter_sqNorm hU hU']; exact ne_of_gt hsq_pos
      rw [div_sub' hne]
      congr 1
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hz : lam i₀ ^ (2 * m + 1) * (c i₀) ^ 2 - (lam i₀ ^ (2 * m) * (c i₀) ^ 2) * lam i₀ = 0 := by
        rw [pow_succ]; ring
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]; ring
    rw [hdiff, abs_div, abs_of_pos hsq_pos]
    have hden_ge : (lam i₀) ^ (2 * m) * (c i₀) ^ 2 ≤ sqNorm (powerIter C v₀ m) := by
      rw [powerIter_sqNorm hU hU']
      exact Finset.single_le_sum
        (f := fun i : Fin n => (lam i) ^ (2 * m) * (c i) ^ 2)
        (fun i _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
          (sq_nonneg _)) (Finset.mem_univ i₀)
    have hnum_le : |∑ i ∈ Finset.univ.erase i₀, (lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2| ≤
        (lam i₀) ^ (2 * m) * (r ^ 2) ^ m *
          ∑ i ∈ Finset.univ.erase i₀, |lam i₀ - lam i| * (c i) ^ 2 := by
      calc
        |∑ i ∈ Finset.univ.erase i₀, (lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2|
          ≤ ∑ i ∈ Finset.univ.erase i₀, |(lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
              (lam i₀) ^ (2 * m) * (r ^ 2) ^ m * (|lam i₀ - lam i| * (c i) ^ 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
              have hsq : (lam i) ^ 2 ≤ (r * lam i₀) ^ 2 := by
                rw [← sq_abs (lam i)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hgap i hne) 2
              have hp : (lam i) ^ (2 * m) ≤ (lam i₀) ^ (2 * m) * (r ^ 2) ^ m := by
                have h1 : (lam i) ^ (2 * m) ≤ ((r * lam i₀) ^ 2) ^ m := by
                  rw [pow_mul]
                  exact pow_le_pow_left₀ (sq_nonneg _) hsq m
                have h2 : ((r * lam i₀) ^ 2) ^ m = (lam i₀) ^ (2 * m) * (r ^ 2) ^ m := by
                  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
                linarith
              have hpow_nn : 0 ≤ (lam i) ^ (2 * m) := by
                rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
              have habs : |(lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2| =
                  (lam i) ^ (2 * m) * (|lam i₀ - lam i| * (c i) ^ 2) := by
                rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg hpow_nn,
                    abs_of_nonneg (sq_nonneg (c i))]
                ring
              rw [habs]
              exact mul_le_mul_of_nonneg_right hp (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        _ = (lam i₀) ^ (2 * m) * (r ^ 2) ^ m *
              ∑ i ∈ Finset.univ.erase i₀, |lam i₀ - lam i| * (c i) ^ 2 := by
              rw [Finset.mul_sum]
    have hpos_den : 0 < (lam i₀) ^ (2 * m) * (c i₀) ^ 2 :=
      mul_pos (pow_pos hlam0 _) (sq_pos_of_ne_zero hc0)
    have h1 := div_le_div_of_nonneg_left (abs_nonneg (∑ i ∈ Finset.univ.erase i₀, (lam i - lam i₀) * (lam i) ^ (2 * m) * (c i) ^ 2)) hpos_den hden_ge
    have h2 := div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_den)
    have h3 : ((lam i₀) ^ (2 * m) * (r ^ 2) ^ m *
          ∑ i ∈ Finset.univ.erase i₀, |lam i₀ - lam i| * (c i) ^ 2) /
          ((lam i₀) ^ (2 * m) * (c i₀) ^ 2) = K * (r ^ 2) ^ m := by
      have hlam_ne : (lam i₀) ^ (2 * m) ≠ 0 := ne_of_gt (pow_pos hlam0 _)
      have hc_ne : (c i₀) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
      dsimp [K]; field_simp [hlam_ne, hc_ne]
    linarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hup : Tendsto (fun m : ℕ => K * (r ^ 2) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt).const_mul K
  have habs0 : Tendsto (fun m => |rayleigh C (powerIter C v₀ m) - lam i₀|) atTop (nhds 0) :=
    squeeze_zero (fun m => abs_nonneg _) hbound hup
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs0

/-! ## 3. General-dimension Subspace (Orthogonal) Iteration (`Gr(k, n)`) -/

/-- For any `n × k` matrix `Z`, `I_k + Zᵀ Z` is symmetric positive definite (hence invertible). -/
theorem one_add_gram_posDef {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (1 + Zᵀ * Z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x hx
    simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have h1 : 0 < dotProduct x x := by
      have hge : 0 ≤ dotProduct x x := sqNorm_nonneg x
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso; apply hx; ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp heq.symm
          i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
    have h2 : 0 ≤ dotProduct x ((Zᵀ * Z).mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact sqNorm_nonneg (Z.mulVec x)
    linarith

/-- Key PSD trace inequality for subspace iteration:
`tr(I_k - (I_k + Zᵀ Z)⁻¹) ≤ tr(Zᵀ Z) = frobSq Z`. -/
theorem trace_one_sub_inv_one_add_gram_le {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (1 - (1 + Zᵀ * Z)⁻¹).trace ≤ frobSq Z := by
  let M : Matrix (Fin k) (Fin k) ℝ := Zᵀ * Z
  let G : Matrix (Fin k) (Fin k) ℝ := 1 + M
  have hGpos : G.PosDef := one_add_gram_posDef Z
  have hGinv_pos : G⁻¹.PosDef := hGpos.inv
  have hGunit : IsUnit G.det := IsUnit.mk0 _ (ne_of_gt hGpos.det_pos)
  have hGmul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGunit
  have hmulG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGunit
  have hdiff : 1 - G⁻¹ = G⁻¹ * M := by
    calc
      1 - G⁻¹ = G⁻¹ * G - G⁻¹ * 1 := by rw [hGmul, mul_one]
      _ = G⁻¹ * (G - 1) := by rw [mul_sub]
      _ = G⁻¹ * M := by dsimp [G]; simp
  have hrem : M - G⁻¹ * M = M * G⁻¹ * M := by
    have hcomm : M * G⁻¹ = G⁻¹ * M := by
      have h1 : G⁻¹ * G = 1 := hGmul
      have h2 : G * G⁻¹ = 1 := hmulG
      have h3 : G⁻¹ * (1 + M) = 1 := h1
      have h4 : (1 + M) * G⁻¹ = 1 := h2
      rw [mul_add, mul_one] at h3
      rw [add_mul, one_mul] at h4
      have h5 : G⁻¹ + G⁻¹ * M = G⁻¹ + M * G⁻¹ := by rw [h3, h4]
      exact (add_left_cancel h5).symm
    calc
      M - G⁻¹ * M = (1 - G⁻¹) * M := by rw [sub_mul, one_mul]
      _ = (G⁻¹ * M) * M := by rw [hdiff]
      _ = (M * G⁻¹) * M := by rw [← hcomm]
  have hMsym : Mᵀ = M := by
    dsimp [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrem_tr_nonneg : 0 ≤ (M * G⁻¹ * M).trace := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_nonneg fun j _ => ?_
    let colj : Fin k → ℝ := fun i => M i j
    have hval : (M * G⁻¹ * M) j j = dotProduct colj (G⁻¹.mulVec colj) := by
      have hrow : ∀ i, M j i = colj i := fun i => by
        have := congrFun (congrFun hMsym i) j
        simpa [Matrix.transpose_apply, colj] using this
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [hrow y]; dsimp [colj]; ring
    rw [hval]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hGinv_pos.posSemidef).2 colj
    simpa [star_trivial] using hpsd
  have htr : (1 - G⁻¹).trace = M.trace - (M * G⁻¹ * M).trace := by
    rw [hdiff, ← hrem, Matrix.trace_sub]; ring
  unfold frobSq
  change (1 - G⁻¹).trace ≤ M.trace
  linarith

/-- Normalized `m`-step subspace iterate `W_m = Cᵐ V₀ A⁻¹ Λ₁⁻ᵐ` (same column space as `Cᵐ V₀`). -/
def subspaceIterBasis {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (Ainv : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin k) ℝ :=
  (spectralMat U lam) ^ m * V₀ * Ainv *
    Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m)

/-- Exact orthogonal projector `P_m = W_m (W_mᵀ W_m)⁻¹ W_mᵀ` onto `span(Cᵐ V₀)`. -/
def subspaceIterProj {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (Ainv : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let W := subspaceIterBasis U lam hk V₀ Ainv m
  W * (Wᵀ * W)⁻¹ * Wᵀ

/-- Trailing-block ratio matrix `Z_m` in the eigenbasis `U`. -/
def subspaceIterTail {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (Ainv : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun j b =>
    if k ≤ j.val then (lam j / lam (Fin.castLE hk b)) ^ m * ((Uᵀ * V₀ * Ainv) j b) else 0

/-- Decomposition of `Uᵀ W_m` into top identity block and trailing ratio block `Z_m`. -/
theorem subspaceIter_eigenCoords {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    (hlam_top : ∀ i : Fin k, lam (Fin.castLE hk i) ≠ 0)
    {V₀ : Matrix (Fin n) (Fin k) ℝ} {Ainv : Matrix (Fin k) (Fin k) ℝ}
    (hAinv : (leadingFrame U hk)ᵀ * V₀ * Ainv = 1) (m : ℕ) :
    Uᵀ * subspaceIterBasis U lam hk V₀ Ainv m =
      Matrix.of (fun (j : Fin n) (b : Fin k) => if j.val = b.val then (1 : ℝ) else 0) +
      subspaceIterTail U lam hk V₀ Ainv m := by
  unfold subspaceIterBasis
  rw [spectralMat_pow hU hU']
  unfold spectralMat
  have h1 : Uᵀ * (U * Matrix.diagonal (fun i => lam i ^ m) * Uᵀ * V₀ * Ainv *
      Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m)) =
      Matrix.diagonal (fun i => lam i ^ m) * (Uᵀ * V₀ * Ainv) *
        Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m) := by
    calc
      Uᵀ * (U * Matrix.diagonal (fun i => lam i ^ m) * Uᵀ * V₀ * Ainv *
          Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m))
        = (Uᵀ * U) * Matrix.diagonal (fun i => lam i ^ m) * (Uᵀ * V₀ * Ainv) *
            Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m) := by
              simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => lam i ^ m) * (Uᵀ * V₀ * Ainv) *
            Matrix.diagonal (fun i : Fin k => (lam (Fin.castLE hk i))⁻¹ ^ m) := by
              rw [hU]; simp [Matrix.mul_assoc]
  rw [h1]
  ext j b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.of_apply,
    subspaceIterTail]
  by_cases hj : j.val < k
  · have hnot : ¬ k ≤ j.val := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    let ja : Fin k := ⟨j.val, hj⟩
    have hcast : Fin.castLE hk ja = j := Fin.ext rfl
    have htop := congrFun (congrFun hAinv ja) b
    have hEq : (Uᵀ * V₀ * Ainv) j b = ((leadingFrame U hk)ᵀ * V₀ * Ainv) ja b := by
      simp only [Matrix.mul_apply, leadingFrame, Matrix.transpose_apply, Matrix.of_apply, hcast]
    rw [hEq, htop, Matrix.one_apply]
    by_cases hjb : ja = b
    · subst hjb
      have hv : j.val = ja.val := rfl
      simp only [hv, ↓reduceIte, mul_one]
      rw [← hcast, ← mul_pow, mul_inv_cancel₀ (hlam_top ja), one_pow]
    · have hv : j.val ≠ b.val := fun h => hjb (Fin.ext h)
      simp [hjb, hv]
  · have hge : k ≤ j.val := by omega
    have hne : j.val ≠ b.val := by omega
    simp only [hge, hne, ↓reduceIte, zero_add]
    rw [div_pow, div_eq_mul_inv, inv_pow]
    ring

/-- **Proved Bridge (General-Dimension Subspace Iteration Convergence on `Gr(k, n)`):**
For ANY dimension `n`, ANY rank `k ≤ n`, ANY real symmetric `C = U diag(λ) Uᵀ` with
leading eigenvalues `≥ l_min > 0` and trailing eigenvalues `|λ_j| ≤ r l_min` (`0 ≤ r < 1`),
and ANY initial `n × k` basis `V₀` whose top-`k` projection `E_kᵀ V₀` is invertible:
1. For every `m`, `P_m = subspaceIterProj U lam hk V₀ Ainv m` is an orthogonal projector of
   trace `k` fixing `span(Cᵐ V₀)`;
2. `chordalSq P_m P_k ≤ (r²)^m · frobSq Z_0`;
3. `chordalSq P_m P_k → 0` as `m → ∞`. -/
theorem subspaceIter_convergence {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {l_min r : ℝ} (hlmin : 0 < l_min) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htop : ∀ i : Fin k, l_min ≤ lam (Fin.castLE hk i))
    (hbot : ∀ j : Fin n, k ≤ j.val → |lam j| ≤ r * l_min)
    {V₀ : Matrix (Fin n) (Fin k) ℝ} {Ainv : Matrix (Fin k) (Fin k) ℝ}
    (hAinv : (leadingFrame U hk)ᵀ * V₀ * Ainv = 1) :
    let P_k := frameProj (leadingFrame U hk)
    (∀ m : ℕ,
      IsOrthProj (subspaceIterProj U lam hk V₀ Ainv m) ∧
      (subspaceIterProj U lam hk V₀ Ainv m).trace = (k : ℝ) ∧
      subspaceIterProj U lam hk V₀ Ainv m * subspaceIterBasis U lam hk V₀ Ainv m =
        subspaceIterBasis U lam hk V₀ Ainv m ∧
      chordalSq (subspaceIterProj U lam hk V₀ Ainv m) P_k ≤
        (r ^ 2) ^ m * frobSq (subspaceIterTail U lam hk V₀ Ainv 0)) ∧
    Tendsto (fun m => chordalSq (subspaceIterProj U lam hk V₀ Ainv m) P_k) atTop (nhds 0) := by
  intro P_k
  have hlam_top_ne : ∀ i : Fin k, lam (Fin.castLE hk i) ≠ 0 :=
    fun i => ne_of_gt (lt_of_lt_of_le hlmin (htop i))
  let Ikn : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j b => if j.val = b.val then (1 : ℝ) else 0
  have hIkn_gram : Iknᵀ * Ikn = 1 := by
    ext a b
    simp only [Ikn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ x : Fin n, (if x.val = a.val then (1 : ℝ) else 0) *
        (if x.val = b.val then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      have hterm : ∀ x : Fin n, (if x.val = a.val then (1 : ℝ) else 0) *
          (if x.val = b.val then (1 : ℝ) else 0) =
          if x = Fin.castLE hk a then (if a = b then 1 else 0) else 0 := by
        intro x
        by_cases hx : x = Fin.castLE hk a
        · subst hx
          by_cases hab : a = b
          · subst hab; simp
          · have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
            simp [hab, hv]
        · have hv : x.val ≠ a.val := fun h => hx (Fin.ext h)
          simp [hx, hv]
      simp_rw [hterm]
      simp
    exact hsum
  have hPerp : ∀ m : ℕ,
      let Z := subspaceIterTail U lam hk V₀ Ainv m
      Iknᵀ * Z = 0 ∧ Zᵀ * Ikn = 0 := by
    intro m Z
    have h1 : Iknᵀ * Z = 0 := by
      ext a b
      simp only [Ikn, Z, subspaceIterTail, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hja : j.val = a.val
      · have hnot : ¬ k ≤ j.val := by omega
        simp [hja, hnot]
      · simp [hja]
    refine ⟨h1, ?_⟩
    rw [← Matrix.transpose_transpose (Zᵀ * Ikn), Matrix.transpose_mul,
        Matrix.transpose_transpose, h1, Matrix.transpose_zero]
  have hmain : ∀ m : ℕ,
      IsOrthProj (subspaceIterProj U lam hk V₀ Ainv m) ∧
      (subspaceIterProj U lam hk V₀ Ainv m).trace = (k : ℝ) ∧
      subspaceIterProj U lam hk V₀ Ainv m * subspaceIterBasis U lam hk V₀ Ainv m =
        subspaceIterBasis U lam hk V₀ Ainv m ∧
      chordalSq (subspaceIterProj U lam hk V₀ Ainv m) P_k ≤
        (r ^ 2) ^ m * frobSq (subspaceIterTail U lam hk V₀ Ainv 0) := by
    intro m
    let W := subspaceIterBasis U lam hk V₀ Ainv m
    let Z := subspaceIterTail U lam hk V₀ Ainv m
    have hUW : Uᵀ * W = Ikn + Z :=
      subspaceIter_eigenCoords hU hU' hk hlam_top_ne hAinv m
    have hGram : Wᵀ * W = 1 + Zᵀ * Z := by
      calc
        Wᵀ * W = Wᵀ * (U * Uᵀ) * W := by rw [hU']; simp
        _ = (Uᵀ * W)ᵀ * (Uᵀ * W) := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
        _ = (Ikn + Z)ᵀ * (Ikn + Z) := by rw [hUW]
        _ = Iknᵀ * Ikn + Iknᵀ * Z + Zᵀ * Ikn + Zᵀ * Z := by
              rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
        _ = 1 + Zᵀ * Z := by rw [hIkn_gram, (hPerp m).1, (hPerp m).2]; simp
    have hGpos : (Wᵀ * W).PosDef := by rw [hGram]; exact one_add_gram_posDef Z
    have hGunit : IsUnit (Wᵀ * W).det := IsUnit.mk0 _ (ne_of_gt hGpos.det_pos)
    have hGinv_sym : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hPorth : IsOrthProj (subspaceIterProj U lam hk V₀ Ainv m) := by
      constructor
      · unfold subspaceIterProj Matrix.IsSymm
        change (W * (Wᵀ * W)⁻¹ * Wᵀ)ᵀ = W * (Wᵀ * W)⁻¹ * Wᵀ
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_sym,
            Matrix.mul_assoc]
      · unfold subspaceIterProj
        change W * (Wᵀ * W)⁻¹ * Wᵀ * (W * (Wᵀ * W)⁻¹ * Wᵀ) = W * (Wᵀ * W)⁻¹ * Wᵀ
        calc
          W * (Wᵀ * W)⁻¹ * Wᵀ * (W * (Wᵀ * W)⁻¹ * Wᵀ)
            = W * ((Wᵀ * W)⁻¹ * (Wᵀ * W)) * (Wᵀ * W)⁻¹ * Wᵀ := by simp [Matrix.mul_assoc]
          _ = W * (Wᵀ * W)⁻¹ * Wᵀ := by rw [Matrix.nonsing_inv_mul _ hGunit]; simp
    have hPtr : (subspaceIterProj U lam hk V₀ Ainv m).trace = (k : ℝ) := by
      unfold subspaceIterProj
      change (W * (Wᵀ * W)⁻¹ * Wᵀ).trace = (k : ℝ)
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGunit,
          Matrix.trace_one, Fintype.card_fin]
    have hPfix : subspaceIterProj U lam hk V₀ Ainv m * W = W := by
      unfold subspaceIterProj
      change W * (Wᵀ * W)⁻¹ * Wᵀ * W = W
      calc
        W * (Wᵀ * W)⁻¹ * Wᵀ * W = W * ((Wᵀ * W)⁻¹ * (Wᵀ * W)) := by simp [Matrix.mul_assoc]
        _ = W := by rw [Matrix.nonsing_inv_mul _ hGunit, Matrix.mul_one]
    have hPk_orth : IsOrthProj P_k := frameProj_isOrthProj (leadingFrame_isFrame hU hk)
    have hPk_tr : P_k.trace = (k : ℝ) := frameProj_trace (leadingFrame_isFrame hU hk)
    have hEkW : (leadingFrame U hk)ᵀ * W = 1 := by
      have hEkU : (leadingFrame U hk)ᵀ = Iknᵀ * Uᵀ := by
        ext a j
        simp only [leadingFrame, Ikn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        have hterm : ∀ x : Fin n, (if x.val = a.val then (1 : ℝ) else 0) * U j x =
            if x = Fin.castLE hk a then U j x else 0 := by
          intro x
          by_cases hx : x = Fin.castLE hk a
          · subst hx; simp
          · have hv : x.val ≠ a.val := fun h => hx (Fin.ext h)
            simp [hx, hv]
        simp_rw [hterm]
        simp
      rw [hEkU, Matrix.mul_assoc, hUW, Matrix.mul_add, hIkn_gram, (hPerp m).1, add_zero]
    have htrProd : (subspaceIterProj U lam hk V₀ Ainv m * P_k).trace = ((Wᵀ * W)⁻¹).trace := by
      unfold subspaceIterProj P_k frameProj
      change (W * (Wᵀ * W)⁻¹ * Wᵀ * (leadingFrame U hk * (leadingFrame U hk)ᵀ)).trace = _
      calc
        (W * (Wᵀ * W)⁻¹ * Wᵀ * (leadingFrame U hk * (leadingFrame U hk)ᵀ)).trace
          = ((leadingFrame U hk)ᵀ * (W * (Wᵀ * W)⁻¹ * Wᵀ * leadingFrame U hk)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (((leadingFrame U hk)ᵀ * W) * (Wᵀ * W)⁻¹ * ((leadingFrame U hk)ᵀ * W)ᵀ).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
        _ = ((Wᵀ * W)⁻¹).trace := by rw [hEkW, Matrix.transpose_one]; simp
    have hchord_le : chordalSq (subspaceIterProj U lam hk V₀ Ainv m) P_k ≤ frobSq Z := by
      rw [chordalSq_orthProj hPorth hPk_orth, hPtr, hPk_tr, htrProd, hGram]
      have hsub : ((k : ℝ) + (k : ℝ)) / 2 - ((1 + Zᵀ * Z)⁻¹).trace =
          (1 - (1 + Zᵀ * Z)⁻¹).trace := by
        rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]; ring
      rw [hsub]
      exact trace_one_sub_inv_one_add_gram_le Z
    have hfrob_le : frobSq Z ≤ (r ^ 2) ^ m * frobSq (subspaceIterTail U lam hk V₀ Ainv 0) := by
      rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp [Z, subspaceIterTail]
      by_cases hge : k ≤ j.val
      · simp only [hge, ↓reduceIte, pow_zero, one_mul]
        have hratio : |lam j / lam (Fin.castLE hk b)| ≤ r := by
          rw [abs_div, abs_of_pos (lt_of_lt_of_le hlmin (htop b))]
          rw [div_le_iff₀ (lt_of_lt_of_le hlmin (htop b))]
          calc
            |lam j| ≤ r * l_min := hbot j hge
            _ ≤ r * lam (Fin.castLE hk b) := mul_le_mul_of_nonneg_left (htop b) hr0
        have hsq : (lam j / lam (Fin.castLE hk b)) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hratio 2
        have hp : ((lam j / lam (Fin.castLE hk b)) ^ m) ^ 2 ≤ (r ^ 2) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq m
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      · simp [hge]
    exact ⟨hPorth, hPtr, hPfix, le_trans hchord_le hfrob_le⟩
  refine ⟨hmain, ?_⟩
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hup : Tendsto (fun m : ℕ => (r ^ 2) ^ m * frobSq (subspaceIterTail U lam hk V₀ Ainv 0))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt).mul_const _
  exact squeeze_zero
    (fun m => mul_nonneg (by norm_num) (frobSq_nonneg _))
    (fun m => (hmain m).2.2.2)
    hup

end SubspaceBridge2.PowerSubspaceIter
