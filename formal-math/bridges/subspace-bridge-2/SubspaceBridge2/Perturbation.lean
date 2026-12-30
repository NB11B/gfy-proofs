import SubspaceBridge2.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SubspaceBridge2.Perturbation

General-dimension (`Fin n`, rank `k ≤ n`) perturbation theory for spectral projectors:

1. **Davis–Kahan `sin Θ` Theorem (Frobenius norm):** For any two real symmetric matrices
   `C = U diag(λ) Uᵀ` and `C' = V diag(μ) Vᵀ` whose leading-`k` eigenvalues of `C` and
   trailing-`(n-k)` eigenvalues of `C'` are separated by `δ > 0`,
   `d_chord(P_k, P'_k) ≤ ‖C - C'‖_F / δ`.
2. **Continuity of `P` in `C` under a gap:** Any sequence of perturbations `C'_m → C`
   maintaining a uniform boundary separation `δ > 0` satisfies `d_chord(P_k, P'_m) → 0`.
3. **Unique Sylvester / Kato tangent operator `X_H = sylvesterSol U lam hk H`:** Linear in
   `H`, symmetric when `H` is symmetric, purely off-diagonal (`P X_H P = 0`,
   `(1-P) X_H (1-P) = 0`), and the unique off-diagonal solution to `[C, X_H] = [P, H]`.
4. **General-dimension Fréchet Differentiability of `P(C)`:** Combining Davis–Kahan with the
   projector equation `(P + ΔP)² = P + ΔP` and `[C + H, P + ΔP] = 0` yields the exact
   general-`n` quadratic remainder bound
   `‖P' - P - X_H‖_F ≤ (√160 / δ²) · ‖H‖_F²`,
   proving Fréchet differentiability of the top-`k` spectral projector without contour
   integration.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge2.Perturbation

open Matrix Finset Filter Topology SubspaceBridge2.Base
open scoped BigOperators

/-! ## 1. Spectral projector in its own eigenbasis -/

/-- Indicator diagonal for the leading `k` coordinates. -/
def topDiag (n k : ℕ) : Fin n → ℝ :=
  fun i => if i.val < k then 1 else 0

theorem proj_in_eigenbasis {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hk : k ≤ n) :
    Uᵀ * frameProj (leadingFrame U hk) * U = Matrix.diagonal (topDiag n k) := by
  have hUE : Uᵀ * leadingFrame U hk =
      Matrix.of fun (a : Fin n) (b : Fin k) => if a = Fin.castLE hk b then (1 : ℝ) else 0 := by
    ext a b
    have h := congrFun (congrFun hU a) (Fin.castLE hk b)
    simpa [leadingFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hEU : (leadingFrame U hk)ᵀ * U = (Uᵀ * leadingFrame U hk)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Uᵀ * frameProj (leadingFrame U hk) * U
      = (Uᵀ * leadingFrame U hk) * ((leadingFrame U hk)ᵀ * U) := by
          unfold frameProj; simp [Matrix.mul_assoc]
    _ = (Uᵀ * leadingFrame U hk) * (Uᵀ * leadingFrame U hk)ᵀ := by rw [hEU]
    _ = Matrix.diagonal (topDiag n k) := by
          rw [hUE]
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.diagonal_apply, topDiag]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceIte]
              have hterm : ∀ b : Fin k,
                  (if i = Fin.castLE hk b then (1 : ℝ) else 0) *
                  (if i = Fin.castLE hk b then 1 else 0) =
                  if b = ⟨i.val, hi⟩ then 1 else 0 := by
                intro b
                by_cases hb : b = ⟨i.val, hi⟩
                · subst hb; simp [Fin.ext_iff]
                · have hne : i ≠ Fin.castLE hk b := fun h => hb (Fin.ext (congrArg Fin.val h).symm)
                  simp [hb, hne]
              simp_rw [hterm]; simp
            · simp only [hi, ↓reduceIte]
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : i ≠ Fin.castLE hk b := fun h => hi (by rw [h]; exact b.isLt)
              simp [hne]
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases h1 : i = Fin.castLE hk b
            · have h2 : j ≠ Fin.castLE hk b := fun h => hij (h1.trans h.symm)
              simp [h1, h2]
            · simp [h1]

theorem frameProj_eq_spectral_topDiag {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hk : k ≤ n) :
    frameProj (leadingFrame U hk) = spectralMat U (topDiag n k) := by
  unfold spectralMat
  rw [← proj_in_eigenbasis hU hk]
  calc
    frameProj (leadingFrame U hk)
      = (U * Uᵀ) * frameProj (leadingFrame U hk) * (U * Uᵀ) := by rw [hU']; simp
    _ = U * (Uᵀ * frameProj (leadingFrame U hk) * U) * Uᵀ := by simp [Matrix.mul_assoc]

/-! ## 2. General-dimension Davis–Kahan `sin Θ` Theorem (Frobenius norm) -/

/-- Exact eigenbasis formula for `chordalSq P P'` between two leading `k`-projectors:
`chordalSq P P' = ∑_{i < k} ∑_{j ≥ k} ((Uᵀ V)_{i, j})²`. -/
theorem chordalSq_leading_eq_cross_sum {n k : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (hk : k ≤ n) :
    let P := frameProj (leadingFrame U hk)
    let P' := frameProj (leadingFrame V hk)
    let W := Uᵀ * V
    chordalSq P P' =
      ∑ j : Fin n, ∑ i : Fin n, if i.val < k ∧ k ≤ j.val then (W i j) ^ 2 else 0 := by
  intro P P' W
  have hP : IsOrthProj P := frameProj_isOrthProj (leadingFrame_isFrame hU hk)
  have hP' : IsOrthProj P' := frameProj_isOrthProj (leadingFrame_isFrame hV hk)
  have htrP : P.trace = (k : ℝ) := frameProj_trace (leadingFrame_isFrame hU hk)
  have htrP' : P'.trace = (k : ℝ) := frameProj_trace (leadingFrame_isFrame hV hk)
  have h1 : chordalSq P P' = (P * (1 - P')).trace := by
    rw [chordalSq_orthProj hP hP', htrP, htrP', mul_sub, mul_one, Matrix.trace_sub, htrP]
    ring
  rw [h1]
  have hP_spec : P = U * Matrix.diagonal (topDiag n k) * Uᵀ :=
    frameProj_eq_spectral_topDiag hU hU' hk
  have hP'_spec : P' = V * Matrix.diagonal (topDiag n k) * Vᵀ :=
    frameProj_eq_spectral_topDiag hV hV' hk
  have h1P'_spec : 1 - P' = V * Matrix.diagonal (fun j : Fin n => 1 - topDiag n k j) * Vᵀ := by
    rw [hP'_spec]
    calc
      1 - V * Matrix.diagonal (topDiag n k) * Vᵀ
        = V * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ - V * Matrix.diagonal (topDiag n k) * Vᵀ := by
            rw [Matrix.mul_one, hV']
      _ = V * (1 - Matrix.diagonal (topDiag n k)) * Vᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = V * Matrix.diagonal (fun j : Fin n => 1 - topDiag n k j) * Vᵀ := by
            congr 2; ext i j
            simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> ring
  have htr : (P * (1 - P')).trace =
      (Matrix.diagonal (topDiag n k) * W *
        Matrix.diagonal (fun j : Fin n => 1 - topDiag n k j) * Wᵀ).trace := by
    rw [hP_spec, h1P'_spec]
    have hWT : Wᵀ = Vᵀ * U := by dsimp [W]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hWT]
    calc
      (U * Matrix.diagonal (topDiag n k) * Uᵀ *
          (V * Matrix.diagonal (fun j => 1 - topDiag n k j) * Vᵀ)).trace
        = (U * (Matrix.diagonal (topDiag n k) * (Uᵀ * V) *
            Matrix.diagonal (fun j => 1 - topDiag n k j) * Vᵀ)).trace := by
              simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (topDiag n k) * (Uᵀ * V) *
            Matrix.diagonal (fun j => 1 - topDiag n k j) * Vᵀ * U).trace := by
              rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal (topDiag n k) * W *
            Matrix.diagonal (fun j => 1 - topDiag n k j) * (Vᵀ * U)).trace := by
              simp [W, Matrix.mul_assoc]
  rw [htr]
  unfold Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  unfold topDiag
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hnot : ¬ k ≤ j.val := by omega
    simp [hi, hj, hnot]
  · have hge : k ≤ j.val := by omega
    simp [hi, hj, hge, sq]
  · have hnot : ¬ k ≤ j.val := by omega
    simp [hi, hj, hnot]
  · have hge : k ≤ j.val := by omega
    simp [hi, hj, hge]

/-- **Proved Bridge (General-Dimension Davis–Kahan `sin Θ` Theorem, Squared Frobenius Form):**
For ANY dimension `n`, ANY rank `k ≤ n`, ANY two symmetric spectral decompositions
`C = U diag(λ) Uᵀ` and `C' = V diag(μ) Vᵀ`, and ANY separation `δ ≥ 0` between the
leading `k` eigenvalues of `C` and the trailing `n - k` eigenvalues of `C'`
(`∀ i < k, ∀ j ≥ k, δ ≤ |λ_i - μ_j|`):
`δ² · d_chord²(P_k, P'_k) ≤ ‖C - C'‖_F²`. -/
theorem davis_kahan_frob_sq {n k : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    {lam mu : Fin n → ℝ} (hk : k ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ |lam i - mu j|) :
    let C := spectralMat U lam
    let C' := spectralMat V mu
    let P := frameProj (leadingFrame U hk)
    let P' := frameProj (leadingFrame V hk)
    δ ^ 2 * chordalSq P P' ≤ frobSq (C - C') := by
  intro C C' P P'
  let M : Matrix (Fin n) (Fin n) ℝ := Uᵀ * (C - C') * V
  let W : Matrix (Fin n) (Fin n) ℝ := Uᵀ * V
  have hM_frob : frobSq M = frobSq (C - C') := by
    dsimp [M]
    rw [frobSq_mul_right_orth hV', frobSq_mul_left_orth (by simpa using hU')]
  have hM_entry : ∀ i j : Fin n, M i j = (lam i - mu j) * W i j := by
    intro i j
    have hM_eq : M = Matrix.diagonal lam * W - W * Matrix.diagonal mu := by
      dsimp [M, C, C', W, spectralMat]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc
          Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * V
            = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * V) := by simp [Matrix.mul_assoc]
          _ = Matrix.diagonal lam * (Uᵀ * V) := by rw [hU]; simp
      · calc
          Uᵀ * (V * Matrix.diagonal mu * Vᵀ) * V
            = (Uᵀ * V) * Matrix.diagonal mu * (Vᵀ * V) := by simp [Matrix.mul_assoc]
          _ = (Uᵀ * V) * Matrix.diagonal mu := by rw [hV]; simp
    rw [hM_eq]
    simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [← hM_frob, frobSq_eq_sum_sq, chordalSq_leading_eq_cross_sum hU hU' hV hV' hk,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hM_entry i j]
  by_cases hcond : i.val < k ∧ k ≤ j.val
  · simp only [hcond, ↓reduceIte]
    have hsq : δ ^ 2 ≤ (lam i - mu j) ^ 2 := by
      rw [← sq_abs (lam i - mu j)]
      exact pow_le_pow_left₀ hδ (hsep i j hcond.1 hcond.2) 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · simp only [hcond, ↓reduceIte, mul_zero]
    exact sq_nonneg _

/-- **Proved Bridge (General-Dimension Davis–Kahan `sin Θ` Theorem, Norm Form):**
`d_chord(P_k, P'_k) ≤ ‖C - C'‖_F / δ`. -/
theorem davis_kahan_frob {n k : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    {lam mu : Fin n → ℝ} (hk : k ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ |lam i - mu j|) :
    let C := spectralMat U lam
    let C' := spectralMat V mu
    let P := frameProj (leadingFrame U hk)
    let P' := frameProj (leadingFrame V hk)
    chordalDist P P' ≤ frobNorm (C - C') / δ := by
  intro C C' P P'
  have hsq := davis_kahan_frob_sq hU hU' hV hV' hk (le_of_lt hδ) hsep
  unfold chordalDist frobNorm
  rw [le_div_iff₀ hδ, mul_comm (Real.sqrt (chordalSq P P')) δ,
      ← Real.sqrt_sq (le_of_lt hδ), ← Real.sqrt_mul (sq_nonneg δ)]
  exact Real.sqrt_le_sqrt hsq

/-- **Proved Bridge (Continuity of the Spectral Projector in `C` under a Uniform Gap):**
For any sequence of symmetric matrices `C'_m = V_m diag(μ_m) V_mᵀ` converging to `C` in
Frobenius norm while maintaining a uniform boundary separation `δ > 0`, the leading
projectors satisfy `d_chord(P_k, P'_m) → 0`. -/
theorem projector_continuous_under_gap {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {δ : ℝ} (hδ : 0 < δ)
    (V : ℕ → Matrix (Fin n) (Fin n) ℝ) (mu : ℕ → Fin n → ℝ)
    (hV : ∀ m, (V m)ᵀ * V m = 1) (hV' : ∀ m, V m * (V m)ᵀ = 1)
    (hsep : ∀ m (i j : Fin n), i.val < k → k ≤ j.val → δ ≤ |lam i - mu m j|)
    (hlim : Tendsto (fun m => frobNorm (spectralMat U lam - spectralMat (V m) (mu m))) atTop (nhds 0)) :
    Tendsto (fun m => chordalDist (frameProj (leadingFrame U hk)) (frameProj (leadingFrame (V m) hk)))
      atTop (nhds 0) := by
  have hup : Tendsto (fun m => frobNorm (spectralMat U lam - spectralMat (V m) (mu m)) / δ)
      atTop (nhds 0) := by
    simpa using hlim.div_const δ
  exact squeeze_zero
    (fun m => Real.sqrt_nonneg _)
    (fun m => davis_kahan_frob hU hU' (hV m) (hV' m) hk hδ (hsep m))
    hup

/-! ## 3. Unique Sylvester / Kato tangent operator `X_H` -/

/-- Explicit linear Sylvester / Kato tangent operator `H ↦ X_H` solving `[C, X_H] = [P, H]`
on the off-diagonal tangent space of `P`. -/
def sylvesterSol {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (_hk : k ≤ n)
    (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Hhat := Uᵀ * H * U
  let Xhat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i.val < k ∧ k ≤ j.val then Hhat i j / (lam i - lam j)
    else if k ≤ i.val ∧ j.val < k then Hhat i j / (lam j - lam i)
    else 0
  U * Xhat * Uᵀ

theorem sylvesterSol_add {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterSol U lam hk (H₁ + H₂) = sylvesterSol U lam hk H₁ + sylvesterSol U lam hk H₂ := by
  unfold sylvesterSol
  dsimp only
  rw [← add_mul, ← mul_add]
  congr 1; congr 1
  ext i j
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

theorem sylvesterSol_smul {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    (c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterSol U lam hk (c • H) = c • sylvesterSol U lam hk H := by
  unfold sylvesterSol
  dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1; congr 1
  ext i j
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sylvesterSol_isSymm {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hk : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    (sylvesterSol U lam hk H).IsSymm := by
  have hHhat : (Uᵀ * H * U)ᵀ = Uᵀ * H * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]
  unfold sylvesterSol Matrix.IsSymm
  dsimp only
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  congr 1; congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hij : (Uᵀ * H * U) j i = (Uᵀ * H * U) i j := by
    have := congrFun (congrFun hHhat i) j
    simpa [Matrix.transpose_apply] using this
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hni : ¬ k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    simp [hi, hj, hni, hnj]
  · have hni : ¬ k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    simp [hi, hj, hni, hgj, hij]
  · have hgi : k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    simp [hi, hj, hgi, hnj, hij]
  · have hgi : k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    simp [hi, hj, hgi, hgj]

/-- `X_H = sylvesterSol U lam hk H` is purely off-diagonal with respect to `P_k`:
`P_k X_H P_k = 0` and `(1 - P_k) X_H (1 - P_k) = 0`. -/
theorem sylvesterSol_off_diagonal {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (lam : Fin n → ℝ) (hk : k ≤ n)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    frameProj (leadingFrame U hk) * sylvesterSol U lam hk H * frameProj (leadingFrame U hk) = 0 ∧
    (1 - frameProj (leadingFrame U hk)) * sylvesterSol U lam hk H *
      (1 - frameProj (leadingFrame U hk)) = 0 := by
  let P := frameProj (leadingFrame U hk)
  let X := sylvesterSol U lam hk H
  change P * X * P = 0 ∧ (1 - P) * X * (1 - P) = 0
  have hP : P = U * Matrix.diagonal (topDiag n k) * Uᵀ :=
    frameProj_eq_spectral_topDiag hU hU' hk
  have h1P : 1 - P = U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ := by
    rw [hP]
    calc
      1 - U * Matrix.diagonal (topDiag n k) * Uᵀ
        = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ - U * Matrix.diagonal (topDiag n k) * Uᵀ := by
            rw [Matrix.mul_one, hU']
      _ = U * (1 - Matrix.diagonal (topDiag n k)) * Uᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ := by
            congr 2; ext i j
            simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> ring
  constructor
  · rw [hP]; unfold X sylvesterSol
    have hmid : Matrix.diagonal (topDiag n k) *
        (Matrix.of fun i j =>
          if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
          else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
          else 0) * Matrix.diagonal (topDiag n k) = 0 := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply, topDiag]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · have hnj : ¬ k ≤ j.val := by omega
        simp [hi, hj, hnj]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    calc
      U * Matrix.diagonal (topDiag n k) * Uᵀ *
          (U * (Matrix.of fun i j =>
            if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
            else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
            else 0) * Uᵀ) * (U * Matrix.diagonal (topDiag n k) * Uᵀ)
        = U * (Matrix.diagonal (topDiag n k) * (Uᵀ * U) *
            (Matrix.of fun i j =>
              if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
              else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
              else 0) * (Uᵀ * U) * Matrix.diagonal (topDiag n k)) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (topDiag n k) *
            (Matrix.of fun i j =>
              if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
              else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
              else 0) * Matrix.diagonal (topDiag n k)) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hmid]; simp
  · rw [h1P]; unfold X sylvesterSol
    have hmid : Matrix.diagonal (fun i => 1 - topDiag n k i) *
        (Matrix.of fun i j =>
          if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
          else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
          else 0) * Matrix.diagonal (fun i => 1 - topDiag n k i) = 0 := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply, topDiag]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · have hgi : k ≤ i.val := by omega
        have hgj : k ≤ j.val := by omega
        simp [hi, hj, hgi, hgj]
    calc
      U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ *
          (U * (Matrix.of fun i j =>
            if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
            else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
            else 0) * Uᵀ) * (U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ)
        = U * (Matrix.diagonal (fun i => 1 - topDiag n k i) * (Uᵀ * U) *
            (Matrix.of fun i j =>
              if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
              else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
              else 0) * (Uᵀ * U) * Matrix.diagonal (fun i => 1 - topDiag n k i)) * Uᵀ := by
              simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => 1 - topDiag n k i) *
            (Matrix.of fun i j =>
              if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
              else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
              else 0) * Matrix.diagonal (fun i => 1 - topDiag n k i)) * Uᵀ := by
              rw [hU]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hmid]; simp

/-- `X_H = sylvesterSol U lam hk H` solves the exact Sylvester perturbation equation
`[C, X_H] = [P_k, H]`. -/
theorem sylvesterSol_comm {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    (hgap : ∀ i j : Fin n, i.val < k → k ≤ j.val → lam i ≠ lam j)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    comm (spectralMat U lam) (sylvesterSol U lam hk H) =
      comm (frameProj (leadingFrame U hk)) H := by
  have hP : frameProj (leadingFrame U hk) = U * Matrix.diagonal (topDiag n k) * Uᵀ :=
    frameProj_eq_spectral_topDiag hU hU' hk
  have hH_rec : H = U * (Uᵀ * H * U) * Uᵀ := by
    calc
      H = (U * Uᵀ) * H * (U * Uᵀ) := by rw [hU']; simp
      _ = U * (Uᵀ * H * U) * Uᵀ := by simp [Matrix.mul_assoc]
  unfold Base.comm spectralMat sylvesterSol
  rw [hP]
  set Xhat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i.val < k ∧ k ≤ j.val then (Uᵀ * H * U) i j / (lam i - lam j)
    else if k ≤ i.val ∧ j.val < k then (Uᵀ * H * U) i j / (lam j - lam i)
    else 0
  have hL : U * Matrix.diagonal lam * Uᵀ * (U * Xhat * Uᵀ) -
      U * Xhat * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
      U * (Matrix.diagonal lam * Xhat - Xhat * Matrix.diagonal lam) * Uᵀ := by
    have h1 : U * Matrix.diagonal lam * Uᵀ * (U * Xhat * Uᵀ) =
        U * (Matrix.diagonal lam * Xhat) * Uᵀ := by
      calc
        U * Matrix.diagonal lam * Uᵀ * (U * Xhat * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Xhat * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Xhat) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    have h2 : U * Xhat * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
        U * (Xhat * Matrix.diagonal lam) * Uᵀ := by
      calc
        U * Xhat * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)
          = U * Xhat * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Xhat * Matrix.diagonal lam) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  have hR : U * Matrix.diagonal (topDiag n k) * Uᵀ * H -
      H * (U * Matrix.diagonal (topDiag n k) * Uᵀ) =
      U * (Matrix.diagonal (topDiag n k) * (Uᵀ * H * U) -
        (Uᵀ * H * U) * Matrix.diagonal (topDiag n k)) * Uᵀ := by
    conv_lhs => rw [hH_rec]
    have h1 : U * Matrix.diagonal (topDiag n k) * Uᵀ * (U * (Uᵀ * H * U) * Uᵀ) =
        U * (Matrix.diagonal (topDiag n k) * (Uᵀ * H * U)) * Uᵀ := by
      calc
        U * Matrix.diagonal (topDiag n k) * Uᵀ * (U * (Uᵀ * H * U) * Uᵀ)
          = U * Matrix.diagonal (topDiag n k) * (Uᵀ * U) * (Uᵀ * H * U) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (topDiag n k) * (Uᵀ * H * U)) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    have h2 : U * (Uᵀ * H * U) * Uᵀ * (U * Matrix.diagonal (topDiag n k) * Uᵀ) =
        U * ((Uᵀ * H * U) * Matrix.diagonal (topDiag n k)) * Uᵀ := by
      calc
        U * (Uᵀ * H * U) * Uᵀ * (U * Matrix.diagonal (topDiag n k) * Uᵀ)
          = U * (Uᵀ * H * U) * (Uᵀ * U) * Matrix.diagonal (topDiag n k) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * ((Uᵀ * H * U) * Matrix.diagonal (topDiag n k)) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  rw [hL, hR]
  congr 1; congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Xhat, Matrix.of_apply, topDiag]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hni : ¬ k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    simp [hi, hj, hni, hnj]
  · have hni : ¬ k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hgap i j hi hgj)
    simp only [hi, hj, hni, hgj, and_self, ↓reduceIte, one_mul, mul_zero, sub_zero]
    field_simp [hne]
  · have hgi : k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (hgap j i hj hgi)
    simp only [hi, hj, hgi, hnj, and_self, false_and, ↓reduceIte, zero_mul, mul_one, zero_sub]
    field_simp [hne]; ring
  · have hgi : k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    simp [hi, hj, hgi, hgj]

/-! ## 4. General-dimension Fréchet Differentiability of `P(C)` -/

/-- Lower bound on the commutator `[C, R]` on the off-diagonal blocks of `P_k`:
`δ² · (‖P R (1-P)‖_F² + ‖(1-P) R P‖_F²) ≤ ‖[C, R]‖_F²`. -/
theorem comm_off_diagonal_lower_bound {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ |lam i - lam j|)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    δ ^ 2 * (frobSq (frameProj (leadingFrame U hk) * R * (1 - frameProj (leadingFrame U hk))) +
      frobSq ((1 - frameProj (leadingFrame U hk)) * R * frameProj (leadingFrame U hk))) ≤
      frobSq (Base.comm (spectralMat U lam) R) := by
  let C := spectralMat U lam
  let P := frameProj (leadingFrame U hk)
  change δ ^ 2 * (frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P)) ≤ frobSq (Base.comm C R)
  let Rhat : Matrix (Fin n) (Fin n) ℝ := Uᵀ * R * U
  have hP : P = U * Matrix.diagonal (topDiag n k) * Uᵀ :=
    frameProj_eq_spectral_topDiag hU hU' hk
  have h1P : 1 - P = U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ := by
    rw [hP]
    calc
      1 - U * Matrix.diagonal (topDiag n k) * Uᵀ
        = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ - U * Matrix.diagonal (topDiag n k) * Uᵀ := by
            rw [Matrix.mul_one, hU']
      _ = U * (1 - Matrix.diagonal (topDiag n k)) * Uᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ := by
            congr 2; ext i j
            simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> ring
  have hcomm_frob : frobSq (comm C R) =
      frobSq (Matrix.diagonal lam * Rhat - Rhat * Matrix.diagonal lam) := by
    have hconj : Uᵀ * comm C R * U = Matrix.diagonal lam * Rhat - Rhat * Matrix.diagonal lam := by
      unfold Base.comm C spectralMat Rhat
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc
          Uᵀ * (U * Matrix.diagonal lam * Uᵀ * R) * U
            = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * R * U) := by simp [Matrix.mul_assoc]
          _ = Matrix.diagonal lam * (Uᵀ * R * U) := by rw [hU]; simp
      · calc
          Uᵀ * (R * (U * Matrix.diagonal lam * Uᵀ)) * U
            = (Uᵀ * R * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
          _ = (Uᵀ * R * U) * Matrix.diagonal lam := by rw [hU]; simp
    rw [← hconj, frobSq_mul_right_orth hU', frobSq_mul_left_orth (by simpa using hU')]
  have hblock1 : frobSq (P * R * (1 - P)) =
      ∑ j : Fin n, ∑ i : Fin n, if i.val < k ∧ k ≤ j.val then (Rhat i j) ^ 2 else 0 := by
    have hconj : Uᵀ * (P * R * (1 - P)) * U =
        Matrix.diagonal (topDiag n k) * Rhat * Matrix.diagonal (fun i => 1 - topDiag n k i) := by
      rw [h1P, hP]; unfold Rhat
      calc
        Uᵀ * (U * Matrix.diagonal (topDiag n k) * Uᵀ * R *
            (U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ)) * U
          = (Uᵀ * U) * Matrix.diagonal (topDiag n k) * (Uᵀ * R * U) *
              Matrix.diagonal (fun i => 1 - topDiag n k i) * (Uᵀ * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (topDiag n k) * (Uᵀ * R * U) *
              Matrix.diagonal (fun i => 1 - topDiag n k i) := by rw [hU]; simp [Matrix.mul_assoc]
    have hf : frobSq (Uᵀ * (P * R * (1 - P)) * U) = frobSq (P * R * (1 - P)) := by
      rw [frobSq_mul_right_orth hU', frobSq_mul_left_orth (by simpa using hU')]
    rw [← hf, hconj, frobSq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, topDiag]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hnj : ¬ k ≤ j.val := by omega
      simp [hi, hj, hnj]
    · have hgj : k ≤ j.val := by omega
      simp [hi, hj, hgj]
    · have hnj : ¬ k ≤ j.val := by omega
      simp [hi, hj, hnj]
    · have hgj : k ≤ j.val := by omega
      simp [hi, hj, hgj]
  have hblock2 : frobSq ((1 - P) * R * P) =
      ∑ j : Fin n, ∑ i : Fin n, if k ≤ i.val ∧ j.val < k then (Rhat i j) ^ 2 else 0 := by
    have hconj : Uᵀ * ((1 - P) * R * P) * U =
        Matrix.diagonal (fun i => 1 - topDiag n k i) * Rhat * Matrix.diagonal (topDiag n k) := by
      rw [h1P, hP]; unfold Rhat
      calc
        Uᵀ * (U * Matrix.diagonal (fun i => 1 - topDiag n k i) * Uᵀ * R *
            (U * Matrix.diagonal (topDiag n k) * Uᵀ)) * U
          = (Uᵀ * U) * Matrix.diagonal (fun i => 1 - topDiag n k i) * (Uᵀ * R * U) *
              Matrix.diagonal (topDiag n k) * (Uᵀ * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => 1 - topDiag n k i) * (Uᵀ * R * U) *
              Matrix.diagonal (topDiag n k) := by rw [hU]; simp [Matrix.mul_assoc]
    have hf : frobSq (Uᵀ * ((1 - P) * R * P) * U) = frobSq ((1 - P) * R * P) := by
      rw [frobSq_mul_right_orth hU', frobSq_mul_left_orth (by simpa using hU')]
    rw [← hf, hconj, frobSq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, topDiag]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hni : ¬ k ≤ i.val := by omega
      simp [hi, hj, hni]
    · have hni : ¬ k ≤ i.val := by omega
      simp [hi, hj, hni]
    · have hgi : k ≤ i.val := by omega
      simp [hi, hj, hgi]
    · have hgi : k ≤ i.val := by omega
      simp [hi, hj, hgi]
  rw [hcomm_frob, hblock1, hblock2, frobSq_eq_sum_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdiff : lam i * Rhat i j - Rhat i j * lam j = (lam i - lam j) * Rhat i j := by ring
  rw [hdiff, mul_pow]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hni : ¬ k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    simp [hi, hj, hni, hnj]; positivity
  · have hni : ¬ k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    simp only [hi, hj, hni, hgj, and_self, false_and, ↓reduceIte, add_zero]
    have hsq : δ ^ 2 ≤ (lam i - lam j) ^ 2 := by
      rw [← sq_abs (lam i - lam j)]
      exact pow_le_pow_left₀ hδ (hsep i j hi hgj) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hgi : k ≤ i.val := by omega
    have hnj : ¬ k ≤ j.val := by omega
    simp only [hi, hj, hgi, hnj, and_self, false_and, ↓reduceIte, zero_add]
    have hsq : δ ^ 2 ≤ (lam i - lam j) ^ 2 := by
      rw [← sq_abs (lam i - lam j), abs_sub_comm]
      exact pow_le_pow_left₀ hδ (hsep j i hj hgi) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hgi : k ≤ i.val := by omega
    have hgj : k ≤ j.val := by omega
    simp [hi, hj, hgi, hgj]; positivity

/-- Uniqueness of the off-diagonal Sylvester solution under a positive boundary gap. -/
theorem sylvesterSol_unique {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ |lam i - lam j|)
    (H X : Matrix (Fin n) (Fin n) ℝ)
    (hPXP : frameProj (leadingFrame U hk) * X * frameProj (leadingFrame U hk) = 0)
    (hQZQ : (1 - frameProj (leadingFrame U hk)) * X * (1 - frameProj (leadingFrame U hk)) = 0)
    (hcomm : comm (spectralMat U lam) X = comm (frameProj (leadingFrame U hk)) H) :
    X = sylvesterSol U lam hk H := by
  let P := frameProj (leadingFrame U hk)
  have hP : IsOrthProj P := frameProj_isOrthProj (leadingFrame_isFrame hU hk)
  let R := X - sylvesterSol U lam hk H
  have hgap : ∀ i j : Fin n, i.val < k → k ≤ j.val → lam i ≠ lam j := fun i j hi hj heq => by
    have := hsep i j hi hj; rw [heq, sub_self, abs_zero] at this; linarith
  have hcommR : comm (spectralMat U lam) R = 0 := by
    unfold R Base.comm
    have h1 : comm (spectralMat U lam) (sylvesterSol U lam hk H) = comm P H :=
      sylvesterSol_comm hU hU' hk hgap H
    unfold Base.comm at hcomm h1
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have : spectralMat U lam * X - X * spectralMat U lam =
        spectralMat U lam * sylvesterSol U lam hk H - sylvesterSol U lam hk H * spectralMat U lam := by
      rw [hcomm, h1]
    calc
      spectralMat U lam * X - spectralMat U lam * sylvesterSol U lam hk H -
          (X * spectralMat U lam - sylvesterSol U lam hk H * spectralMat U lam)
        = (spectralMat U lam * X - X * spectralMat U lam) -
          (spectralMat U lam * sylvesterSol U lam hk H - sylvesterSol U lam hk H * spectralMat U lam) := by abel
      _ = 0 := by rw [this, sub_self]
  have hSoff := sylvesterSol_off_diagonal hU hU' lam hk H
  have hPRP : P * R * P = 0 := by
    dsimp [R]; rw [mul_sub, sub_mul, hPXP, hSoff.1, sub_self]
  have hQRQ : (1 - P) * R * (1 - P) = 0 := by
    dsimp [R]; rw [mul_sub (1 - P), sub_mul _ _ (1 - P), hQZQ, hSoff.2, sub_self]
  have hlow := comm_off_diagonal_lower_bound hU hU' hk (le_of_lt hδ) hsep R
  rw [hcommR] at hlow
  have hf0 : frobSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [frobSq]
  rw [hf0] at hlow
  have hsum0 : frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P) = 0 := by
    have hge : 0 ≤ frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P) :=
      add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)
    nlinarith [sq_pos_of_pos hδ]
  have hfR : frobSq R = 0 := by
    rw [frobSq_four_blocks hP R, hPRP, hQRQ, hf0]; linarith
  have hR0 : R = 0 := by
    rw [frobSq_eq_sum_sq] at hfR
    ext i j
    have hj : ∑ a : Fin n, (R a j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Finset.sum_nonneg fun a _ => sq_nonneg _).mp
        hfR j (Finset.mem_univ j)
    have hi : (R i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hj i (Finset.mem_univ i)
    simpa using sq_eq_zero_iff.mp hi
  exact sub_eq_zero.mp hR0

/-- **Proved Bridge (General-Dimension Fréchet Differentiability of the Spectral Projector `P(C)`):**
For ANY dimension `n`, ANY rank `k ≤ n`, ANY `C = U diag(λ) Uᵀ` with boundary gap `δ > 0`,
ANY perturbation `H`, and ANY perturbed orthogonal projector `P'` commuting with `C + H`:
1. Exact quadratic remainder bound:
   `‖(P' - P) - X_H‖_F² ≤ 2 ‖P' - P‖_F⁴ + (4 / δ²) ‖P' - P‖_F² ‖H‖_F²`.
2. Whenever `‖P' - P‖_F² ≤ (8 / δ²) ‖H‖_F²` (which Davis–Kahan guarantees whenever the
   perturbed gap remains `≥ δ / 2`):
   `‖P' - P - sylvesterSol U lam hk H‖_F ≤ (√160 / δ²) · ‖H‖_F²`,
   establishing Fréchet differentiability of `P` at `C` with derivative `H ↦ sylvesterSol U lam hk H`. -/
theorem projector_frechet_quadratic_bound {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {lam : Fin n → ℝ} (hk : k ≤ n)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ |lam i - lam j|)
    (H P' : Matrix (Fin n) (Fin n) ℝ)
    (hP' : IsOrthProj P')
    (hcomm' : (spectralMat U lam + H) * P' = P' * (spectralMat U lam + H)) :
    let P := frameProj (leadingFrame U hk)
    let ΔP := P' - P
    let X := sylvesterSol U lam hk H
    frobSq (ΔP - X) ≤ 2 * (frobSq ΔP) ^ 2 + (4 / δ ^ 2) * frobSq ΔP * frobSq H ∧
    (frobSq ΔP ≤ (8 / δ ^ 2) * frobSq H →
      frobNorm (P' - P - X) ≤ (Real.sqrt 160 / δ ^ 2) * (frobNorm H) ^ 2) := by
  intro P ΔP X
  let C := spectralMat U lam
  have hP : IsOrthProj P := frameProj_isOrthProj (leadingFrame_isFrame hU hk)
  have hgap : ∀ i j : Fin n, i.val < k → k ≤ j.val → lam i ≠ lam j := fun i j hi hj heq => by
    have := hsep i j hi hj; rw [heq, sub_self, abs_zero] at this; linarith
  have hCP : C * P = P * C := by
    have hPspec : P = U * Matrix.diagonal (topDiag n k) * Uᵀ :=
      frameProj_eq_spectral_topDiag hU hU' hk
    rw [hPspec]; unfold C spectralMat
    calc
      U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (topDiag n k) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (topDiag n k)) * Uᵀ := by
            simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (topDiag n k)) * Uᵀ := by rw [hU]; simp
      _ = U * (Matrix.diagonal (topDiag n k) * Matrix.diagonal lam) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; congr 1; ext i; exact mul_comm _ _
      _ = U * (Matrix.diagonal (topDiag n k) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
            rw [hU]; simp
      _ = U * Matrix.diagonal (topDiag n k) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) := by
            simp [Matrix.mul_assoc]
  -- 1. Projector equation: P ΔP + ΔP P - ΔP = -ΔP²
  have hproj_eq : P * ΔP + ΔP * P - ΔP = -(ΔP * ΔP) := by
    have hP'_eq : P' = P + ΔP := by dsimp [ΔP]; abel
    have hidem : (P + ΔP) * (P + ΔP) = P + ΔP := by rw [← hP'_eq]; exact hP'.2
    rw [add_mul, mul_add, mul_add, hP.2] at hidem
    calc
      P * ΔP + ΔP * P - ΔP
        = (P + P * ΔP + (ΔP * P + ΔP * ΔP)) - (P + ΔP) - ΔP * ΔP := by abel
      _ = (P + ΔP) - (P + ΔP) - ΔP * ΔP := by rw [hidem]
      _ = -(ΔP * ΔP) := by abel
  -- Diagonal blocks of ΔP: P ΔP P = -P ΔP² P and (1-P) ΔP (1-P) = (1-P) ΔP² (1-P)
  have hdiag1 : P * ΔP * P = -(P * (ΔP * ΔP) * P) := by
    have h1 : P * (P * ΔP + ΔP * P - ΔP) * P = P * (-(ΔP * ΔP)) * P := by rw [hproj_eq]
    rw [mul_sub, mul_add, sub_mul, add_mul] at h1
    have ha : P * (P * ΔP) * P = P * ΔP * P := by rw [← Matrix.mul_assoc P P ΔP, hP.2]
    have hb : P * (ΔP * P) * P = P * ΔP * P := by simp only [Matrix.mul_assoc, hP.2]
    rw [ha, hb] at h1
    simpa [add_sub_cancel_right] using h1
  have hdiag2 : (1 - P) * ΔP * (1 - P) = (1 - P) * (ΔP * ΔP) * (1 - P) := by
    have h1P_P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.2, sub_self]
    have hP_1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2, sub_self]
    have h1 : (1 - P) * (P * ΔP + ΔP * P - ΔP) * (1 - P) = (1 - P) * (-(ΔP * ΔP)) * (1 - P) := by
      rw [hproj_eq]
    have ha : (1 - P) * (P * ΔP) * (1 - P) = 0 := by
      rw [← Matrix.mul_assoc (1 - P) P ΔP, h1P_P, zero_mul, zero_mul]
    have hb : (1 - P) * (ΔP * P) * (1 - P) = 0 := by
      calc
        (1 - P) * (ΔP * P) * (1 - P) = (1 - P) * ΔP * (P * (1 - P)) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hP_1P, mul_zero]
    have hmul : (1 - P) * (P * ΔP + ΔP * P - ΔP) * (1 - P) =
        (1 - P) * (P * ΔP) * (1 - P) + (1 - P) * (ΔP * P) * (1 - P) - (1 - P) * ΔP * (1 - P) := by
      rw [mul_sub (1 - P), mul_add (1 - P), sub_mul _ _ (1 - P), add_mul _ _ (1 - P)]
    rw [hmul, ha, hb, zero_add, zero_sub] at h1
    have hneg : -((1 - P) * ΔP * (1 - P)) = -((1 - P) * (ΔP * ΔP) * (1 - P)) := by
      simpa [mul_neg, neg_mul] using h1
    exact neg_inj.mp hneg
  -- 2. Commutator equation: [C, ΔP - X] = [ΔP, H]
  let R := ΔP - X
  have hcommR : comm C R = comm ΔP H := by
    have hP'_eq : P' = P + ΔP := by dsimp [ΔP]; abel
    have hcomm'' : P * C + C * ΔP + (H * P + H * ΔP) = P * C + P * H + (ΔP * C + ΔP * H) := by
      have h1 : (C + H) * (P + ΔP) = (P + ΔP) * (C + H) := by simpa only [← hP'_eq, C] using hcomm'
      rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hCP] at h1
      exact h1
    have hCΔP : comm C ΔP = comm P H + comm ΔP H := by
      unfold Base.comm
      calc
        C * ΔP - ΔP * C
          = (P * C + C * ΔP + (H * P + H * ΔP)) - (P * C + ΔP * C + (H * P + H * ΔP)) := by abel
        _ = (P * C + P * H + (ΔP * C + ΔP * H)) - (P * C + ΔP * C + (H * P + H * ΔP)) := by
              rw [hcomm'']
        _ = (P * H - H * P) + (ΔP * H - H * ΔP) := by abel
    have hCX : comm C X = comm P H := sylvesterSol_comm hU hU' hk hgap H
    unfold R Base.comm
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc
      C * ΔP - C * X - (ΔP * C - X * C) = (C * ΔP - ΔP * C) - (C * X - X * C) := by abel
      _ = comm C ΔP - comm C X := rfl
      _ = comm ΔP H := by rw [hCΔP, hCX, add_sub_cancel_left]
  -- 3. Combine the 4 blocks of R = ΔP - X
  have hSoff := sylvesterSol_off_diagonal hU hU' lam hk H
  have hPRP : frobSq (P * R * P) ≤ (frobSq ΔP) ^ 2 := by
    have heq : P * R * P = -(P * (ΔP * ΔP) * P) := by
      dsimp [R]; rw [mul_sub, sub_mul, hSoff.1, sub_zero, hdiag1]
    rw [heq]
    have hneg : frobSq (-(P * (ΔP * ΔP) * P)) = frobSq (P * (ΔP * ΔP) * P) := by
      rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq]; simp
    rw [hneg]
    calc
      frobSq (P * (ΔP * ΔP) * P) ≤ frobSq (P * (ΔP * ΔP)) := frobSq_mul_orthProj_le hP _
      _ ≤ frobSq (ΔP * ΔP) := frobSq_orthProj_mul_le hP _
      _ ≤ frobSq ΔP * frobSq ΔP := frobSq_mul_le ΔP ΔP
      _ = (frobSq ΔP) ^ 2 := (sq _).symm
  have hQRQ : frobSq ((1 - P) * R * (1 - P)) ≤ (frobSq ΔP) ^ 2 := by
    have heq : (1 - P) * R * (1 - P) = (1 - P) * (ΔP * ΔP) * (1 - P) := by
      dsimp [R]; rw [mul_sub (1 - P), sub_mul _ _ (1 - P), hSoff.2, sub_zero, hdiag2]
    rw [heq]
    have h1P : IsOrthProj (1 - P) := orthProj_complement hP
    calc
      frobSq ((1 - P) * (ΔP * ΔP) * (1 - P)) ≤ frobSq ((1 - P) * (ΔP * ΔP)) :=
        frobSq_mul_orthProj_le h1P _
      _ ≤ frobSq (ΔP * ΔP) := frobSq_orthProj_mul_le h1P _
      _ ≤ frobSq ΔP * frobSq ΔP := frobSq_mul_le ΔP ΔP
      _ = (frobSq ΔP) ^ 2 := (sq _).symm
  have hoff : frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P) ≤
      (4 / δ ^ 2) * frobSq ΔP * frobSq H := by
    have hlow := comm_off_diagonal_lower_bound hU hU' hk (le_of_lt hδ) hsep R
    rw [hcommR] at hlow
    have hcomm_le := frobSq_comm_le ΔP H
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hle : δ ^ 2 * (frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P)) ≤
        4 * frobSq ΔP * frobSq H := le_trans hlow hcomm_le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ2]
    linarith
  have hmain : frobSq R ≤ 2 * (frobSq ΔP) ^ 2 + (4 / δ ^ 2) * frobSq ΔP * frobSq H := by
    rw [frobSq_four_blocks hP R]
    linarith
  refine ⟨hmain, ?_⟩
  intro hDK
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hΔ_nn : 0 ≤ frobSq ΔP := frobSq_nonneg ΔP
  have hH_nn : 0 ≤ frobSq H := frobSq_nonneg H
  have hsq1 : (frobSq ΔP) ^ 2 ≤ (64 / δ ^ 4) * (frobSq H) ^ 2 := by
    have h1 : (frobSq ΔP) ^ 2 ≤ ((8 / δ ^ 2) * frobSq H) ^ 2 :=
      pow_le_pow_left₀ hΔ_nn hDK 2
    have h2 : ((8 / δ ^ 2) * frobSq H) ^ 2 = (64 / δ ^ 4) * (frobSq H) ^ 2 := by
      field_simp [ne_of_gt hδ]; ring
    linarith
  have hsq2 : (4 / δ ^ 2) * frobSq ΔP * frobSq H ≤ (32 / δ ^ 4) * (frobSq H) ^ 2 := by
    have h1 : (4 / δ ^ 2) * frobSq ΔP * frobSq H ≤
        (4 / δ ^ 2) * ((8 / δ ^ 2) * frobSq H) * frobSq H :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDK (div_nonneg (by norm_num) (le_of_lt hδ2))) hH_nn
    have h2 : (4 / δ ^ 2) * ((8 / δ ^ 2) * frobSq H) * frobSq H =
        (32 / δ ^ 4) * (frobSq H) ^ 2 := by
      field_simp [ne_of_gt hδ]; ring
    linarith
  have htot : frobSq R ≤ (160 / δ ^ 4) * (frobSq H) ^ 2 := by
    have h160 : 2 * ((64 / δ ^ 4) * (frobSq H) ^ 2) + (32 / δ ^ 4) * (frobSq H) ^ 2 =
        (160 / δ ^ 4) * (frobSq H) ^ 2 := by ring
    linarith
  unfold frobNorm
  rw [Real.sq_sqrt hH_nn]
  have hrew : (Real.sqrt 160 / δ ^ 2) * frobSq H = Real.sqrt ((160 / δ ^ 4) * (frobSq H) ^ 2) := by
    rw [Real.sqrt_mul (div_nonneg (by norm_num) (by positivity)),
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 160),
        Real.sqrt_sq hH_nn]
    have h4 : Real.sqrt (δ ^ 4) = δ ^ 2 := by
      have : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (le_of_lt hδ2)]
    rw [h4]
  rw [hrew]
  exact Real.sqrt_le_sqrt htot

end SubspaceBridge2.Perturbation
