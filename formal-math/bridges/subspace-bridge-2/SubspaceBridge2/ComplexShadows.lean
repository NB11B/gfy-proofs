import SubspaceBridge2.GeometricPhase
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# SubspaceBridge2.ComplexShadows

Priority 4: Complex Hermitian extension of the core subspace-bridge projector,
chordal-distance, and density-matrix coherence identities, together with a direct
bridge to the single-qubit Pauli classical-shadow projectors of
../ClassicalShadows.lean (verbatim standalone copies
of pauli, sgn, proj, wt, cexp, snap).
-/

namespace SubspaceBridge2.ComplexShadows

open Matrix Finset
open SubspaceBridge2.GeometricPhase

/-! ## 1. Complex Hermitian orthogonal projectors and chordal distance -/

/-- Complex Hermitian orthogonal projector: Pᴴ = P and P² = P. -/
def IsHermOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

theorem isHermOrthProj_compl {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsHermOrthProj P) :
    IsHermOrthProj (1 - P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP.2]; abel

theorem cOuterProd_isHermOrthProj {n : ℕ} {ψ : Fin n → ℂ} (hψ : cInner ψ ψ = 1) :
    IsHermOrthProj (cOuterProd ψ) :=
  ⟨cOuterProd_isHermitian ψ, cOuterProd_idemp hψ⟩

/-- Complex chordal distance squared tr((P - Q)ᴴ (P - Q)) / 2. -/
noncomputable def cChordalSq {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((P - Q)ᴴ * (P - Q)).trace / 2

/-- Complex Hermitian extension of the chordal-distance / fidelity identity:
cChordalSq P Q = (tr P + tr Q) / 2 - tr(P Q). -/
theorem cChordalSq_hermOrthProj {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsHermOrthProj P) (hQ : IsHermOrthProj Q) :
    cChordalSq P Q = (P.trace + Q.trace) / 2 - (P * Q).trace := by
  unfold cChordalSq
  rw [Matrix.conjTranspose_sub, hP.1.eq, hQ.1.eq]
  have hexp : (P - Q) * (P - Q) = P + Q - P * Q - Q * P := by
    rw [sub_mul, mul_sub, mul_sub, hP.2, hQ.2]; abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm Q P]
  ring

/-- For unit complex vectors u, v, cChordalSq |u⟩⟨u| |v⟩⟨v| = 1 - |⟨u|v⟩|²
(Fubini–Study chordal distance squared). -/
theorem cChordalSq_rank1 {n : ℕ} {u v : Fin n → ℂ}
    (hu : cInner u u = 1) (hv : cInner v v = 1) :
    cChordalSq (cOuterProd u) (cOuterProd v) = 1 - cInner u v * star (cInner u v) := by
  rw [cChordalSq_hermOrthProj (cOuterProd_isHermOrthProj hu) (cOuterProd_isHermOrthProj hv)]
  rw [cOuterProd_trace, cOuterProd_trace, hu, hv]
  have htr : (cOuterProd u * cOuterProd v).trace = cInner u v * cInner v u := by
    rw [cOuterProd_mul_cOuterProd, Matrix.trace_smul, smul_eq_mul]
    have h2 : (Matrix.of fun i j => u i * star (v j)).trace = cInner v u := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, cInner]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2]
  have hconj : cInner v u = star (cInner u v) := by
    simp only [cInner, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr, hconj]; ring

/-! ## 2. Complex Hermitian spectral decomposition, density matrices, and coherence -/

/-- Complex Hermitian spectral matrix U · diag(lam) · Uᴴ with real eigenvalues lam. -/
def complexSpectralMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ

/-- Leading k-dimensional complex spectral projector U · diag(1_{i<k}) · Uᴴ. -/
def complexLeadingProj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ

theorem complexSpectralMat_isHermitian {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) :
    (complexSpectralMat U lam).IsHermitian := by
  unfold complexSpectralMat Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
  congr 1; congr 1
  ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

theorem complexSpectralMat_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (lam : Fin n → ℝ) :
    (complexSpectralMat U lam).trace = ∑ i : Fin n, (lam i : ℂ) := by
  unfold complexSpectralMat
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem complexLeadingProj_isHermOrthProj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (k : ℕ) :
    IsHermOrthProj (complexLeadingProj U k) := by
  refine ⟨?_, ?_⟩
  · unfold complexLeadingProj Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 1; congr 1
    ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply]
    split_ifs <;> simp
  · unfold complexLeadingProj
    calc
      (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ) *
          (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ)
        = U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) *
            (Uᴴ * U) * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ := by
              simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) *
            Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0)) * Uᴴ := by
              rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; congr 1; congr 1; ext i; split_ifs <;> simp

theorem complexCoherence_eq_top_sum {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (lam : Fin n → ℝ) (k : ℕ) :
    (complexLeadingProj U k * complexSpectralMat U lam).trace =
      ∑ i : Fin n, if i.val < k then (lam i : ℂ) else 0 := by
  unfold complexLeadingProj complexSpectralMat
  have hmul :
      (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i : Fin n => if i.val < k then (lam i : ℂ) else 0) * Uᴴ := by
    calc
      (U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
              simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℂ) else 0) *
            Matrix.diagonal (fun i => (lam i : ℂ))) * Uᴴ := by
              rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i : Fin n => if i.val < k then (lam i : ℂ) else 0) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; congr 1; congr 1; ext i; split_ifs <;> simp
  rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem complexCoherence_add_residual {n : ℕ} (P ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ.trace = 1) :
    (P * ρ).trace + ((1 - P) * ρ).trace = 1 := by
  rw [← Matrix.trace_add, ← add_mul, add_sub_cancel, Matrix.one_mul, hρ]

/-- Normalized complex density matrix ρ = (tr C)⁻¹ • C has top-k coherence equal to
the captured eigenvalue share (∑_{i<k} λ_i) / (∑_i λ_i). -/
theorem complexCoherence_normalized_eq_ratio {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (lam : Fin n → ℝ) (k : ℕ) :
    let C := complexSpectralMat U lam
    let ρ := (C.trace)⁻¹ • C
    (complexLeadingProj U k * ρ).trace =
      (∑ i : Fin n, if i.val < k then (lam i : ℂ) else 0) / (∑ i : Fin n, (lam i : ℂ)) := by
  intro C ρ
  dsimp only [ρ]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      complexCoherence_eq_top_sum hU lam k, complexSpectralMat_trace hU lam,
      div_eq_inv_mul]

/-! ## 3. Bridge to ../ClassicalShadows.lean -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Axis := Fin 3
abbrev Rec := Axis × Bool

/-- Verbatim standalone copy of ClassicalShadowsBridge.pauli (0 = X, 1 = Y, 2 = Z). -/
def pauli (a : Axis) : M2 := Matrix.of fun i j =>
  if a = 0 then (if i = j then 0 else 1)
  else if a = 1 then (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
  else (if i = j then (if i = 0 then 1 else -1) else 0)

/-- Verbatim standalone copy of ClassicalShadowsBridge.sgn. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

/-- Verbatim standalone copy of ClassicalShadowsBridge.proj:
proj (a, b) = (1/2) • (I + sgn b • σ_a). -/
noncomputable def proj (r : Rec) : M2 := (1 / 2 : ℂ) • (1 + sgn r.2 • pauli r.1)

/-- Verbatim standalone copy of ClassicalShadowsBridge.wt. -/
noncomputable def wt (ρ : M2) (r : Rec) : ℂ := (1 / 3 : ℂ) * (proj r * ρ).trace

/-- Verbatim standalone copy of ClassicalShadowsBridge.cexp. -/
noncomputable def cexp {E : Type} [AddCommMonoid E] [Module ℂ E] (ρ : M2) (f : Rec → E) : E :=
  ∑ r, wt ρ r • f r

/-- Verbatim standalone copy of ClassicalShadowsBridge.snap. -/
noncomputable def snap (r : Rec) : M2 := (3 : ℂ) • proj r - 1

/-- Every single-qubit Pauli shadow projector proj r is a rank-1 complex Hermitian
orthogonal projector (IsHermOrthProj (proj r) ∧ (proj r).trace = 1). -/
theorem pauli_proj_isHermOrthProj (r : Rec) :
    IsHermOrthProj (proj r) ∧ (proj r).trace = 1 := by
  obtain ⟨a, b⟩ := r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp [proj, sgn, pauli] <;> ring
  · ext i j
    fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp [proj, sgn, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring
  · fin_cases a <;> cases b <;>
      simp [proj, sgn, pauli, Matrix.trace_fin_two]

/-- Proved bridge (Pauli projectors = Bloch-sphere octant rank-1 projectors):
The three +1 Pauli projectors (Z, +), (X, +), (Y, +) from ClassicalShadows.lean
are literally cOuterProd ket0, cOuterProd ketPlus, cOuterProd ketPlusI. -/
theorem pauli_proj_eq_bloch_octant :
    proj (2, true) = cOuterProd ket0 ∧
    proj (0, true) = cOuterProd ketPlus ∧
    proj (1, true) = cOuterProd ketPlusI := by
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hr, Complex.ofReal_inv]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [proj, sgn, pauli, cOuterProd, ket0]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj, sgn, pauli, cOuterProd, ketPlus, hinv]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj, sgn, pauli, cOuterProd, ketPlusI]
    · exact hinv.symm
    · rw [← hinv]; ring
    · rw [← hinv]; ring
    · rw [← hinv]
      calc
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * Complex.I)) := by
              rw [Complex.I_mul_I]; ring
        _ = -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I)) := by ring

/-- Created bridge (Pauli shadow projectors x Bargmann invariant): The 3-cycle of +1
Pauli projectors Z+ -> X+ -> Y+ -> Z+ has Bargmann invariant (1 + i) / 4 (Pancharatnam
phase pi / 4 = Omega / 2). -/
theorem pauli_octant_bargmann3 :
    bargmann3 (proj (2, true)) (proj (0, true)) (proj (1, true)) = (1 + Complex.I) / 4 := by
  rw [pauli_proj_eq_bloch_octant.1, pauli_proj_eq_bloch_octant.2.1, pauli_proj_eq_bloch_octant.2.2]
  exact bloch_octant_bargmann3

/-- Mutually unbiased Pauli eigenstates on distinct axes sit at constant chordal distance
squared 1 / 2. -/
theorem pauli_proj_chordalSq_distinct_axes {a b : Axis} (hab : a ≠ b) (s₁ s₂ : Bool) :
    cChordalSq (proj (a, s₁)) (proj (b, s₂)) = 1 / 2 := by
  rw [cChordalSq_hermOrthProj (pauli_proj_isHermOrthProj (a, s₁)).1 (pauli_proj_isHermOrthProj (b, s₂)).1,
      (pauli_proj_isHermOrthProj (a, s₁)).2, (pauli_proj_isHermOrthProj (b, s₂)).2]
  fin_cases a <;> fin_cases b <;> (try contradiction) <;> cases s₁ <;> cases s₂ <;>
    simp [proj, sgn, pauli, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Antipodal eigenstates on the same Pauli axis sit at maximal chordal distance squared 1. -/
theorem pauli_proj_chordalSq_same_axis_opp (a : Axis) :
    cChordalSq (proj (a, true)) (proj (a, false)) = 1 := by
  rw [cChordalSq_hermOrthProj (pauli_proj_isHermOrthProj (a, true)).1 (pauli_proj_isHermOrthProj (a, false)).1,
      (pauli_proj_isHermOrthProj (a, true)).2, (pauli_proj_isHermOrthProj (a, false)).2]
  fin_cases a <;>
    simp [proj, sgn, pauli, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf; simp

/-- Proved bridge (Classical Shadows unbiasedness): For every trace-1 2x2 complex
matrix rho, the single-qubit Pauli classical-shadow expectation reconstructs rho exactly. -/
theorem pauli_shadow_unbiased (ρ : M2) (hρ : ρ.trace = 1) :
    cexp ρ snap = ρ := by
  have h11 : ρ 1 1 = 1 - ρ 0 0 := by
    have htr : ρ 0 0 + ρ 1 1 = 1 := by simpa [Matrix.trace_fin_two] using hρ
    exact eq_sub_of_add_eq' htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexp, wt, proj, snap, sgn, pauli, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
    ring_nf <;> simp <;> ring

end SubspaceBridge2.ComplexShadows
