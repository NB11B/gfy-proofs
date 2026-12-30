import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# SubspaceBridge.Core

Core algebraic and spectral bridge connecting:
1. The Leibniz–Bocker framework (N. J. Bocker, "Geometric Decomposition of Infinitesimal
   Motion: Evolving Spectral Subspaces on the Grassmann Manifold", 2025, §§2.2–2.9, A.1):
   orthogonal projectors `P = E Eᵀ`, infinitesimal decomposition `φ = E a + r`,
   Pythagorean energy identity, empirical covariance `E[α_i²] = λ_i`, coherence `ρ_k`,
   and expected residual share `1 - ρ_k`.
2. Real quantum mechanics: normalization of a nonzero positive-semidefinite covariance
   operator `C` to a real density matrix `ρ = C / tr(C)`, identifying coherence `ρ_k`
   with the Born-rule projective measurement probability `tr(P_k ρ)` and expected residual
   energy share with `tr((I - P_k) ρ) = 1 - ρ_k`.

## Modeling choices
* Empirical expectations are modeled as finite uniform averages over a window `Fin K`
  (`K > 0`), avoiding measure-theoretic overhead while matching §2.2's sliding-window
  estimator `Ĉ(t) = (1/K) ∑ φ(s) φ(s)ᵀ` exactly.
* Real density matrices are modeled as `Matrix (Fin n) (Fin n) ℝ` satisfying
  `PosSemidef ρ ∧ trace ρ = 1` (symmetric PSD of trace 1).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge.Core

open Matrix Finset
open scoped BigOperators

/-! ## 1. Orthogonal projectors, frames, and outer products -/

/-- A real matrix `P` is an orthogonal projector if it is symmetric and idempotent. -/
def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ P * P = P

/-- A real `n × k` matrix `E` is an orthonormal `k`-frame if `Eᵀ E = I_k`. -/
def IsFrame {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Eᵀ * E = 1

/-- The orthogonal projector `P = E Eᵀ` associated with an orthonormal frame `E`. -/
def frameProj {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  E * Eᵀ

/-- Rank-1 outer product `v vᵀ`. -/
def outerProd {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v v

/-- Squared Euclidean norm `‖v‖² = v ⬝ᵥ v`. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  dotProduct v v

/-- A real density matrix is a positive-semidefinite (hence symmetric) matrix of trace 1. -/
def IsDensityMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

theorem sqNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem sqNorm_eq_zero {n : ℕ} {v : Fin n → ℝ} : sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    unfold sqNorm dotProduct at h
    have hge : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v j * v j :=
      fun j _ => mul_self_nonneg (v j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hge).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [sqNorm, dotProduct]

theorem frameProj_isSymm {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) :
    (frameProj E).IsSymm := by
  unfold frameProj Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frameProj_mul_self {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E) :
    frameProj E * frameProj E = frameProj E := by
  unfold frameProj
  calc
    E * Eᵀ * (E * Eᵀ) = E * (Eᵀ * E) * Eᵀ := by simp [Matrix.mul_assoc]
    _ = E * (1 : Matrix (Fin k) (Fin k) ℝ) * Eᵀ := by rw [hE]
    _ = E * Eᵀ := by simp

theorem frameProj_isOrthProj {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E) :
    IsOrthProj (frameProj E) :=
  ⟨frameProj_isSymm E, frameProj_mul_self hE⟩

theorem frameProj_trace {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E) :
    (frameProj E).trace = (k : ℝ) := by
  unfold frameProj
  rw [Matrix.trace_mul_comm, hE, Matrix.trace_one, Fintype.card_fin]

theorem frameProj_posSemidef {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) :
    (frameProj E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact frameProj_isSymm E
  · intro x
    simp only [star_trivial, frameProj]
    have h : dotProduct x ((E * Eᵀ).mulVec x) = sqNorm (Eᵀ.mulVec x) := by
      unfold sqNorm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h]
    exact sqNorm_nonneg _

theorem orthProj_complement {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  constructor
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP.1]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP.2]
    abel

theorem orthProj_mul_complement {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.2, sub_self]

theorem complement_mul_orthProj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.2, sub_self]

theorem orthProj_complement_trace {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    (1 - P).trace = (n : ℝ) - P.trace := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]

theorem orthProj_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    P.PosSemidef := by
  have h : P = frameProj P := by unfold frameProj; rw [hP.1, hP.2]
  rw [h]
  exact frameProj_posSemidef P

/-! ## 2. Orthogonal decomposition and Pythagorean energy identity -/

theorem orthProj_decomp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → ℝ) :
    φ = P.mulVec φ + (1 - P).mulVec φ := by
  rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

theorem orthProj_ortho {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (φ : Fin n → ℝ) :
    dotProduct (P.mulVec φ) ((1 - P).mulVec φ) = 0 := by
  have hsym : Pᵀ = P := hP.1
  calc
    dotProduct (P.mulVec φ) ((1 - P).mulVec φ)
      = dotProduct (Matrix.vecMul φ Pᵀ) ((1 - P).mulVec φ) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct φ (Pᵀ.mulVec ((1 - P).mulVec φ)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct φ ((Pᵀ * (1 - P)).mulVec φ) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct φ ((P * (1 - P)).mulVec φ) := by rw [hsym]
    _ = dotProduct φ ((0 : Matrix (Fin n) (Fin n) ℝ).mulVec φ) := by rw [orthProj_mul_complement hP]
    _ = 0 := by simp

theorem orthProj_pythagoras {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (φ : Fin n → ℝ) :
    sqNorm φ = sqNorm (P.mulVec φ) + sqNorm ((1 - P).mulVec φ) := by
  have hdec := orthProj_decomp P φ
  have hortho := orthProj_ortho hP φ
  unfold sqNorm
  conv_lhs => rw [hdec]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  have hortho' : dotProduct ((1 - P).mulVec φ) (P.mulVec φ) = 0 := by
    rw [dotProduct_comm]; exact hortho
  linarith

/-- Leibniz–Bocker §2.6 & §2.9: harmonic coordinates `a = Eᵀ φ` and residual `r = (I - E Eᵀ) φ`
satisfy `φ = E a + r`, `Eᵀ r = 0`, `‖E a‖² = ‖a‖²`, and `‖r‖² = ‖φ‖² - ‖a‖²`. -/
theorem frame_decomp_pythagoras {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E)
    (φ : Fin n → ℝ) :
    let a := Eᵀ.mulVec φ
    let r := (1 - frameProj E).mulVec φ
    φ = E.mulVec a + r ∧
    Eᵀ.mulVec r = 0 ∧
    sqNorm (E.mulVec a) = sqNorm a ∧
    sqNorm r = sqNorm φ - sqNorm a := by
  intro a r
  have hP := frameProj_isOrthProj hE
  have hEa : E.mulVec a = (frameProj E).mulVec φ := by
    simp [a, frameProj, Matrix.mulVec_mulVec]
  have hdec : φ = E.mulVec a + r := by
    rw [hEa]; exact orthProj_decomp (frameProj E) φ
  have horth : Eᵀ.mulVec r = 0 := by
    dsimp [r, frameProj]
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hE,
        Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have hnorm : sqNorm (E.mulVec a) = sqNorm a := by
    unfold sqNorm
    calc
      dotProduct (E.mulVec a) (E.mulVec a)
        = dotProduct (Matrix.vecMul (E.mulVec a) E) a := by
            rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (Eᵀ.mulVec (E.mulVec a)) a := by
            rw [Matrix.mulVec_transpose]
      _ = dotProduct ((Eᵀ * E).mulVec a) a := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct a a := by rw [hE, Matrix.one_mulVec]
  have hpyth := orthProj_pythagoras hP φ
  rw [← hEa, hnorm] at hpyth
  refine ⟨hdec, horth, hnorm, by linarith⟩

/-! ## 3. PSD matrices, trace positivity, and real density matrices -/

theorem posSemidef_isSymm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    C.IsSymm := by
  unfold Matrix.IsSymm
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian

theorem posSemidef_dotProduct_mulVec_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (v : Fin n → ℝ) : 0 ≤ dotProduct v (C.mulVec v) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
  simpa [star_trivial] using h

theorem posSemidef_smul_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • C).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, posSemidef_isSymm hC]
  · intro x
    simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (posSemidef_dotProduct_mulVec_nonneg hC x)

theorem posSemidef_diag_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (i : Fin n) : 0 ≤ C i i := by
  have h := posSemidef_dotProduct_mulVec_nonneg hC (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

theorem posSemidef_trace_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    0 ≤ C.trace := by
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hC i

/-- A real positive-semidefinite matrix with trace zero must be the zero matrix. -/
theorem posSemidef_eq_zero_of_trace_eq_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (htr : C.trace = 0) : C = 0 := by
  have hdiag : ∀ i : Fin n, C i i = 0 := by
    intro i
    unfold Matrix.trace Matrix.diag at htr
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => posSemidef_diag_nonneg hC j).mp htr i
      (Finset.mem_univ i)
  have hsym : Cᵀ = C := posSemidef_isSymm hC
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · have hquad : ∀ t : ℝ, 0 ≤ 2 * t * C i j := by
      intro t
      let v : Fin n → ℝ := Pi.single i 1 + t • Pi.single j 1
      have hv := posSemidef_dotProduct_mulVec_nonneg hC v
      have hji : C j i = C i j := by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using this
      have hcalc : dotProduct v (C.mulVec v) =
          C i i + t * C i j + t * C j i + t * t * C j j := by
        simp only [dotProduct, Matrix.mulVec, v, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mul_one, one_mul]
        ring
      rw [hcalc, hdiag i, hdiag j, hji] at hv
      linarith
    have h1 := hquad (-C i j)
    have hsq : (C i j) ^ 2 ≤ 0 := by nlinarith
    have hge : 0 ≤ (C i j) ^ 2 := sq_nonneg _
    have hz : (C i j) ^ 2 = 0 := le_antisymm hsq hge
    simpa using sq_eq_zero_iff.mp hz

theorem posSemidef_trace_pos_of_ne_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hne : C ≠ 0) : 0 < C.trace := by
  have hge := posSemidef_trace_nonneg hC
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso; exact hne (posSemidef_eq_zero_of_trace_eq_zero hC heq.symm)

/-- Normalize a nonzero covariance matrix `C` to a real density matrix `ρ = C / tr(C)`. -/
def densityOfCov {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (C.trace)⁻¹ • C

theorem densityOfCov_isDensityMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hne : C ≠ 0) : IsDensityMatrix (densityOfCov C) := by
  have hpos := posSemidef_trace_pos_of_ne_zero hC hne
  constructor
  · exact posSemidef_smul_nonneg hC (inv_nonneg.mpr (le_of_lt hpos))
  · unfold densityOfCov
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hpos)]

theorem isDensityMatrix_isSymm {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : IsDensityMatrix ρ) :
    ρ.IsSymm :=
  posSemidef_isSymm hρ.1

/-! ## 4. Empirical covariance and `E[α_i²] = λ_i` -/

/-- Sliding-window empirical covariance `Ĉ = (1/K) ∑_{s} φ(s) φ(s)ᵀ` (§2.2). -/
def empCov {K n : ℕ} (φ : Fin K → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (K : ℝ)⁻¹ • ∑ s : Fin K, outerProd (φ s)

theorem outerProd_quadForm {n : ℕ} (v e : Fin n → ℝ) :
    dotProduct e ((outerProd v).mulVec e) = (dotProduct v e) ^ 2 := by
  unfold outerProd Matrix.vecMulVec dotProduct Matrix.mulVec
  calc
    ∑ i, e i * ∑ j, v i * v j * e j
      = ∑ i, (e i * v i) * ∑ j, v j * e j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i, e i * v i) * (∑ j, v j * e j) := by rw [← Finset.sum_mul]
    _ = (∑ i, v i * e i) ^ 2 := by
          have h : (∑ i, e i * v i) = ∑ i, v i * e i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [h, sq]

theorem outerProd_posSemidef {n : ℕ} (v : Fin n → ℝ) : (outerProd v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [outerProd, Matrix.vecMulVec, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    simp only [star_trivial]
    rw [outerProd_quadForm]
    exact sq_nonneg _

theorem empCov_posSemidef {K n : ℕ} (φ : Fin K → Fin n → ℝ) : (empCov φ).PosSemidef := by
  unfold empCov
  have hsum : (∑ s : Fin K, outerProd (φ s)).PosSemidef := by
    classical
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty =>
        simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (outerProd_posSemidef (φ a)).add ih
  exact posSemidef_smul_nonneg hsum (inv_nonneg.mpr (Nat.cast_nonneg K))

theorem empCov_quadForm {K n : ℕ} (φ : Fin K → Fin n → ℝ) (e : Fin n → ℝ) :
    dotProduct e ((empCov φ).mulVec e) = (K : ℝ)⁻¹ * ∑ s : Fin K, (dotProduct (φ s) e) ^ 2 := by
  unfold empCov
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hsum : (∑ s : Fin K, outerProd (φ s)).mulVec e = ∑ s : Fin K, (outerProd (φ s)).mulVec e := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum, dotProduct_sum]
  exact Finset.sum_congr rfl fun s _ => outerProd_quadForm (φ s) e

/-- Exact finite-window identity `E[α_i²] = λ_i` (Appendix A.1): for any unit eigenvector `e`
of the empirical covariance `Ĉ` with eigenvalue `λ`, the mean squared coordinate
`(1/K) ∑ ⟨φ(s), e⟩²` equals `λ`. -/
theorem empCov_eigen_expected_sq_coord {K n : ℕ} (φ : Fin K → Fin n → ℝ)
    {e : Fin n → ℝ} {lam : ℝ}
    (heig : (empCov φ).mulVec e = lam • e) (hunit : sqNorm e = 1) :
    (K : ℝ)⁻¹ * ∑ s : Fin K, (dotProduct (φ s) e) ^ 2 = lam := by
  rw [← empCov_quadForm, heig, dotProduct_smul, smul_eq_mul]
  change lam * sqNorm e = lam
  rw [hunit, mul_one]

theorem trace_mul_outerProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A * outerProd v).trace = dotProduct v (A.mulVec v) := by
  unfold Matrix.trace Matrix.diag outerProd Matrix.vecMulVec dotProduct Matrix.mulVec
  simp only [Matrix.mul_apply]
  calc
    ∑ i, ∑ j, A i j * (v j * v i)
      = ∑ i, v i * ∑ j, A i j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

theorem orthProj_quadForm_eq_sqNorm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (v : Fin n → ℝ) :
    dotProduct v (P.mulVec v) = sqNorm (P.mulVec v) := by
  unfold sqNorm
  calc
    dotProduct v (P.mulVec v)
      = dotProduct v ((P * P).mulVec v) := by rw [hP.2]
    _ = dotProduct v ((Pᵀ * P).mulVec v) := by rw [hP.1]
    _ = dotProduct v (Pᵀ.mulVec (P.mulVec v)) := by rw [← Matrix.mulVec_mulVec]
    _ = dotProduct (P.mulVec v) (P.mulVec v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem empCov_trace_proj {K n : ℕ} (φ : Fin K → Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    (P * empCov φ).trace = (K : ℝ)⁻¹ * ∑ s : Fin K, sqNorm (P.mulVec (φ s)) := by
  unfold empCov
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [trace_mul_outerProd, orthProj_quadForm_eq_sqNorm hP]

theorem empCov_trace {K n : ℕ} (φ : Fin K → Fin n → ℝ) :
    (empCov φ).trace = (K : ℝ)⁻¹ * ∑ s : Fin K, sqNorm (φ s) := by
  have h1 : IsOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨Matrix.transpose_one, one_mul 1⟩
  simpa using empCov_trace_proj φ h1

/-! ## 5. Spectral decomposition, coherence `ρ_k`, and Born-rule probability -/

/-- Rank-`k` coherence `ρ_k = (∑_{i < k} λ_i) / (∑_i λ_i)` (§2.7). -/
def coherence {n k : ℕ} (lam : Fin n → ℝ) (hk : k ≤ n) : ℝ :=
  (∑ i : Fin k, lam (Fin.castLE hk i)) / (∑ i : Fin n, lam i)

/-- Matrix constructed from an orthonormal eigenbasis `U` and eigenvalues `lam`: `U diag(lam) Uᵀ`. -/
def spectralMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.diagonal lam * Uᵀ

/-- The leading `k` columns of an orthonormal eigenbasis `U`. -/
def leadingFrame {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => U i (Fin.castLE hk j)

theorem leadingFrame_isFrame {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hk : k ≤ n) : IsFrame (leadingFrame U hk) := by
  unfold IsFrame leadingFrame
  ext a b
  have h := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at h ⊢
  rw [h]
  simp [Fin.ext_iff]

theorem spectralMat_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (lam : Fin n → ℝ) :
    (spectralMat U lam).trace = ∑ i : Fin n, lam i := by
  unfold spectralMat
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul, Matrix.trace_diagonal]

theorem spectralMat_posSemidef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    (spectralMat U lam).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian spectralMat
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · intro x
    simp only [star_trivial, spectralMat]
    let y : Fin n → ℝ := Uᵀ.mulVec x
    have hy : dotProduct x ((U * Matrix.diagonal lam * Uᵀ).mulVec x) =
        ∑ i : Fin n, lam i * (y i) ^ 2 := by
      calc
        dotProduct x ((U * Matrix.diagonal lam * Uᵀ).mulVec x)
          = dotProduct (Matrix.vecMul x U) ((Matrix.diagonal lam * Uᵀ).mulVec x) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = dotProduct y ((Matrix.diagonal lam).mulVec y) := by
              rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        _ = ∑ i : Fin n, lam i * (y i) ^ 2 := by
              unfold dotProduct
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.mulVec_diagonal]
              ring
    rw [hy]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

theorem spectralMat_proj_trace {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (lam : Fin n → ℝ) (hk : k ≤ n) :
    (frameProj (leadingFrame U hk) * spectralMat U lam).trace =
      ∑ i : Fin k, lam (Fin.castLE hk i) := by
  let E := leadingFrame U hk
  have hEU : Eᵀ * U = Matrix.of fun (a : Fin k) (b : Fin n) => if Fin.castLE hk a = b then 1 else 0 := by
    ext a b
    have h := congrFun (congrFun hU (Fin.castLE hk a)) b
    simpa [E, leadingFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hUE : Uᵀ * E = (Eᵀ * U)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (frameProj E * spectralMat U lam).trace
      = (E * Eᵀ * (U * Matrix.diagonal lam * Uᵀ)).trace := rfl
    _ = (Eᵀ * (U * Matrix.diagonal lam * Uᵀ) * E).trace := by
          rw [Matrix.mul_assoc E Eᵀ, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((Eᵀ * U) * Matrix.diagonal lam * (Uᵀ * E)).trace := by
          simp [Matrix.mul_assoc]
    _ = ∑ a : Fin k, lam (Fin.castLE hk a) := by
          rw [hUE, hEU]
          unfold Matrix.trace Matrix.diag
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]

/-- **Proved Bridge (Quantum / Born Rule):**
For any PSD covariance operator `C = U diag(λ) Uᵀ` with `tr(C) > 0`, its density matrix
`ρ = C / tr(C)` satisfies `tr(P_k ρ) = ρ_k`: Leibniz–Bocker coherence is identically the
Born-rule probability of a projective measurement onto the leading `k`-subspace. -/
theorem coherence_eq_born_prob {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {lam : Fin n → ℝ} (hk : k ≤ n) :
    (frameProj (leadingFrame U hk) * densityOfCov (spectralMat U lam)).trace =
      coherence lam hk := by
  unfold densityOfCov coherence
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      spectralMat_proj_trace hU lam hk, spectralMat_trace hU lam,
      div_eq_inv_mul]

/-- **Proved Bridge (Residual Share = Complementary Measurement Probability):**
The expected residual energy share `tr((I - P_k) ρ)` equals `1 - ρ_k`. -/
theorem residual_share_eq_one_sub_coherence {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) {lam : Fin n → ℝ} (htot : ∑ i : Fin n, lam i ≠ 0) (hk : k ≤ n) :
    ((1 - frameProj (leadingFrame U hk)) * densityOfCov (spectralMat U lam)).trace =
      1 - coherence lam hk := by
  rw [sub_mul, one_mul, Matrix.trace_sub, coherence_eq_born_prob hU hk]
  unfold densityOfCov
  rw [Matrix.trace_smul, smul_eq_mul, spectralMat_trace hU lam, inv_mul_cancel₀ htot]

theorem coherence_mem_Icc {n k : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (htot : 0 < ∑ i : Fin n, lam i) (hk : k ≤ n) :
    0 ≤ coherence lam hk ∧ coherence lam hk ≤ 1 := by
  unfold coherence
  have hnum_nonneg : 0 ≤ ∑ i : Fin k, lam (Fin.castLE hk i) :=
    Finset.sum_nonneg fun i _ => hlam _
  have hnum_le : ∑ i : Fin k, lam (Fin.castLE hk i) ≤ ∑ i : Fin n, lam i := by
    have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
    have h1 : ∑ i : Fin k, lam (Fin.castLE hk i) =
        ∑ j ∈ Finset.univ.image (Fin.castLE hk), lam j := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg hlam
  exact ⟨div_nonneg hnum_nonneg (le_of_lt htot), (div_le_one htot).mpr hnum_le⟩

/-- **Proved Bridge (Empirical Expected Residual Share):**
For any empirical window `φ` with nonzero covariance `Ĉ` and any orthogonal projector `P`,
the ratio of mean residual energy to mean total energy equals `1 - tr(P ρ̂)`. -/
theorem empCov_expected_residual_share {K n : ℕ} (φ : Fin K → Fin n → ℝ)
    (hne : empCov φ ≠ 0) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    ((K : ℝ)⁻¹ * ∑ s : Fin K, sqNorm ((1 - P).mulVec (φ s))) /
      ((K : ℝ)⁻¹ * ∑ s : Fin K, sqNorm (φ s)) =
      1 - (P * densityOfCov (empCov φ)).trace := by
  have hpos : 0 < (empCov φ).trace :=
    posSemidef_trace_pos_of_ne_zero (empCov_posSemidef φ) hne
  have hne_tr : (empCov φ).trace ≠ 0 := ne_of_gt hpos
  rw [← empCov_trace_proj φ (orthProj_complement hP), ← empCov_trace φ]
  rw [sub_mul, one_mul, Matrix.trace_sub, sub_div, div_self hne_tr]
  unfold densityOfCov
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]

end SubspaceBridge.Core
