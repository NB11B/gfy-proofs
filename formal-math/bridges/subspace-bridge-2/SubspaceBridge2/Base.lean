import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# SubspaceBridge2.Base

Standalone core definitions and algebraic lemmas for `subspace-bridge-2`:
orthogonal projectors, orthonormal frames, spectral matrices `U diag(λ) Uᵀ`,
Frobenius norm (for both square and rectangular matrices), submultiplicativity
`‖A B‖_F² ≤ ‖A‖_F² ‖B‖_F²`, orthogonal invariance, and Grassmann chordal distance.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge2.Base

open Matrix Finset
open scoped BigOperators

/-- A real matrix `P` is an orthogonal projector if it is symmetric and idempotent. -/
def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ P * P = P

/-- A real `n × k` matrix `E` is an orthonormal `k`-frame if `Eᵀ E = I_k`. -/
def IsFrame {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Eᵀ * E = 1

/-- Orthogonal projector `P = E Eᵀ` of an orthonormal frame `E`. -/
def frameProj {n k : ℕ} (E : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  E * Eᵀ

/-- Rank-1 outer product `v vᵀ`. -/
def outerProd {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v v

/-- Squared Euclidean norm `‖v‖² = v ⬝ᵥ v`. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  dotProduct v v

/-- Matrix constructed from an orthonormal eigenbasis `U` and eigenvalues `lam`: `U diag(lam) Uᵀ`. -/
def spectralMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.diagonal lam * Uᵀ

/-- The leading `k` columns of an orthonormal eigenbasis `U`. -/
def leadingFrame {n k : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hk : k ≤ n) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => U i (Fin.castLE hk j)

/-- Squared Frobenius norm `‖A‖_F² = tr(Aᵀ A) = ∑_{i, j} A_{ij}²` for any rectangular matrix. -/
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Aᵀ * A).trace

/-- Frobenius norm `‖A‖_F = √(frobSq A)`. -/
def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

/-- Squared Grassmann chordal distance `d_chord²(P, Q) = (1/2) ‖P - Q‖_F²`. -/
def chordalSq {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobSq (P - Q)

/-- Grassmann chordal distance `d_chord(P, Q) = √((1/2) ‖P - Q‖_F²)`. -/
def chordalDist {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (chordalSq P Q)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

theorem sqNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem frobSq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = ∑ j : Fin n, ∑ i : Fin m, (A i j) ^ 2 := by
  unfold frobSq Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem frobSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq Aᵀ = frobSq A := by
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.transpose_apply]

theorem frobSq_mul_left_orth {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (U * A) = frobSq A := by
  unfold frobSq
  rw [Matrix.transpose_mul]
  calc
    (Aᵀ * Uᵀ * (U * A)).trace = (Aᵀ * (Uᵀ * U) * A).trace := by simp [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hU]; simp

theorem frobSq_mul_right_orth {m n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V * Vᵀ = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A * V) = frobSq A := by
  rw [← frobSq_transpose, Matrix.transpose_mul, frobSq_mul_left_orth (by simpa using hV),
      frobSq_transpose]

/-- Submultiplicativity of squared Frobenius norm: `‖A B‖_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
theorem frobSq_mul_le {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq, frobSq_eq_sum_sq]
  have hcs : ∀ (i : Fin m) (j : Fin n),
      ((A * B) i j) ^ 2 ≤ (∑ r : Fin p, (A i r) ^ 2) * ∑ r : Fin p, (B r j) ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => A i r) (fun r => B r j)
  calc
    ∑ j : Fin n, ∑ i : Fin m, ((A * B) i j) ^ 2
      ≤ ∑ j : Fin n, ∑ i : Fin m, (∑ r : Fin p, (A i r) ^ 2) * ∑ r : Fin p, (B r j) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hcs i j
    _ = (∑ i : Fin m, ∑ r : Fin p, (A i r) ^ 2) * ∑ j : Fin n, ∑ r : Fin p, (B r j) ^ 2 := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ = (∑ r : Fin p, ∑ i : Fin m, (A i r) ^ 2) * ∑ j : Fin n, ∑ r : Fin p, (B r j) ^ 2 := by
        rw [Finset.sum_comm]

theorem frobSq_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq, frobSq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

theorem frobSq_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A - B) ≤ 2 * frobSq A + 2 * frobSq B := by
  have h : A - B = A + (-B) := sub_eq_add_neg A B
  rw [h]
  have hneg : frobSq (-B) = frobSq B := by
    rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq]; simp
  linarith [frobSq_add_le A (-B)]

theorem frobSq_comm_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (comm A B) ≤ 4 * frobSq A * frobSq B := by
  unfold comm
  have h1 := frobSq_sub_le (A * B) (B * A)
  have h2 := frobSq_mul_le A B
  have h3 := frobSq_mul_le B A
  nlinarith

theorem frameProj_isOrthProj {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E) :
    IsOrthProj (frameProj E) := by
  constructor
  · unfold frameProj Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · unfold frameProj
    calc
      E * Eᵀ * (E * Eᵀ) = E * (Eᵀ * E) * Eᵀ := by simp [Matrix.mul_assoc]
      _ = E * (1 : Matrix (Fin k) (Fin k) ℝ) * Eᵀ := by rw [hE]
      _ = E * Eᵀ := by simp

theorem frameProj_trace {n k : ℕ} {E : Matrix (Fin n) (Fin k) ℝ} (hE : IsFrame E) :
    (frameProj E).trace = (k : ℝ) := by
  unfold frameProj
  rw [Matrix.trace_mul_comm, hE, Matrix.trace_one, Fintype.card_fin]

theorem orthProj_complement {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  constructor
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP.1]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP.2]; abel

theorem leadingFrame_isFrame {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hk : k ≤ n) : IsFrame (leadingFrame U hk) := by
  unfold IsFrame leadingFrame
  ext a b
  have h := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at h ⊢
  rw [h]; simp [Fin.ext_iff]

/-- Exact projector chordal identity: `d_chord²(P, Q) = (tr P + tr Q)/2 - tr(P Q)`. -/
theorem chordalSq_orthProj {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    chordalSq P Q = (P.trace + Q.trace) / 2 - (P * Q).trace := by
  unfold chordalSq frobSq
  rw [Matrix.transpose_sub, hP.1, hQ.1]
  have hexp : (P - Q) * (P - Q) = P + Q - P * Q - Q * P := by
    rw [sub_mul, mul_sub, mul_sub, hP.2, hQ.2]; abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm Q P]
  ring

/-- Left multiplication by an orthogonal projector never increases Frobenius norm. -/
theorem frobSq_orthProj_mul_le {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    frobSq (P * A) ≤ frobSq A := by
  have hdecomp : frobSq A = frobSq (P * A) + frobSq ((1 - P) * A) := by
    unfold frobSq
    have h1 : A = P * A + (1 - P) * A := by rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    conv_lhs => rw [h1]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hcross1 : (P * A)ᵀ * ((1 - P) * A) = 0 := by
      rw [Matrix.transpose_mul, hP.1]
      calc
        Aᵀ * P * ((1 - P) * A) = Aᵀ * (P * (1 - P)) * A := by simp [Matrix.mul_assoc]
        _ = Aᵀ * (0 : Matrix (Fin n) (Fin n) ℝ) * A := by rw [mul_sub, mul_one, hP.2, sub_self]
        _ = 0 := by simp
    have hcross2 : ((1 - P) * A)ᵀ * (P * A) = 0 := by
      rw [Matrix.transpose_mul, (orthProj_complement hP).1]
      calc
        Aᵀ * (1 - P) * (P * A) = Aᵀ * ((1 - P) * P) * A := by simp [Matrix.mul_assoc]
        _ = Aᵀ * (0 : Matrix (Fin n) (Fin n) ℝ) * A := by rw [sub_mul, one_mul, hP.2, sub_self]
        _ = 0 := by simp
    rw [hcross1, hcross2, Matrix.trace_zero, add_zero, zero_add]
  linarith [frobSq_nonneg ((1 - P) * A)]

/-- Right multiplication by an orthogonal projector never increases Frobenius norm. -/
theorem frobSq_mul_orthProj_le {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A * P) ≤ frobSq A := by
  rw [← frobSq_transpose, Matrix.transpose_mul, hP.1]
  calc
    frobSq (P * Aᵀ) ≤ frobSq Aᵀ := frobSq_orthProj_mul_le hP Aᵀ
    _ = frobSq A := frobSq_transpose A

/-- Orthogonal 4-block Frobenius Pythagoras for any orthogonal projector `P`:
`‖R‖_F² = ‖P R P‖_F² + ‖(1-P) R (1-P)‖_F² + ‖P R (1-P)‖_F² + ‖(1-P) R P‖_F²`. -/
theorem frobSq_four_blocks {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    frobSq R =
      frobSq (P * R * P) + frobSq ((1 - P) * R * (1 - P)) +
      frobSq (P * R * (1 - P)) + frobSq ((1 - P) * R * P) := by
  have hsplitL : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      frobSq A = frobSq (P * A) + frobSq ((1 - P) * A) := by
    intro A
    unfold frobSq
    have h1 : A = P * A + (1 - P) * A := by rw [← add_mul, add_sub_cancel, one_mul]
    conv_lhs => rw [h1]
    rw [Matrix.transpose_add, add_mul, mul_add, mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hc1 : (P * A)ᵀ * ((1 - P) * A) = 0 := by
      rw [Matrix.transpose_mul, hP.1]
      calc
        Aᵀ * P * ((1 - P) * A) = Aᵀ * (P * (1 - P)) * A := by simp [Matrix.mul_assoc]
        _ = Aᵀ * (0 : Matrix (Fin n) (Fin n) ℝ) * A := by rw [mul_sub, mul_one, hP.2, sub_self]
        _ = 0 := by simp
    have hc2 : ((1 - P) * A)ᵀ * (P * A) = 0 := by
      rw [Matrix.transpose_mul, (orthProj_complement hP).1]
      calc
        Aᵀ * (1 - P) * (P * A) = Aᵀ * ((1 - P) * P) * A := by simp [Matrix.mul_assoc]
        _ = Aᵀ * (0 : Matrix (Fin n) (Fin n) ℝ) * A := by rw [sub_mul, one_mul, hP.2, sub_self]
        _ = 0 := by simp
    rw [hc1, hc2, Matrix.trace_zero, add_zero, zero_add]
  have hsplitR : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      frobSq A = frobSq (A * P) + frobSq (A * (1 - P)) := by
    intro A
    rw [← frobSq_transpose A, hsplitL Aᵀ]
    rw [← frobSq_transpose (A * P), ← frobSq_transpose (A * (1 - P)),
        Matrix.transpose_mul, Matrix.transpose_mul, hP.1, (orthProj_complement hP).1]
  rw [hsplitL R, hsplitR (P * R), hsplitR ((1 - P) * R)]
  ring

end SubspaceBridge2.Base
