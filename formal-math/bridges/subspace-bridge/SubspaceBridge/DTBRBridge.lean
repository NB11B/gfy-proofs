import SubspaceBridge.Core
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# SubspaceBridge.DTBRBridge

Proves the bridge between `gfy-proofs` DTBR operators and the Leibniz–Bocker / quantum
orthogonal-projector formalism:

1. **Centroid projector `J₄ / 4`** (`AdapterTetrahedron.k4CentroidScaled`,
   `GraphHolonomyMaster.centroid64`): rank-1 orthogonal projector onto the uniform direction
   `u = (1/2, 1/2, 1/2, 1/2)`, which is also a pure real density matrix `u uᵀ`.
2. **`ω`-conservation = residual confinement**: any `ω`-conserving map on `ℝ⁴` (in particular
   the `S₄` Coxeter swaps `swap01`, `swap12`, `swap23` from `AdapterTetrahedron.lean`)
   has its increment `φ = f(x) - x` lying 100% in the orthogonal residual `(I - J₄/4) ℝ⁴`,
   whereas `leakyOp` has nonzero projection onto the centroid mode.
3. **Pairwise averaging operators `pair2Mat4 / 2`** (`GraphHolonomyMaster.lean`): every
   pairwise averaging matrix `M_{ij}` (`i ≠ j`) is a rank-3 orthogonal projector
   `I - (1/2)(e_i - e_j)(e_i - e_j)ᵀ` that conserves `ω` and fixes `J₄ / 4`.
4. **Finite-time centroid collapse & projector holonomy**: the 6-edge `k64` sequence collapses
   to `J₄ / 4`, whereas `k48` is not idempotent; adjacent pairwise projectors do not commute,
   while disjoint pairwise projectors do commute.
5. **Spectral bridge to `mixMid01`** (`mix_mid_commute_and_boundary.lean`): for all `p ≠ 0`,
   `mixMid01Mat p = P_{01} + ((p - 2)/p) (I - P_{01})`, explaining universal commutation across
   all bases `p, q`, projector collapse at `p = 2`, and reflection (`swap01`) at `p = 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge.DTBRBridge

open Matrix Finset SubspaceBridge.Core
open scoped BigOperators

/-! ## 1. The rank-1 centroid projector `J₄ / 4` -/

/-- Unit vector along the all-ones direction in `ℝ⁴`: `u = (1/2, 1/2, 1/2, 1/2)`. -/
def u4 : Fin 4 → ℝ := fun _ => 1 / 2

/-- The `4 × 4` uniform centroid projector `J₄ / 4`. -/
def J4Proj : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ => (1 / 4 : ℝ)

/-- Total weight functional `ω(x) = x₀ + x₁ + x₂ + x₃` (real counterpart of `AdapterTetrahedron.omega`). -/
def omega4 (x : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, x i

theorem u4_unit : sqNorm u4 = 1 := by
  simp [sqNorm, dotProduct, u4, Fin.sum_univ_four]
  norm_num

theorem J4Proj_eq_outerProd : J4Proj = outerProd u4 := by
  ext i j
  simp [J4Proj, outerProd, Matrix.vecMulVec, u4]
  norm_num

theorem J4Proj_isOrthProj : IsOrthProj J4Proj := by
  constructor
  · unfold Matrix.IsSymm; ext i j; simp [J4Proj]
  · ext i j
    rw [Matrix.mul_apply]
    simp [J4Proj, Fin.sum_univ_four]

theorem J4Proj_trace : J4Proj.trace = 1 := by
  simp [J4Proj, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-- `J₄ / 4` is also a pure real density matrix (PSD, symmetric, trace 1). -/
theorem J4Proj_isDensityMatrix : IsDensityMatrix J4Proj :=
  ⟨orthProj_posSemidef J4Proj_isOrthProj, J4Proj_trace⟩

/-- Matches `AdapterTetrahedron.k4CentroidScaled`: `4 • (J₄/4) x = (ω(x), ω(x), ω(x), ω(x))`. -/
theorem J4Proj_matches_k4CentroidScaled (x : Fin 4 → ℝ) :
    (4 : ℝ) • J4Proj.mulVec x = fun _ => omega4 x := by
  ext i
  simp [J4Proj, omega4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Matches `GraphHolonomyMaster.centroid64`: `64 • (J₄/4) = 16 • J₄`. -/
theorem J4Proj_matches_centroid64 :
    (64 : ℝ) • J4Proj = Matrix.of fun _ _ => (16 : ℝ) := by
  ext i j
  simp [J4Proj]
  norm_num

/-! ## 2. `ω`-conserving moves have increments purely in the residual -/

/-- **Proved Bridge (DTBR Conservation = Zero Mode Projection):**
For ANY `ω`-conserving transition `f : ℝ⁴ → ℝ⁴` (`ω(f x) = ω(x)`), the Leibniz–Bocker
increment `φ = f(x) - x` has zero projection onto `J₄ / 4` and lies 100% in the orthogonal
residual `(I - J₄/4) ℝ⁴`. -/
theorem omega_conserving_increment_in_residual (f : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hf : ∀ x, omega4 (f x) = omega4 x) (x : Fin 4 → ℝ) :
    let φ := f x - x
    J4Proj.mulVec φ = 0 ∧
    (1 - J4Proj).mulVec φ = φ ∧
    sqNorm ((1 - J4Proj).mulVec φ) = sqNorm φ := by
  intro φ
  have hproj : J4Proj.mulVec φ = 0 := by
    ext i
    have hω : omega4 (f x) = omega4 x := hf x
    simp only [omega4, Fin.sum_univ_four] at hω
    simp only [J4Proj, φ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply,
      Fin.sum_univ_four]
    linarith
  have hres : (1 - J4Proj).mulVec φ = φ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hproj, sub_zero]
  exact ⟨hproj, hres, by rw [hres]⟩

/-- `S₄` Coxeter generators on `ℝ⁴` (real counterparts of `AdapterTetrahedron.swap01/12/23`). -/
def swap01 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1, x 0, x 2, x 3]
def swap12 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, x 2, x 1, x 3]
def swap23 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, x 3, x 2]

theorem swap01_conserves_omega (x : Fin 4 → ℝ) : omega4 (swap01 x) = omega4 x := by
  simp [omega4, swap01, Fin.sum_univ_four]; ring

theorem swap12_conserves_omega (x : Fin 4 → ℝ) : omega4 (swap12 x) = omega4 x := by
  simp [omega4, swap12, Fin.sum_univ_four]; ring

theorem swap23_conserves_omega (x : Fin 4 → ℝ) : omega4 (swap23 x) = omega4 x := by
  simp [omega4, swap23, Fin.sum_univ_four]; ring

theorem swap01_increment_in_residual (x : Fin 4 → ℝ) :
    J4Proj.mulVec (swap01 x - x) = 0 ∧ (1 - J4Proj).mulVec (swap01 x - x) = swap01 x - x :=
  let h := omega_conserving_increment_in_residual swap01 swap01_conserves_omega x
  ⟨h.1, h.2.1⟩

theorem swap12_increment_in_residual (x : Fin 4 → ℝ) :
    J4Proj.mulVec (swap12 x - x) = 0 ∧ (1 - J4Proj).mulVec (swap12 x - x) = swap12 x - x :=
  let h := omega_conserving_increment_in_residual swap12 swap12_conserves_omega x
  ⟨h.1, h.2.1⟩

theorem swap23_increment_in_residual (x : Fin 4 → ℝ) :
    J4Proj.mulVec (swap23 x - x) = 0 ∧ (1 - J4Proj).mulVec (swap23 x - x) = swap23 x - x :=
  let h := omega_conserving_increment_in_residual swap23 swap23_conserves_omega x
  ⟨h.1, h.2.1⟩

/-- Negative control (`AdapterTetrahedron.leakyOp`): adding 1 to coordinate 0 injects a
nonzero component `(1/4, 1/4, 1/4, 1/4)` into the centroid mode. -/
def leakyOp4 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0 + 1, x 1, x 2, x 3]

theorem leakyOp4_nonzero_centroid_projection (x : Fin 4 → ℝ) :
    J4Proj.mulVec (leakyOp4 x - x) = (fun _ => (1 / 4 : ℝ)) ∧
    sqNorm (J4Proj.mulVec (leakyOp4 x - x)) = 1 / 4 ∧
    J4Proj.mulVec (leakyOp4 x - x) ≠ 0 := by
  have hval : J4Proj.mulVec (leakyOp4 x - x) = fun _ => (1 / 4 : ℝ) := by
    ext i
    simp [J4Proj, leakyOp4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; simp [sqNorm, dotProduct, Fin.sum_univ_four]
  · intro h
    have h0 := congrFun h 0
    rw [hval] at h0
    norm_num at h0

/-! ## 3. Pairwise averaging matrices `pair2Mat4 / 2` are rank-3 orthogonal projectors -/

/-- Pairwise averaging matrix `M_{ij} = (1/2) pair2Mat4 i j` from `GraphHolonomyMaster.lean`. -/
def pairProj4 (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    if (r = i ∧ c = i) ∨ (r = j ∧ c = j) ∨ (r = i ∧ c = j) ∨ (r = j ∧ c = i) then (1 / 2 : ℝ)
    else if r = c then 1
    else 0

/-- **Proved Bridge (Pairwise Averaging = Rank-3 Orthogonal Projector):**
For any distinct `i ≠ j : Fin 4`, `pairProj4 i j` is an orthogonal projector of trace 3
(explicitly `I - (1/2)(e_i - e_j)(e_i - e_j)ᵀ`). -/
theorem pairProj4_eq_one_sub_antisym {i j : Fin 4} (hij : i ≠ j) :
    pairProj4 i j = 1 - (1 / 2 : ℝ) • outerProd (Pi.single i (1 : ℝ) - Pi.single j 1) := by
  ext r c
  simp only [pairProj4, outerProd, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hci : c = i <;> by_cases hcj : c = j <;>
    simp [hri, hrj, hci, hcj, hij, hij.symm] <;> try norm_num

theorem pairProj4_isOrthProj {i j : Fin 4} (hij : i ≠ j) : IsOrthProj (pairProj4 i j) := by
  have hsq : sqNorm (Pi.single i (1 : ℝ) - Pi.single j 1) = 2 := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (simp [sqNorm, dotProduct, Fin.sum_univ_four, Pi.single_apply]; norm_num)
  rw [pairProj4_eq_one_sub_antisym hij]
  let v : Fin 4 → ℝ := Pi.single i 1 - Pi.single j 1
  have hP : IsOrthProj ((1 / 2 : ℝ) • outerProd v) := by
    constructor
    · unfold Matrix.IsSymm
      ext r c
      simp [outerProd, Matrix.vecMulVec, mul_comm]
    · ext r c
      rw [Matrix.mul_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, outerProd, Matrix.vecMulVec_apply]
      calc
        ∑ k : Fin 4, 1 / 2 * (v r * v k) * (1 / 2 * (v k * v c))
          = (1 / 4 : ℝ) * (v r * v c) * (∑ k : Fin 4, v k * v k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (1 / 4 : ℝ) * (v r * v c) * 2 := by
              have : ∑ k : Fin 4, v k * v k = 2 := hsq
              rw [this]
        _ = 1 / 2 * (v r * v c) := by ring
  exact orthProj_complement hP

theorem pairProj4_trace {i j : Fin 4} (hij : i ≠ j) : (pairProj4 i j).trace = 3 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      (simp [pairProj4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]; norm_num)

theorem pairProj4_fixes_J4Proj {i j : Fin 4} (hij : i ≠ j) :
    pairProj4 i j * J4Proj = J4Proj ∧ J4Proj * pairProj4 i j = J4Proj := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      (constructor <;> (ext r c; rw [Matrix.mul_apply]; fin_cases r <;> fin_cases c <;>
        (simp [pairProj4, J4Proj, Fin.sum_univ_four]; try norm_num)))

/-! ## 4. Finite-time centroid collapse (`k64`), non-idempotence (`k48`), and holonomy -/

/-- Real-valued edge-sequence evaluator matching `GraphHolonomyMaster.evalEdges4` (scaled by `1/2` per edge). -/
def evalEdges4Real (edges : List (Fin 4 × Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  edges.foldl (fun acc e => pairProj4 e.1 e.2 * acc) 1

def k64Edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (3, 0), (0, 2), (1, 3), (2, 3)]
def k48Edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (3, 0), (2, 3), (0, 2), (1, 3)]

/-- **Proved Bridge (`GraphHolonomyMaster.k64_is_exact_centroid_projector`):**
The 6-step product of rank-3 pairwise projectors along `k64Edges` collapses in finite time
to the exact rank-1 Grassmann centroid projector `J₄ / 4`. -/
theorem k64_eq_J4Proj : evalEdges4Real k64Edges = J4Proj := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [evalEdges4Real, k64Edges, pairProj4, J4Proj, Matrix.mul_apply, Fin.sum_univ_four]; try norm_num)

/-- **Proved Bridge (`GraphHolonomyMaster.k48_not_idempotent`):**
Reordering the same 6 edges to `k48Edges` yields a non-idempotent operator (`M² ≠ M`). -/
theorem k48_not_idempotent :
    evalEdges4Real k48Edges * evalEdges4Real k48Edges ≠ evalEdges4Real k48Edges := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [Matrix.mul_apply] at h02
  simp [evalEdges4Real, k48Edges, pairProj4, Matrix.mul_apply, Fin.sum_univ_four] at h02
  norm_num at h02

/-- Non-commutativity of adjacent pairwise projectors (source of order-dependent holonomy). -/
theorem pairProj4_noncomm_adjacent :
    pairProj4 0 1 * pairProj4 1 2 ≠ pairProj4 1 2 * pairProj4 0 1 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [Matrix.mul_apply, Matrix.mul_apply] at h02
  simp [pairProj4, Fin.sum_univ_four] at h02

/-- Commutativity of disjoint pairwise projectors `M_{01}` and `M_{23}`. -/
theorem pairProj4_comm_disjoint :
    pairProj4 0 1 * pairProj4 2 3 = pairProj4 2 3 * pairProj4 0 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  fin_cases r <;> fin_cases c <;>
    (simp [pairProj4, Fin.sum_univ_four]; try norm_num)

/-! ## 5. Spectral bridge to `mixMid01` (`mix_mid_commute_and_boundary.lean`) -/

/-- Real matrix of `mixMid01 p` on `ℝ⁴`: averages coordinates 0 and 1 with weights `((p-1)/p, 1/p)`. -/
def mixMid01Mat (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then (p - 1) / p
    else if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) then 1 / p
    else if r = c then 1
    else 0

/-- **Proved Bridge (Spectral Decomposition of `mixMid01`):**
For every `p ≠ 0`, `mixMid01Mat p = P_{01} + ((p - 2)/p)(I - P_{01})`. -/
theorem mixMid01Mat_spectral {p : ℝ} (hp : p ≠ 0) :
    mixMid01Mat p = pairProj4 0 1 + ((p - 2) / p) • (1 - pairProj4 0 1) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [mixMid01Mat, pairProj4]; try field_simp [hp]; try ring)

/-- Universal pairwise commutation across all bases `p, q ≠ 0` (follows immediately from sharing
the orthogonal projector decomposition `{P_{01}, I - P_{01}}`). -/
theorem mixMid01Mat_comm {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    mixMid01Mat p * mixMid01Mat q = mixMid01Mat q * mixMid01Mat p := by
  rw [mixMid01Mat_spectral hp, mixMid01Mat_spectral hq]
  have hP := pairProj4_isOrthProj (by decide : (0 : Fin 4) ≠ 1)
  have h1 := orthProj_mul_complement hP
  have h2 := complement_mul_orthProj hP
  have h3 := (orthProj_complement hP).2
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hP.2, h1, h2, h3, smul_zero, add_zero, zero_add]
  rw [mul_comm ((p - 2) / p) ((q - 2) / q)]

theorem mixMid01Mat_two_eq_pairProj : mixMid01Mat 2 = pairProj4 0 1 := by
  rw [mixMid01Mat_spectral (by norm_num)]
  norm_num

theorem mixMid01Mat_one_eq_swap01 (x : Fin 4 → ℝ) :
    (mixMid01Mat 1).mulVec x = swap01 x := by
  ext i
  fin_cases i <;>
    (simp [mixMid01Mat, swap01, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)

end SubspaceBridge.DTBRBridge
