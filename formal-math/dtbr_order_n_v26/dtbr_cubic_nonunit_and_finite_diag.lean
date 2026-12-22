/-!
# SHADOWS-SPACE-001 (WP 6.53) — Non-Unit Cubic Witness & Finite-List Diagonalization (`dtbr_order_n_v26`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `cubic_scale2_multiplies_norm_by_8`: scaling `(a, b, c)` by `2` multiplies
     `cubicNorm` by `2^3 = 8` universally.
  2. `cubic_scale2_breaks_norm_one`: at `(1, 0, 0)`, scaling by `2` yields `cubicNorm = 8 ≠ 1`.
  3. `finite_list_cannot_capture_all_bool_fns`: no finite list `xs : List (Nat → Bool)`
     contains every `Nat → Bool` predicate (explicit Cantor diagonal witness!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV26

def cubicNorm (a b c : Int) : Int :=
  a * a * a + 2 * (b * b * b) + 4 * (c * c * c) - 6 * (a * b * c)

/-- 1. Universal homogeneity degree 3: `N(2a, 2b, 2c) = 8 * N(a, b, c)`. -/
theorem cubic_scale2_multiplies_norm_by_8 (a b c : Int) :
    cubicNorm (2 * a) (2 * b) (2 * c) = 8 * cubicNorm a b c := by
  simp only [cubicNorm]
  have e8 : (2 : Int) * 2 * 2 = 8 := by decide
  have t1 : (2 * a) * (2 * a) * (2 * a) = 8 * (a * a * a) := by
    calc (2 * a) * (2 * a) * (2 * a) = (2 * 2 * 2) * (a * a * a) := by ac_rfl
      _ = 8 * (a * a * a) := by rw [e8]
  have t2 : 2 * ((2 * b) * (2 * b) * (2 * b)) = 8 * (2 * (b * b * b)) := by
    calc 2 * ((2 * b) * (2 * b) * (2 * b)) = 2 * ((2 * 2 * 2) * (b * b * b)) := by ac_rfl
      _ = 8 * (2 * (b * b * b)) := by rw [e8]; ac_rfl
  have t3 : 4 * ((2 * c) * (2 * c) * (2 * c)) = 8 * (4 * (c * c * c)) := by
    calc 4 * ((2 * c) * (2 * c) * (2 * c)) = 4 * ((2 * 2 * 2) * (c * c * c)) := by ac_rfl
      _ = 8 * (4 * (c * c * c)) := by rw [e8]; ac_rfl
  have t4 : 6 * ((2 * a) * (2 * b) * (2 * c)) = 8 * (6 * (a * b * c)) := by
    calc 6 * ((2 * a) * (2 * b) * (2 * c)) = 6 * ((2 * 2 * 2) * (a * b * c)) := by ac_rfl
      _ = 8 * (6 * (a * b * c)) := by rw [e8]; ac_rfl
  rw [t1, t2, t3, t4]
  omega

/-- 2. Concrete non-unit cubic refutation: `N(2, 0, 0) = 8 ≠ 1`. -/
theorem cubic_scale2_breaks_norm_one : cubicNorm 2 0 0 ≠ 1 := by decide

/-- Helper: diagonalize over a finite list of `Nat → Bool` predicates. -/
def diagList (xs : List (Nat → Bool)) (n : Nat) : Bool :=
  match xs[n]? with
  | some f => !(f n)
  | none => false

/-- 3. No finite list captures every `Nat → Bool` predicate. -/
theorem finite_list_cannot_capture_all_bool_fns (xs : List (Nat → Bool)) :
    ∃ g : Nat → Bool, g ∉ xs := by
  refine ⟨diagList xs, ?_⟩
  intro hmem
  rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
  have hval := congrFun heq i
  have hidx : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
  simp only [diagList, hidx] at hval
  cases hf : xs[i] i <;> simp [hf] at hval

end DTBROrderNV26
