import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam58FibonacciInduction
namespace MinedFam66FibMatrixPower
open DTBRCore MinedFam7LinearAlgebra MinedFam58FibonacciInduction

def fibMat : M2 := ⟨1, 1, 1, 0⟩

def fibMatPow : Nat → M2
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => mul2 (fibMatPow n) fibMat

theorem fibMatPow_entries (n : Nat) :
    fibMatPow (n + 1) = ⟨fib (n + 2), fib (n + 1), fib (n + 1), fib n⟩ := by
  induction n with
  | zero => decide
  | succ k ih =>
    change mul2 (fibMatPow (k + 1)) fibMat = ⟨fib (k + 3), fib (k + 2), fib (k + 2), fib (k + 1)⟩
    rw [ih]
    simp only [fibMat, mul2, M2.mk.injEq]
    have h1 : fib (k + 3) = fib (k + 1) + fib (k + 2) := rfl
    have h2 : fib (k + 2) = fib k + fib (k + 1) := rfl
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem fibMatPow_det (n : Nat) : det2 (fibMatPow n) = (-1 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hdm : det2 (mul2 (fibMatPow k) fibMat) = det2 (fibMatPow k) * det2 fibMat := by
      unfold det2 mul2 fibMat; grind
    change det2 (mul2 (fibMatPow k) fibMat) = (-1 : Int) ^ (k + 1)
    rw [hdm, ih]
    have hfd : det2 fibMat = -1 := by decide
    rw [hfd, Int.pow_succ]

theorem fibMat_cassini_via_det (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = (-1 : Int) ^ (n + 1) := by
  have hd := fibMatPow_det (n + 1)
  rw [fibMatPow_entries n] at hd
  exact hd

theorem fibMat_sq_trace : tr2 (fibMatPow 2) = 3 := by decide

def fibMatStratum : VerifiedStratum where
  name := "FibMatrixUnimodular"
  α := M2
  op := fun m => mul2 m fibMat
  inv := fun m => det2 m = 1 ∨ det2 m = -1
  preserves := fun m hm => by
    have hdm : det2 (mul2 m fibMat) = det2 m * (-1) := by unfold det2 mul2 fibMat; grind
    rw [hdm]
    cases hm with
    | inl h => right; rw [h]; decide
    | inr h => left; rw [h]; decide
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

end MinedFam66FibMatrixPower
