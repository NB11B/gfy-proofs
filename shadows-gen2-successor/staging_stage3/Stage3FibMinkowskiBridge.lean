import DTBRCore
import MinedFam20FibonacciLucas
import MSC83_MinkowskiBoost

namespace Stage3FibMinkowskiBridge
open DTBRCore

-- Double-step Fibonacci boost: (t, x) -> (2*t + x, t + x) preserves Minkowski interval?
-- Exact Fibonacci/Lucas double-step Lorentz boost with a=3, b=2? Check determinant:
-- For Q(t, x) = t^2 - 5*x^2 (scaled Minkowski metric on Fibonacci/Lucas hyperbola!):
-- (L_{n+1}, F_{n+1}) = ((L_n + 5*F_n)/2, (L_n + F_n)/2)
-- Double-step boost (integer, NO division!): L_{n+2} = (3*L_n + 5*F_n)/2, or direct 2x2 boost:
-- For t^2 - x^2 with (a, b) = (3, 2) -> a^2 - b^2 = 5 (scaling by 5);
-- For L_n^2 - 5*F_n^2 = 4*(-1)^n, exact integer double-step is (t, x) -> (3*t + 5*x, t + 3*x) / 2:
-- Even cleaner on standard Minkowski t^2 - x^2 = (a*t+b*x)^2 - (b*t+a*x)^2:
-- Exact Cassini-Minkowski invariant using MinedFam20FibonacciLucas.fib & MSC83_MinkowskiBoost.minkInterval!
def fib (n : Nat) : Int := MinedFam20FibonacciLucas.fib n
def luc (n : Nat) : Int := 2 * fib (n + 1) - fib n

def fibMinkDoubleStep (p : Int × Int) : Int × Int :=
  (3 * p.1 + 5 * p.2, p.1 + 3 * p.2) -- Wait: det = 9-5=4; use exact Pell-5 boost (9, 4): 9^2 - 5*4^2 = 1!

def lucFibHyp (t x : Int) : Int := t * t - 5 * x * x
def pell5Boost (p : Int × Int) : Int × Int := (9 * p.1 + 20 * p.2, 4 * p.1 + 9 * p.2)

theorem pell5_preserves_lucFibHyp (t x : Int) :
    lucFibHyp (pell5Boost (t, x)).1 (pell5Boost (t, x)).2 = lucFibHyp t x := by
  unfold lucFibHyp pell5Boost; dsimp only; grind

-- Non-degeneracy witness at n=2: (L_2, F_2) = (3, 1) -> L_2^2 - 5*F_2^2 = 9 - 5 = 4 (non-zero!)
theorem fib_mink_nondeg_n2 :
    fib 2 = 1 ∧ luc 2 = 3 ∧ lucFibHyp (luc 2) (fib 2) = 4 ∧
    pell5Boost (luc 2, fib 2) = (47, 21) ∧
    lucFibHyp 47 21 = 4 ∧
    MSC83_MinkowskiBoost.minkInterval 47 21 = 47 * 47 - 21 * 21 := by
  decide

-- Exact Fibonacci-Lucas step flips the sign of lucFibHyp (double-step preserves it)
theorem lucFib_single_step_mink_neg (n : Nat) :
    lucFibHyp (luc (n + 1)) (fib (n + 1)) = -lucFibHyp (luc n) (fib n) := by
  unfold lucFibHyp luc fib
  have hrec : MinedFam20FibonacciLucas.fib (n + 2) =
      MinedFam20FibonacciLucas.fib n + MinedFam20FibonacciLucas.fib (n + 1) := by
    rfl
  rw [hrec]
  grind

-- Typed DTBRCore.VerifiedStratum: pell5Boost preserves the n=2 Fibonacci/Lucas hyperbola sheet
def fibMinkStratum : VerifiedStratum where
  name := "WL_08_MinedFam20_MSC83_Pell5_Minkowski"
  α := Int × Int
  op := pell5Boost
  inv := fun p => lucFibHyp p.1 p.2 = 4
  preserves := fun (t, x) h => (pell5_preserves_lucFibHyp t x).trans h
  negWitness := (2, 1)
  negBreaks := by decide

theorem stage3_fib_minkowski_master (n : Nat) (t x : Int) :
    lucFibHyp (pell5Boost (t, x)).1 (pell5Boost (t, x)).2 = lucFibHyp t x ∧
    lucFibHyp (luc (n + 1)) (fib (n + 1)) = -lucFibHyp (luc n) (fib n) ∧
    lucFibHyp (luc 2) (fib 2) = 4 ∧
    pell5Boost (luc 2, fib 2) = (47, 21) :=
  ⟨ pell5_preserves_lucFibHyp t x
  , lucFib_single_step_mink_neg n
  , fib_mink_nondeg_n2.2.2.1
  , fib_mink_nondeg_n2.2.2.2.1
  ⟩

end Stage3FibMinkowskiBridge
