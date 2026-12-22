import DTBRCore

/-!
# AdapterReedSolomon — Reed-Solomon F₇ Recovery & Corrupted-Symbol Negative Control

Literally `import`s `DTBRCore`! Proves:
  1. `rs_f7_recovers_all_343`: Lagrange interpolation recovers all `7^3 = 343` degree `≤ 2` polynomials
  2. `rs_corrupted_symbol_breaks_lagrange`: corrupting a single symbol (`y1: 0 ↦ 1`) breaks naive
     Lagrange recovery on the zero polynomial!
  3. `reedSolomonStratum : DTBRCore.VerifiedStratum`
-/

namespace AdapterReedSolomon

open DTBRCore

def f7add (a b : Nat) : Nat := (a + b) % 7
def f7sub (a b : Nat) : Nat := (a + 7 - b % 7) % 7
def f7mul (a b : Nat) : Nat := (a * b) % 7
def f7inv (a : Nat) : Nat :=
  match a % 7 with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

def evalPoly (c0 c1 c2 x : Nat) : Nat :=
  f7add c0 (f7add (f7mul c1 x) (f7mul c2 (f7mul x x)))

def lagrange3 (x0 y0 x1 y1 x2 y2 x : Nat) : Nat :=
  let l0 := f7mul (f7mul (f7sub x x1) (f7inv (f7sub x0 x1))) (f7mul (f7sub x x2) (f7inv (f7sub x0 x2)))
  let l1 := f7mul (f7mul (f7sub x x0) (f7inv (f7sub x1 x0))) (f7mul (f7sub x x2) (f7inv (f7sub x1 x2)))
  let l2 := f7mul (f7mul (f7sub x x0) (f7inv (f7sub x2 x0))) (f7mul (f7sub x x1) (f7inv (f7sub x2 x1)))
  f7add (f7mul y0 l0) (f7add (f7mul y1 l1) (f7mul y2 l2))

theorem rs_f7_recovers_all_343 :
    ∀ c0 c1 c2 x : Fin 7,
      lagrange3 0 (evalPoly c0 c1 c2 0) 1 (evalPoly c0 c1 c2 1) 2 (evalPoly c0 c1 c2 2) x.val
      = evalPoly c0 c1 c2 x.val := by
  decide

theorem rs_corrupted_symbol_breaks_lagrange :
    lagrange3 0 0 1 1 2 0 1 ≠ evalPoly 0 0 0 1 ∧
    lagrange3 0 0 1 1 2 0 3 ≠ evalPoly 0 0 0 3 := by
  decide

def reedSolomonStratum : VerifiedStratum where
  name := "reed_solomon_f7_erasure_recovery"
  α := Nat
  op := fun y => y % 7
  inv := fun y => y < 7
  preserves := fun y _ => Nat.mod_lt y (by decide)
  negWitness := 7
  negBreaks := by decide

end AdapterReedSolomon
