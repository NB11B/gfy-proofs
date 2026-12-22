/-!
# SHADOWS-SPACE-001 (WP 6.173) — Reed-Solomon Erasure Recovery over F₇ via Lagrange (26th Capstone)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Degree `≤ 2` polynomial `P(x) = c0 + c1*x + c2*x^2` over `F₇`:
  1. `rs_lagrange_012_recovers_all_343`: Lagrange interpolation from `{0, 1, 2}` recovers ALL `7^3 = 343`
     degree `≤ 2` polynomials at EVERY evaluation point `x ∈ F₇`!
  2. `rs_lagrange_124_recovers_erased_0_and_3`: Even after erasing BOTH `x = 0` and `x = 3`, Lagrange
     interpolation from `{1, 2, 4}` recovers ALL `343` polynomials identically at EVERY `x ∈ F₇`!
  3. `rs_two_points_ambiguous`: Negative control proving 2 points (`{0, 1}`) CANNOT uniquely recover
     a degree-2 polynomial (`P(x)=0` and `Q(x)=x(x-1)` agree on `{0, 1}` yet differ at `x = 2`)!
  4. `reed_solomon_f7_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV86ReedSolomonF7

def f7add (a b : Nat) : Nat := (a + b) % 7
def f7sub (a b : Nat) : Nat := (a + 7 - b % 7) % 7
def f7mul (a b : Nat) : Nat := (a * b) % 7

def f7inv (a : Nat) : Nat :=
  match a % 7 with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

def evalPoly (c0 c1 c2 x : Nat) : Nat :=
  f7add c0 (f7add (f7mul c1 x) (f7mul c2 (f7mul x x)))

def lagrange3 (x0 y0 x1 y1 x2 y2 x : Nat) : Nat :=
  let l0 := f7mul (f7mul (f7sub x x1) (f7inv (f7sub x0 x1)))
                  (f7mul (f7sub x x2) (f7inv (f7sub x0 x2)))
  let l1 := f7mul (f7mul (f7sub x x0) (f7inv (f7sub x1 x0)))
                  (f7mul (f7sub x x2) (f7inv (f7sub x1 x2)))
  let l2 := f7mul (f7mul (f7sub x x0) (f7inv (f7sub x2 x0)))
                  (f7mul (f7sub x x1) (f7inv (f7sub x2 x1)))
  f7add (f7mul y0 l0) (f7add (f7mul y1 l1) (f7mul y2 l2))

theorem rs_lagrange_012_recovers_all_343 :
    ∀ c0 c1 c2 x : Fin 7,
      lagrange3 0 (evalPoly c0 c1 c2 0)
                1 (evalPoly c0 c1 c2 1)
                2 (evalPoly c0 c1 c2 2) x.val = evalPoly c0 c1 c2 x.val := by
  decide

theorem rs_lagrange_124_recovers_erased_0_and_3 :
    ∀ c0 c1 c2 x : Fin 7,
      lagrange3 1 (evalPoly c0 c1 c2 1)
                2 (evalPoly c0 c1 c2 2)
                4 (evalPoly c0 c1 c2 4) x.val = evalPoly c0 c1 c2 x.val := by
  decide

theorem rs_two_points_ambiguous :
    evalPoly 0 0 0 0 = evalPoly 0 6 1 0 ∧
    evalPoly 0 0 0 1 = evalPoly 0 6 1 1 ∧
    evalPoly 0 0 0 2 ≠ evalPoly 0 6 1 2 := by
  decide

theorem reed_solomon_f7_master :
    (∀ c0 c1 c2 x : Fin 7,
      lagrange3 0 (evalPoly c0 c1 c2 0) 1 (evalPoly c0 c1 c2 1) 2 (evalPoly c0 c1 c2 2) x.val
      = evalPoly c0 c1 c2 x.val) ∧
    (∀ c0 c1 c2 x : Fin 7,
      lagrange3 1 (evalPoly c0 c1 c2 1) 2 (evalPoly c0 c1 c2 2) 4 (evalPoly c0 c1 c2 4) x.val
      = evalPoly c0 c1 c2 x.val) ∧
    (evalPoly 0 0 0 0 = evalPoly 0 6 1 0 ∧
     evalPoly 0 0 0 1 = evalPoly 0 6 1 1 ∧
     evalPoly 0 0 0 2 ≠ evalPoly 0 6 1 2) := by
  exact ⟨
    rs_lagrange_012_recovers_all_343,
    rs_lagrange_124_recovers_erased_0_and_3,
    rs_two_points_ambiguous
  ⟩

end DTBROrderNV86ReedSolomonF7
