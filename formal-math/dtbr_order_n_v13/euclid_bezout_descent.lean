/-!
# SHADOWS-SPACE-001 (WP 6.40) — Second Blind External Test: Euclidean Algorithm & Bézout's Identity (`dtbr_order_n_v13`)

Tests the four-lane schema on **well-founded descent** over `ℕ²` (outside finite groups and simplex maps):
  1. `euclid_step_gcd_conserved`: `Nat.gcd b (a % b) = Nat.gcd a b` (`OmegaConserved` analog!)
  2. `euclid_step_strict_descent`: `0 < b → a % b < b` (well-founded measure / `log_scale` descent!)
  3. `egcd_bezout_identity`: extended Euclidean recursion `egcd a b = (g, x, y)` satisfies
     `(a : Int) * x + (b : Int) * y = (g : Int) ∧ g = Nat.gcd a b` for ALL `a, b : Nat`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV13

/-- 1. `gcd` is strictly conserved across every Euclidean reduction step (`OmegaConserved` analog). -/
theorem euclid_step_gcd_conserved (a b : Nat) :
    Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b (a % b), Nat.gcd_comm a b]
  exact (Nat.gcd_rec b a).symm

/-- 2. Strict well-founded descent on the second coordinate (`b > 0 → a % b < b`). -/
theorem euclid_step_strict_descent (a b : Nat) (hb : 0 < b) :
    a % b < b :=
  Nat.mod_lt a hb

/-- Extended Euclidean algorithm returning `(g, x, y)` with `a * x + b * y = g`. -/
def egcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    let (g, x1, y1) := egcd b (a % b)
    (g, y1, x1 - ((a / b : Nat) : Int) * y1)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

/-- 3. Universal Bézout's identity + `gcd` conservation for ALL `a, b : Nat`. -/
theorem egcd_bezout_identity (a b : Nat) :
    (a : Int) * (egcd a b).2.1 + (b : Int) * (egcd a b).2.2 = ((egcd a b).1 : Int) ∧
    (egcd a b).1 = Nat.gcd a b := by
  by_cases hb : b = 0
  · subst hb
    simp [egcd]
  · have hstep : egcd a b =
        ((egcd b (a % b)).1,
         (egcd b (a % b)).2.2,
         (egcd b (a % b)).2.1 - ((a / b : Nat) : Int) * (egcd b (a % b)).2.2) := by
      rw [egcd]
      simp [hb]
    rw [hstep]
    have ih := egcd_bezout_identity b (a % b)
    dsimp only
    refine ⟨?_, ?_⟩
    · have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have hnat := (Nat.div_add_mod a b).symm
        omega
      calc
        (a : Int) * (egcd b (a % b)).2.2 +
          (b : Int) * ((egcd b (a % b)).2.1 - ((a / b : Nat) : Int) * (egcd b (a % b)).2.2)
            = ((b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int)) * (egcd b (a % b)).2.2 +
              ((b : Int) * (egcd b (a % b)).2.1 - (b : Int) * (((a / b : Nat) : Int) * (egcd b (a % b)).2.2)) := by
                rw [hdiv, Int.mul_sub]
        _ = (b : Int) * (egcd b (a % b)).2.1 + ((a % b : Nat) : Int) * (egcd b (a % b)).2.2 := by
                rw [Int.add_mul, Int.mul_assoc]
                omega
        _ = ((egcd b (a % b)).1 : Int) := ih.1
    · rw [ih.2, euclid_step_gcd_conserved]
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

end DTBROrderNV13
