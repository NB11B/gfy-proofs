/-!
# Core Lean 4 Formal Power Series Uniqueness Lemma (Zero Mathlib)

Proves uniqueness of formal power series solutions to first-order linear recurrences
with nonzero leading denominators:
  `d(n) · c(n+1) = r(n) · c(n)` with `d(n) ≠ 0` for all `n : Nat`,
as well as general strong-induction recurrences where `c(n)` is uniquely determined
by `(c(0), …, c(n-1))`.

Used in Target 4 to close the final step from the Picard–Fuchs hypergeometric ODEs
for `y(t) = E₄(q)^{1/4}` (recurrence `(n+1)² c_{n+1} = (n + 1/12)(n + 5/12) c_n`, `c_0 = 1`)
and `y_λ(λ) = θ₃(q)²` (recurrence `(n+1)² c_{n+1} = (n + 1/2)² c_n`, `c_0 = 1`)
to all-coefficient equality with `₂F₁(1/12, 5/12; 1; t)` and `₂F₁(1/2, 1/2; 1; λ)`.

Zero Mathlib, zero Std, zero `sorry`, zero custom axioms.
-/

namespace SeriesUniqueness

universe u

/-- Abstract cancellation structure needed for first-order linear recurrences over `ℚ`:
    a zero element, multiplication, and left-cancellation by nonzero elements. -/
structure CancelMul (K : Type u) where
  zero : K
  mul : K → K → K
  mul_left_cancel_ne_zero : ∀ {x y z : K}, x ≠ zero → mul x y = mul x z → y = z

/-- **Uniqueness of Recursively Determined Power Series (First-Order Linear Recurrence)**:
    If two coefficient sequences `a, b : Nat → K` both satisfy `d n · c (n+1) = r n · c n`
    with `d n ≠ 0` for all `n`, and agree at `n = 0`, then `a n = b n` for all `n`. -/
theorem first_order_recurrence_unique
    {K : Type u} (M : CancelMul K)
    (d r : Nat → K)
    (hd : ∀ n : Nat, d n ≠ M.zero)
    (a b : Nat → K)
    (ha : ∀ n : Nat, M.mul (d n) (a (n + 1)) = M.mul (r n) (a n))
    (hb : ∀ n : Nat, M.mul (d n) (b (n + 1)) = M.mul (r n) (b n))
    (h0 : a 0 = b 0) :
    ∀ n : Nat, a n = b n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
      apply M.mul_left_cancel_ne_zero (hd k)
      rw [ha k, hb k, ih]

/-- **Uniqueness for General Order-`N` Strong-Induction Recurrences**:
    If `a` and `b` agree on `0, …, N-1` and for every `n ≥ N`, `a n` and `b n` are
    determined identically by their strictly earlier coefficients, then `a n = b n` for all `n`. -/
theorem strong_recurrence_unique
    {K : Type u}
    (N : Nat)
    (a b : Nat → K)
    (hinit : ∀ k : Nat, k < N → a k = b k)
    (hstep : ∀ n : Nat, N ≤ n → (∀ k : Nat, k < n → a k = b k) → a n = b n) :
    ∀ n : Nat, a n = b n := by
  intro n
  have hstrong : ∀ m : Nat, ∀ k : Nat, k < m → a k = b k := by
    intro m
    induction m with
    | zero =>
        intro k hk
        exact False.elim (Nat.not_lt_zero k hk)
    | succ m ih =>
        intro k hk
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | inl hlt => exact ih k hlt
        | inr heq =>
            rw [heq]
            by_cases hltN : m < N
            · exact hinit m hltN
            · exact hstep m (Nat.le_of_not_lt hltN) ih
  exact hstrong (n + 1) n (Nat.lt_succ_self n)

end SeriesUniqueness
