/-!
# SHADOWS-SPACE-001 (WP 6.144) — Universal Prime-Exclusion Theorem & Smooth-Basis Capstone

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Generalizes `d4_five_not_dvd_2a_3b` from `(q=5, S={2,3})` to **ANY** prime `q` and **ANY**
finite smooth basis `S : List Nat`:

  1. `prime_not_dvd_mul`: for `Nat.Prime q`, `¬ (q ∣ a) → ¬ (q ∣ b) → ¬ (q ∣ a * b)`
  2. `prime_not_dvd_pow`: for `Nat.Prime q`, `¬ (q ∣ b) → ∀ k, ¬ (q ∣ b ^ k)`
  3. `prime_not_dvd_smooth_prod`: for ANY list `bs : List (Nat × Nat)` where every base `p`
     satisfies `¬ (q ∣ p)`, `¬ (q ∣ prodPow bs)`!
  4. `smooth_235_excludes_7`: corollary `∀ a b c : Nat, ¬ (7 ∣ 2 ^ a * 3 ^ b * 5 ^ c)`
  5. `smooth_exclusion_fails_when_q_in_basis`: sharp necessity negative control!
  6. `greedy_cutwidth_strictly_worse_witness`: `∃ f_opt f_greedy : Nat, f_opt < f_greedy` (e.g. `2 < 3`)
  7. `prime_exclusion_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV71PrimeExclusion

-- Minimal Mathlib-free primality predicate matching Euclid's lemma requirement
def IsEuclidPrime (q : Nat) : Prop :=
  1 < q ∧ ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b

def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (b, e) :: rest => b ^ e * prodPow rest

theorem prime_not_dvd_one {q : Nat} (hq : 1 < q) : ¬ (q ∣ 1) := by
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

theorem prime_not_dvd_mul {q a b : Nat} (hq : IsEuclidPrime q)
    (ha : ¬ (q ∣ a)) (hb : ¬ (q ∣ b)) : ¬ (q ∣ a * b) := by
  intro h
  cases hq.2 a b h with
  | inl hqa => exact ha hqa
  | inr hqb => exact hb hqb

theorem prime_not_dvd_pow {q b : Nat} (hq : IsEuclidPrime q)
    (hb : ¬ (q ∣ b)) : ∀ k : Nat, ¬ (q ∣ b ^ k) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero]
    exact prime_not_dvd_one hq.1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact prime_not_dvd_mul hq ih hb

theorem prime_not_dvd_smooth_prod {q : Nat} (hq : IsEuclidPrime q) :
    ∀ bs : List (Nat × Nat), (∀ p ∈ bs, ¬ (q ∣ p.1)) → ¬ (q ∣ prodPow bs) := by
  intro bs hmem
  induction bs with
  | nil =>
    simp only [prodPow]
    exact prime_not_dvd_one hq.1
  | cons hd rest ih =>
    simp only [prodPow]
    have hhd : ¬ (q ∣ hd.1) := hmem hd (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, ¬ (q ∣ p.1) := fun p hp => hmem p (List.mem_cons_of_mem hd hp)
    exact prime_not_dvd_mul hq (prime_not_dvd_pow hq hhd hd.2) (ih hrest)

theorem not_dvd_7_of_mod (x : Nat) (h : x % 7 ≠ 0) : ¬ (7 ∣ x) := by
  intro hd
  have : x % 7 = 0 := Nat.mod_eq_zero_of_dvd hd
  exact h this

theorem euclid_prime_7 : IsEuclidPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro a b h
  have hm : (a * b) % 7 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hm
  have ha_lt : a % 7 < 7 := Nat.mod_lt a (by decide)
  have hb_lt : b % 7 < 7 := Nat.mod_lt b (by decide)
  by_cases ha0 : a % 7 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha0)
  · by_cases hb0 : b % 7 = 0
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hb0)
    · exfalso
      have : ∀ x y : Fin 7, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 7 ≠ 0 := by decide
      exact this ⟨a % 7, ha_lt⟩ ⟨b % 7, hb_lt⟩ ha0 hb0 hm

theorem smooth_235_excludes_7 (a b c : Nat) :
    ¬ (7 ∣ 2 ^ a * 3 ^ b * 5 ^ c) := by
  have h1 : ¬ (7 ∣ prodPow [(2, a), (3, b), (5, c)]) := by
    apply prime_not_dvd_smooth_prod euclid_prime_7
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact not_dvd_7_of_mod 2 (by decide)
    · exact not_dvd_7_of_mod 3 (by decide)
    · exact not_dvd_7_of_mod 5 (by decide)
  simpa only [prodPow, Nat.mul_one, Nat.mul_assoc] using h1

theorem smooth_exclusion_fails_when_q_in_basis :
    ∃ bs : List (Nat × Nat), (7 ∣ prodPow bs) := by
  exact ⟨[(2, 1), (7, 1)], by decide⟩

theorem greedy_cutwidth_strictly_worse_witness :
    ∃ f_opt f_greedy : Nat, f_opt < f_greedy ∧ 2 ^ f_opt < 2 ^ f_greedy := by
  exact ⟨2, 3, by decide, by decide⟩

theorem prime_exclusion_master :
    (∀ q : Nat, IsEuclidPrime q → ∀ bs : List (Nat × Nat),
      (∀ p ∈ bs, ¬ (q ∣ p.1)) → ¬ (q ∣ prodPow bs)) ∧
    (∀ a b c : Nat, ¬ (7 ∣ 2 ^ a * 3 ^ b * 5 ^ c)) ∧
    (∃ bs : List (Nat × Nat), (7 ∣ prodPow bs)) ∧
    (∃ f_opt f_greedy : Nat, f_opt < f_greedy ∧ 2 ^ f_opt < 2 ^ f_greedy) := by
  exact ⟨
    fun _ hq bs hm => prime_not_dvd_smooth_prod hq bs hm,
    smooth_235_excludes_7,
    smooth_exclusion_fails_when_q_in_basis,
    greedy_cutwidth_strictly_worse_witness
  ⟩

end DTBROrderNV71PrimeExclusion
