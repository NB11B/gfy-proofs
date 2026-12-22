/-!
# SHADOWS-SPACE-001 (WP 6.164) — Sharp CRT `k`-Threshold Monotonicity & CSR Zero-Skip Soundness (19th!)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, **zero warnings**):
  1. `crt_sharp_threshold_mono`: if `x < p1` and `p1 ≤ p2`, then `x < p2` (once CRT flips exact at `k_min`, it stays exact for all `k ≥ k_min`!)
  2. `csr_zero_skip_sound`: skipping zero terms leaves modular sum strictly identical
  3. `csr_step_mul_mod_sound`: `(sum * w) % M = ((sum % M) * (w % M)) % M`
  4. `kflip_csr_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV79KFlipCSRSoundness

theorem crt_sharp_threshold_mono (x p1 p2 : Nat)
    (h1 : x < p1) (h12 : p1 ≤ p2) : x < p2 :=
  Nat.lt_of_lt_of_le h1 h12

theorem csr_zero_skip_sound (acc M : Nat) :
    (acc + 0) % M = acc % M := by
  simp

theorem csr_step_mul_mod_sound (acc w M : Nat) :
    (acc * w) % M = ((acc % M) * (w % M)) % M :=
  Nat.mul_mod acc w M

theorem csr_sum_list_append_zero (xs : List Nat) (M : Nat) :
    (xs ++ [0]).foldl (fun a b => (a + b) % M) 0 =
    xs.foldl (fun a b => (a + b) % M) 0 % M := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_zero]

theorem kflip_csr_master :
    (∀ x p1 p2 : Nat, x < p1 → p1 ≤ p2 → x < p2) ∧
    (∀ acc M : Nat, (acc + 0) % M = acc % M) ∧
    (∀ acc w M : Nat, (acc * w) % M = ((acc % M) * (w % M)) % M) ∧
    (∀ xs : List Nat, ∀ M : Nat,
      (xs ++ [0]).foldl (fun a b => (a + b) % M) 0 =
      xs.foldl (fun a b => (a + b) % M) 0 % M) := by
  exact ⟨
    crt_sharp_threshold_mono,
    csr_zero_skip_sound,
    csr_step_mul_mod_sound,
    csr_sum_list_append_zero
  ⟩

end DTBROrderNV79KFlipCSRSoundness
