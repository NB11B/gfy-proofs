import Mathlib
import OperatorMapStage10DD
import OreSeedsAndCommutation

/-!
# Target 7: Worked Example `Fix(takagi_egf; Jq_{1/2})`

Exact formalization on `PowerSeries ℚ` with `E = e^{x/4}`:
- Left multiplier `Q = (3 - E) - (3 - E^2) S_{1/2}`
- Takagi seed operator `L_T = I - ((1 + E^2)/4) S_{1/2}`
- Eliminated operator `L̃ = (3 - E) - ((3 - E^2)(1 + E)/4) S_{1/2}`
- Exact operator factorization `Q ∘ L_T = L̃ ∘ (I - S_{1/2})`
- Exact RHS evaluation `x^2 * Q(R_T) = -(E - 1)^3 (E^2 - 4 E - 9)`
- Full eliminated equation for `g = Fix(takagiEGF; Jq_{1/2})`, including the
  denominator-cleared primitive form `16 (E - 1)^3 (E^2 - 4 E - 9)`.

Zero `sorry`, standard axioms only.
-/

open OperatorMapStage10DD

namespace OreLean

/-- `E = e^{x/4}` in `PowerSeries ℚ`. -/
noncomputable def E4 : PowerSeries ℚ := expSeries (1 / 4 : ℚ)

lemma E4_sq : E4 ^ 2 = expSeries (1 / 2 : ℚ) := by
  rw [pow_two, E4, expSeries_mul]
  norm_num

lemma S_half_E4_sq : S (1 / 2 : ℚ) (E4 ^ 2) = E4 := by
  rw [E4_sq, S_expSeries, E4]
  norm_num

lemma S_half_takagiA : S (1 / 2 : ℚ) takagiA = PowerSeries.C (1 / 4 : ℚ) * (1 + E4) := by
  rw [takagiA, map_mul, S_C, map_add, map_one, ← E4_sq, S_half_E4_sq]

/-- The Takagi seed operator `L_T(f) = f - ((1 + e^{x/2})/4) S_{1/2}(f)`. -/
noncomputable def opLT (f : PowerSeries ℚ) : PowerSeries ℚ :=
  f - takagiA * S (1 / 2 : ℚ) f

/-- The left elimination multiplier `Q(h) = (3 - E) h - (3 - E^2) S_{1/2}(h)`. -/
noncomputable def opQ (h : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.C 3 - E4) * h - (PowerSeries.C 3 - E4 ^ 2) * S (1 / 2 : ℚ) h

/-- The eliminated operator `L̃(h) = (3 - E) h - ((3 - E^2)(1 + E)/4) S_{1/2}(h)`. -/
noncomputable def opLTilde (h : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.C 3 - E4) * h -
    (PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) * S (1 / 2 : ℚ) h

/-- Target 7a (Exact operator elimination identity):
    `Q (L_T f) = L̃ (f - S_{1/2} f)` for every `f : PowerSeries ℚ`. -/
theorem worked_Q_comp_LT (f : PowerSeries ℚ) :
    opQ (opLT f) = opLTilde (f - S (1 / 2 : ℚ) f) := by
  unfold opQ opLT opLTilde
  rw [map_sub, map_mul, S_half_takagiA, S_comp_S]
  rw [map_sub, S_comp_S]
  have hA : takagiA = PowerSeries.C (1 / 4 : ℚ) * (1 + E4 ^ 2) := by
    rw [takagiA, E4_sq]
  rw [hA]
  have h3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat PowerSeries.C 3
  have h4 : PowerSeries.C (1 / 4 : ℚ) * (4 : PowerSeries ℚ) = 1 := by
    rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num
  -- Clear factor 1/4 by multiplying out in PowerSeries ℚ
  have hcoeff :
      (PowerSeries.C 3 - E4) * (PowerSeries.C (1 / 4 : ℚ) * (1 + E4 ^ 2)) +
        (PowerSeries.C 3 - E4 ^ 2) =
      (PowerSeries.C 3 - E4) +
        PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4) := by
    have h4_ne : (4 : PowerSeries ℚ) ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact zero_ne_one h4
    apply mul_left_cancel₀ h4_ne
    calc
      (4 : PowerSeries ℚ) * ((PowerSeries.C 3 - E4) * (PowerSeries.C (1 / 4 : ℚ) * (1 + E4 ^ 2)) +
          (PowerSeries.C 3 - E4 ^ 2))
          = (PowerSeries.C (1 / 4 : ℚ) * 4) * ((PowerSeries.C 3 - E4) * (1 + E4 ^ 2)) +
              4 * (PowerSeries.C 3 - E4 ^ 2) := by ring
      _ = (PowerSeries.C 3 - E4) * (1 + E4 ^ 2) + 4 * (PowerSeries.C 3 - E4 ^ 2) := by
            rw [h4, one_mul]
      _ = 4 * (PowerSeries.C 3 - E4) + (PowerSeries.C 3 - E4 ^ 2) * (1 + E4) := by
            rw [h3]; ring
      _ = 4 * (PowerSeries.C 3 - E4) +
            (PowerSeries.C (1 / 4 : ℚ) * 4) * ((PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) := by
            rw [h4, one_mul]
      _ = (4 : PowerSeries ℚ) * ((PowerSeries.C 3 - E4) +
            PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) := by ring
  calc
    (PowerSeries.C 3 - E4) * (f - PowerSeries.C (1 / 4 : ℚ) * (1 + E4 ^ 2) * (S (1 / 2 : ℚ)) f) -
        (PowerSeries.C 3 - E4 ^ 2) *
          ((S (1 / 2 : ℚ)) f - PowerSeries.C (1 / 4 : ℚ) * (1 + E4) * (S (1 / 2 * (1 / 2) : ℚ)) f)
        = (PowerSeries.C 3 - E4) * f -
            ((PowerSeries.C 3 - E4) * (PowerSeries.C (1 / 4 : ℚ) * (1 + E4 ^ 2)) +
              (PowerSeries.C 3 - E4 ^ 2)) * (S (1 / 2 : ℚ)) f +
            (PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) *
              (S (1 / 2 * (1 / 2) : ℚ)) f := by ring
    _ = (PowerSeries.C 3 - E4) * f -
            ((PowerSeries.C 3 - E4) +
              PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) * (S (1 / 2 : ℚ)) f +
            (PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4)) *
              (S (1 / 2 * (1 / 2) : ℚ)) f := by rw [hcoeff]
    _ = (PowerSeries.C 3 - E4) * (f - (S (1 / 2 : ℚ)) f) -
            PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 3 - E4 ^ 2) * (1 + E4) *
              ((S (1 / 2 : ℚ)) f - (S (1 / 2 * (1 / 2) : ℚ)) f) := by ring

/-- Target 7b (Exact RHS identity):
    `x^2 * Q(R_T) = -(E - 1)^3 (E^2 - 4 E - 9)` in `PowerSeries ℚ`. -/
theorem worked_Q_RT_mul_X_sq :
    PowerSeries.X ^ 2 * opQ takagiRHS =
      - (E4 - 1) ^ 3 * (E4 ^ 2 - PowerSeries.C 4 * E4 - PowerSeries.C 9) := by
  unfold opQ
  have h1 : PowerSeries.X ^ 2 * takagiRHS = (1 - E4 ^ 2) ^ 2 := by
    rw [E4_sq]; exact takagiRHS_mul_X_sq
  have h2 : PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS =
      PowerSeries.C 4 * (1 - E4) ^ 2 := by
    have hSX2 : S (1 / 2 : ℚ) (PowerSeries.X ^ 2 * takagiRHS) =
        PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS) := by
      rw [map_mul, map_pow, S_X, mul_pow, ← map_pow]
      have h14 : (1 / 2 : ℚ) ^ 2 = 1 / 4 := by norm_num
      rw [h14]; ring
    have hSR : S (1 / 2 : ℚ) (PowerSeries.X ^ 2 * takagiRHS) = (1 - E4) ^ 2 := by
      rw [h1, map_pow, map_sub, map_one, S_half_E4_sq]
    have h414 : PowerSeries.C (4 : ℚ) * PowerSeries.C (1 / 4 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    calc
      PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS
          = (PowerSeries.C 4 * PowerSeries.C (1 / 4 : ℚ)) *
              (PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS) := by rw [h414, one_mul]
      _ = PowerSeries.C 4 * (PowerSeries.C (1 / 4 : ℚ) *
              (PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS)) := by ring
      _ = PowerSeries.C 4 * (1 - E4) ^ 2 := by rw [← hSX2, hSR]
  have h3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat PowerSeries.C 3
  have h4 : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := map_ofNat PowerSeries.C 4
  have h9 : PowerSeries.C (9 : ℚ) = (9 : PowerSeries ℚ) := map_ofNat PowerSeries.C 9
  calc
    PowerSeries.X ^ 2 *
        ((PowerSeries.C 3 - E4) * takagiRHS -
          (PowerSeries.C 3 - E4 ^ 2) * S (1 / 2 : ℚ) takagiRHS)
        = (PowerSeries.C 3 - E4) * (PowerSeries.X ^ 2 * takagiRHS) -
            (PowerSeries.C 3 - E4 ^ 2) * (PowerSeries.X ^ 2 * S (1 / 2 : ℚ) takagiRHS) := by ring
    _ = (PowerSeries.C 3 - E4) * (1 - E4 ^ 2) ^ 2 -
            (PowerSeries.C 3 - E4 ^ 2) * (PowerSeries.C 4 * (1 - E4) ^ 2) := by rw [h1, h2]
    _ = - (E4 - 1) ^ 3 * (E4 ^ 2 - PowerSeries.C 4 * E4 - PowerSeries.C 9) := by
          rw [h3, h4, h9]; ring

/-- Target 7c (Full eliminated equation for `g = Fix(takagiEGF; Jq_{1/2})`):
    If `g = takagiEGF + Jq (1/2) g`, then
    `x^2 * L̃(g - S_{1/2} g - (1/2) x g) = -(E - 1)^3 (E^2 - 4 E - 9)`. -/
theorem worked_fix_takagi_Jq_half {g : PowerSeries ℚ}
    (hg : g = takagiEGF + Jq (1 / 2 : ℚ) g) :
    PowerSeries.X ^ 2 * opLTilde (g - S (1 / 2 : ℚ) g - (1 / 2 : ℚ) • Mx g) =
      - (E4 - 1) ^ 3 * (E4 ^ 2 - PowerSeries.C 4 * E4 - PowerSeries.C 9) := by
  have hh := fix_Jq_half_h_eq hg
  rw [hh, ← worked_Q_comp_LT]
  have hLT : opLT takagiEGF = takagiRHS := takagiEGF_seed_eq
  rw [hLT]
  exact worked_Q_RT_mul_X_sq

/-- Target 7d (Primitive integer RHS form from `AUDIT.md` §6b):
    Multiplying by `-16` yields `16 (E - 1)^3 (E^2 - 4 E - 9)`. -/
theorem worked_fix_takagi_Jq_half_cleared {g : PowerSeries ℚ}
    (hg : g = takagiEGF + Jq (1 / 2 : ℚ) g) :
    - PowerSeries.C 16 *
        (PowerSeries.X ^ 2 * opLTilde (g - S (1 / 2 : ℚ) g - (1 / 2 : ℚ) • Mx g)) =
      PowerSeries.C 16 * (E4 - 1) ^ 3 * (E4 ^ 2 - PowerSeries.C 4 * E4 - PowerSeries.C 9) := by
  rw [worked_fix_takagi_Jq_half hg]
  ring

end OreLean
