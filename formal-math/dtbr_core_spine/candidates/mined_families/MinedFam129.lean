import DTBRCore
namespace MinedFam129
open DTBRCore

def isInj {n m : Nat} (f : Fin n → Fin m) : Prop := ∀ i j : Fin n, f i = f j → i = j

theorem php_2_1_no_inj (f : Fin 2 → Fin 1) : ¬ isInj f := by
  intro hinj
  have h01 : f ⟨0, by decide⟩ = f ⟨1, by decide⟩ := Fin.eq_of_val_eq (by omega)
  have := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ h01
  simp at this

theorem php_3_2_no_inj (f : Fin 3 → Fin 2) : ¬ isInj f := by
  intro hinj
  have h0 := (f ⟨0, by decide⟩).isLt
  have h1 := (f ⟨1, by decide⟩).isLt
  have h2 := (f ⟨2, by decide⟩).isLt
  by_cases e01 : (f ⟨0, by decide⟩).val = (f ⟨1, by decide⟩).val
  · have := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ (Fin.eq_of_val_eq e01); simp at this
  · by_cases e02 : (f ⟨0, by decide⟩).val = (f ⟨2, by decide⟩).val
    · have := hinj ⟨0, by decide⟩ ⟨2, by decide⟩ (Fin.eq_of_val_eq e02); simp at this
    · have e12 : (f ⟨1, by decide⟩).val = (f ⟨2, by decide⟩).val := by omega
      have := hinj ⟨1, by decide⟩ ⟨2, by decide⟩ (Fin.eq_of_val_eq e12); simp at this

theorem php_4_3_no_inj (f : Fin 4 → Fin 3) : ¬ isInj f := by
  intro hinj
  have h0 := (f ⟨0, by decide⟩).isLt; have h1 := (f ⟨1, by decide⟩).isLt
  have h2 := (f ⟨2, by decide⟩).isLt; have h3 := (f ⟨3, by decide⟩).isLt
  by_cases e01 : (f ⟨0, by decide⟩).val = (f ⟨1, by decide⟩).val
  · have := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ (Fin.eq_of_val_eq e01); simp at this
  · by_cases e02 : (f ⟨0, by decide⟩).val = (f ⟨2, by decide⟩).val
    · have := hinj ⟨0, by decide⟩ ⟨2, by decide⟩ (Fin.eq_of_val_eq e02); simp at this
    · by_cases e03 : (f ⟨0, by decide⟩).val = (f ⟨3, by decide⟩).val
      · have := hinj ⟨0, by decide⟩ ⟨3, by decide⟩ (Fin.eq_of_val_eq e03); simp at this
      · by_cases e12 : (f ⟨1, by decide⟩).val = (f ⟨2, by decide⟩).val
        · have := hinj ⟨1, by decide⟩ ⟨2, by decide⟩ (Fin.eq_of_val_eq e12); simp at this
        · by_cases e13 : (f ⟨1, by decide⟩).val = (f ⟨3, by decide⟩).val
          · have := hinj ⟨1, by decide⟩ ⟨3, by decide⟩ (Fin.eq_of_val_eq e13); simp at this
          · have e23 : (f ⟨2, by decide⟩).val = (f ⟨3, by decide⟩).val := by omega
            have := hinj ⟨2, by decide⟩ ⟨3, by decide⟩ (Fin.eq_of_val_eq e23); simp at this

theorem php_id_inj (n : Nat) : isInj (fun i : Fin n => i) := fun _ _ h => h
theorem php_2_2_inj : isInj (fun i : Fin 2 => i) := php_id_inj 2
theorem php_3_3_inj : isInj (fun i : Fin 3 => i) := php_id_inj 3
theorem php_4_4_inj : isInj (fun i : Fin 4 => i) := php_id_inj 4
theorem php_gap_pos_1 : 1 < 2 := by decide
theorem php_gap_pos_3 : 3 < 4 := by decide

def phpStratum : VerifiedStratum where
  name := "PigeonholeStrictGap"
  α := Nat
  op := fun n => n + 1
  inv := fun n => n < n + 1 ∧ 1 ≤ n
  preserves := fun _ hn => ⟨by omega, by omega⟩
  negWitness := 0
  negBreaks := by decide

end MinedFam129
