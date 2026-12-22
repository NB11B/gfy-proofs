import DTBRCore
import SuperStrataCapstone133
import Round20StrataCapstone

namespace SuperStrataCapstone143
open DTBRCore

def allStrata143 : List VerifiedStratum :=
  SuperStrataCapstone133.allStrata133 ++ Round20StrataCapstone.round20Strata

theorem all_143_strata_count : allStrata143.length = 143 := by
  unfold allStrata143
  rw [List.length_append,
      SuperStrataCapstone133.all_133_strata_count,
      Round20StrataCapstone.round20_strata_count]

theorem all_143_strata_have_neg_breaks : ∀ s ∈ allStrata143, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_143_strata_preserve_inv : ∀ s ∈ allStrata143, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_143_master :
    allStrata143.length = 143 ∧
    (∀ s ∈ allStrata143, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata143, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_143_strata_count, all_143_strata_have_neg_breaks, all_143_strata_preserve_inv⟩

end SuperStrataCapstone143
