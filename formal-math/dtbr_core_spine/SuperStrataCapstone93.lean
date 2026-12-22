import DTBRCore
import SuperStrataCapstone83
import Round15StrataCapstone

namespace SuperStrataCapstone93
open DTBRCore

def allStrata93 : List VerifiedStratum :=
  SuperStrataCapstone83.allStrata83 ++ Round15StrataCapstone.round15Strata

theorem all_93_strata_count : allStrata93.length = 93 := by
  unfold allStrata93
  rw [List.length_append,
      SuperStrataCapstone83.all_83_strata_count,
      Round15StrataCapstone.round15_strata_count]

theorem all_93_strata_have_neg_breaks : ∀ s ∈ allStrata93, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_93_strata_preserve_inv : ∀ s ∈ allStrata93, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_93_master :
    allStrata93.length = 93 ∧
    (∀ s ∈ allStrata93, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata93, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_93_strata_count, all_93_strata_have_neg_breaks, all_93_strata_preserve_inv⟩

end SuperStrataCapstone93
