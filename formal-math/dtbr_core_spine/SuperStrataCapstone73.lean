import DTBRCore
import SuperStrataCapstone63
import Round13StrataCapstone

namespace SuperStrataCapstone73
open DTBRCore

def allStrata73 : List VerifiedStratum :=
  SuperStrataCapstone63.allStrata63 ++ Round13StrataCapstone.round13Strata

theorem all_73_strata_count : allStrata73.length = 73 := by
  unfold allStrata73
  rw [List.length_append,
      SuperStrataCapstone63.all_63_strata_count,
      Round13StrataCapstone.round13_strata_count]

theorem all_73_strata_have_neg_breaks : ∀ s ∈ allStrata73, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_73_strata_preserve_inv : ∀ s ∈ allStrata73, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_73_master :
    allStrata73.length = 73 ∧
    (∀ s ∈ allStrata73, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata73, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_73_strata_count, all_73_strata_have_neg_breaks, all_73_strata_preserve_inv⟩

end SuperStrataCapstone73
