import DTBRCore
import SuperStrataCapstone53
import Round12StrataCapstone

namespace SuperStrataCapstone63
open DTBRCore

def allStrata63 : List VerifiedStratum :=
  SuperStrataCapstone53.allStrata53 ++ Round12StrataCapstone.round12Strata

theorem all_63_strata_count : allStrata63.length = 63 := by
  unfold allStrata63
  rw [List.length_append,
      SuperStrataCapstone53.all_53_strata_count,
      Round12StrataCapstone.round12_strata_count]

theorem all_63_strata_have_neg_breaks : ∀ s ∈ allStrata63, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_63_strata_preserve_inv : ∀ s ∈ allStrata63, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_63_master :
    allStrata63.length = 63 ∧
    (∀ s ∈ allStrata63, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata63, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_63_strata_count, all_63_strata_have_neg_breaks, all_63_strata_preserve_inv⟩

end SuperStrataCapstone63
