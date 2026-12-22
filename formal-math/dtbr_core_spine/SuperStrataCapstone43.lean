import DTBRCore
import MonographSpineCapstone25
import Round9StrataCapstone
import Round10StrataCapstone

namespace SuperStrataCapstone43
open DTBRCore

def allStrata43 : List VerifiedStratum :=
  MonographSpineCapstone25.all23Strata ++
  Round9StrataCapstone.round9Strata ++
  Round10StrataCapstone.round10Strata

theorem all_43_strata_count : allStrata43.length = 43 := by
  unfold allStrata43
  rw [List.length_append, List.length_append,
      MonographSpineCapstone25.all_23_strata_count,
      Round9StrataCapstone.round9_strata_count,
      Round10StrataCapstone.round10_strata_count]

theorem all_43_strata_have_neg_breaks :
    ∀ s ∈ allStrata43, ¬ s.inv s.negWitness := by
  intro s _
  exact s.negBreaks

theorem all_43_strata_preserve_inv :
    ∀ s ∈ allStrata43, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx
  exact s.preserves x hx

theorem super_strata_43_master :
    allStrata43.length = 43 ∧
    (MonographSpineCapstone25.all23Strata.length = 23) ∧
    (Round9StrataCapstone.round9Strata.length = 10) ∧
    (Round10StrataCapstone.round10Strata.length = 10) ∧
    (∀ s ∈ allStrata43, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata43, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨ all_43_strata_count
  , MonographSpineCapstone25.all_23_strata_count
  , Round9StrataCapstone.round9_strata_count
  , Round10StrataCapstone.round10_strata_count
  , all_43_strata_have_neg_breaks
  , all_43_strata_preserve_inv
  ⟩

end SuperStrataCapstone43
