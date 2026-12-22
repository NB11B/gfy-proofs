import DTBRCore
import SeamCombDIMACS
import SeamHomologyProb
import SeamLatticeDFA
import SeamRNSWeightedDAG
import AdapterChebyshevList
import AdapterProbabilityList
namespace MinedFam12CrossSeams
open DTBRCore SeamCombDIMACS SeamHomologyProb SeamLatticeDFA SeamRNSWeightedDAG
open AdapterChebyshev AdapterChebyshevList AdapterProbabilityList

theorem sm_01_comb_dimacs : (¬ ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j) ∧ (∀ M : Nat, 0 % M = 0) := php_3_2_implies_no_collision_free
theorem sm_02_comb_dimacs_sharp : (∃ f : Fin 2 → Fin 2, ∀ i j : Fin 2, f i = f j → i = j) ∧ (¬ ∃ _ : Bool, (false : Bool) = true) := php_seam_sharp_at_eq_card
theorem sm_03_homology_prob_neg : (AdapterHomology.d2 (AdapterHomology.badD3 1) ≠ ⟨0,0,0,0,0,0⟩) ∧ (¬ (1 * AdapterProbability.tailMass 1 ⟨2,0,0,0⟩ ⟨-1,0,0,0⟩ ≤ AdapterProbability.expNum ⟨2,0,0,0⟩ ⟨-1,0,0,0⟩)) := seam_homology_prob_both_neg_controls
theorem sm_04_lattice_dfa_laws : (∀ x : Nat, AdapterLattice.ceilEvenClosure.cl (AdapterLattice.ceilEvenClosure.cl x) = AdapterLattice.ceilEvenClosure.cl x) ∧ (∀ xs ys : List (DTBR4 → DTBR4), ∀ x : DTBR4, foldOps (xs ++ ys) x = foldOps ys (foldOps xs x)) ∧ (∀ q : Bool, ∀ u v : List Bool, AdapterCategoryDFA.dfaRun q (u ++ v) = AdapterCategoryDFA.dfaRun (AdapterCategoryDFA.dfaRun q u) v) := closure_and_dfa_functor_laws
theorem sm_05_lattice_dfa_neg : (¬ (∀ n : Nat, n ≤ n - 1)) ∧ (AdapterCategoryDFA.dfaAccepts [true] = false) := seam_lattice_dfa_both_neg_controls
theorem sm_06_neg_witness : ¬ seamCombDimacsStratum.inv seamCombDimacsStratum.negWitness := seamCombDimacsStratum.negBreaks
theorem sm_07_neg_witness : ¬ seamHomologyProbStratum.inv seamHomologyProbStratum.negWitness := seamHomologyProbStratum.negBreaks
theorem sm_08_neg_witness : ¬ seamLatticeDfaStratum.inv seamLatticeDfaStratum.negWitness := seamLatticeDfaStratum.negBreaks
theorem sm_09_neg_witness : ¬ seamRnsDagStratum.inv seamRnsDagStratum.negWitness := seamRnsDagStratum.negBreaks
theorem sm_10_rns_zero_mod_1 : 0 % 1 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 1
theorem sm_11_rns_zero_mod_2 : 0 % 2 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 2
theorem sm_12_rns_zero_mod_3 : 0 % 3 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 3
theorem sm_13_rns_zero_mod_4 : 0 % 4 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 4
theorem sm_14_rns_zero_mod_5 : 0 % 5 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 5
theorem sm_15_rns_zero_mod_6 : 0 % 6 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 6
theorem sm_16_rns_zero_mod_7 : 0 % 7 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 7
theorem sm_17_rns_zero_mod_8 : 0 % 8 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 8
theorem sm_18_rns_zero_mod_9 : 0 % 9 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 9
theorem sm_19_rns_zero_mod_10 : 0 % 10 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 10
theorem sm_20_rns_zero_mod_11 : 0 % 11 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 11
theorem sm_21_rns_zero_mod_12 : 0 % 12 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 12
theorem sm_22_rns_zero_mod_13 : 0 % 13 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 13
theorem sm_23_rns_zero_mod_14 : 0 % 14 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 14
theorem sm_24_rns_zero_mod_15 : 0 % 15 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 15
theorem sm_25_rns_zero_mod_16 : 0 % 16 = 0 := AdapterRealDIMACS.unsat_zero_mod_all_primes 16
end MinedFam12CrossSeams
