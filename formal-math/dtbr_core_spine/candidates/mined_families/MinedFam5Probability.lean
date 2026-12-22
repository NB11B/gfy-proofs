import DTBRCore
import AdapterProbability
import AdapterChebyshev
import AdapterChebyshevList
import AdapterProbabilityList
namespace MinedFam5Probability
open DTBRCore AdapterProbability AdapterChebyshev AdapterChebyshevList AdapterProbabilityList

theorem prob_01_cheb_list_n1 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide)
theorem prob_02_cheb_list_n2 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)
theorem prob_03_cheb_list_n3 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem prob_04_cheb_list_n4 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
theorem prob_05_cheb_list_n5 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_06_cheb_list_n6 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_07_cheb_list_n7 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_08_cheb_list_n8 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_09_cheb_list_n9 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_10_cheb_list_n10 (t : Int) (ht : 0 ≤ t) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤ chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_inequality_list t [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_11_markov_list_n1 (a : Int) :
    let xs : List (Int × Int) := [(0, 1)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> decide)
theorem prob_12_markov_list_n2 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)
theorem prob_13_markov_list_n3 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem prob_14_markov_list_n4 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
theorem prob_15_markov_list_n5 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_16_markov_list_n6 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_17_markov_list_n7 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_18_markov_list_n8 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_19_markov_list_n9 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_20_markov_list_n10 (a : Int) :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
    a * tailMassList a xs ≤ expNumList xs :=
  markov_inequality_list a [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_21_var_nonneg_n2 :
    let xs : List (Int × Int) := [(0, 1), (1, 2)]
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs :=
  variance_nonneg_list [(0, 1), (1, 2)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)
theorem prob_22_var_nonneg_n3 :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3)]
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs :=
  variance_nonneg_list [(0, 1), (1, 2), (2, 3)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem prob_23_var_nonneg_n4 :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4)]
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs :=
  variance_nonneg_list [(0, 1), (1, 2), (2, 3), (3, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
theorem prob_24_var_nonneg_n5 :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs :=
  variance_nonneg_list [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
theorem prob_25_var_nonneg_n6 :
    let xs : List (Int × Int) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs :=
  variance_nonneg_list [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
end MinedFam5Probability
