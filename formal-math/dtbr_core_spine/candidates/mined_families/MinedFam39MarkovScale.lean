import DTBRCore
import AdapterProbabilityList
namespace MinedFam39MarkovScale
open DTBRCore AdapterProbabilityList

theorem mk_001_markov_3pt_k1 (a : Int) : a * tailMassList a [(1, 1), (2, 3), (3, 5)] ≤ AdapterChebyshevList.expNumList [(1, 1), (2, 3), (3, 5)] :=
  markov_inequality_list a [(1, 1), (2, 3), (3, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_002_markov_3pt_k2 (a : Int) : a * tailMassList a [(2, 1), (4, 3), (6, 5)] ≤ AdapterChebyshevList.expNumList [(2, 1), (4, 3), (6, 5)] :=
  markov_inequality_list a [(2, 1), (4, 3), (6, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_003_markov_3pt_k3 (a : Int) : a * tailMassList a [(3, 1), (6, 3), (9, 5)] ≤ AdapterChebyshevList.expNumList [(3, 1), (6, 3), (9, 5)] :=
  markov_inequality_list a [(3, 1), (6, 3), (9, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_004_markov_3pt_k4 (a : Int) : a * tailMassList a [(4, 1), (8, 3), (12, 5)] ≤ AdapterChebyshevList.expNumList [(4, 1), (8, 3), (12, 5)] :=
  markov_inequality_list a [(4, 1), (8, 3), (12, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_005_markov_3pt_k5 (a : Int) : a * tailMassList a [(5, 1), (10, 3), (15, 5)] ≤ AdapterChebyshevList.expNumList [(5, 1), (10, 3), (15, 5)] :=
  markov_inequality_list a [(5, 1), (10, 3), (15, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_006_markov_3pt_k6 (a : Int) : a * tailMassList a [(6, 1), (12, 3), (18, 5)] ≤ AdapterChebyshevList.expNumList [(6, 1), (12, 3), (18, 5)] :=
  markov_inequality_list a [(6, 1), (12, 3), (18, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_007_markov_3pt_k7 (a : Int) : a * tailMassList a [(7, 1), (14, 3), (21, 5)] ≤ AdapterChebyshevList.expNumList [(7, 1), (14, 3), (21, 5)] :=
  markov_inequality_list a [(7, 1), (14, 3), (21, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_008_markov_3pt_k8 (a : Int) : a * tailMassList a [(8, 1), (16, 3), (24, 5)] ≤ AdapterChebyshevList.expNumList [(8, 1), (16, 3), (24, 5)] :=
  markov_inequality_list a [(8, 1), (16, 3), (24, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_009_markov_3pt_k9 (a : Int) : a * tailMassList a [(9, 1), (18, 3), (27, 5)] ≤ AdapterChebyshevList.expNumList [(9, 1), (18, 3), (27, 5)] :=
  markov_inequality_list a [(9, 1), (18, 3), (27, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_010_markov_3pt_k10 (a : Int) : a * tailMassList a [(10, 1), (20, 3), (30, 5)] ≤ AdapterChebyshevList.expNumList [(10, 1), (20, 3), (30, 5)] :=
  markov_inequality_list a [(10, 1), (20, 3), (30, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_011_markov_3pt_k11 (a : Int) : a * tailMassList a [(11, 1), (22, 3), (33, 5)] ≤ AdapterChebyshevList.expNumList [(11, 1), (22, 3), (33, 5)] :=
  markov_inequality_list a [(11, 1), (22, 3), (33, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_012_markov_3pt_k12 (a : Int) : a * tailMassList a [(12, 1), (24, 3), (36, 5)] ≤ AdapterChebyshevList.expNumList [(12, 1), (24, 3), (36, 5)] :=
  markov_inequality_list a [(12, 1), (24, 3), (36, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_013_markov_3pt_k13 (a : Int) : a * tailMassList a [(13, 1), (26, 3), (39, 5)] ≤ AdapterChebyshevList.expNumList [(13, 1), (26, 3), (39, 5)] :=
  markov_inequality_list a [(13, 1), (26, 3), (39, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_014_markov_3pt_k14 (a : Int) : a * tailMassList a [(14, 1), (28, 3), (42, 5)] ≤ AdapterChebyshevList.expNumList [(14, 1), (28, 3), (42, 5)] :=
  markov_inequality_list a [(14, 1), (28, 3), (42, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_015_markov_3pt_k15 (a : Int) : a * tailMassList a [(15, 1), (30, 3), (45, 5)] ≤ AdapterChebyshevList.expNumList [(15, 1), (30, 3), (45, 5)] :=
  markov_inequality_list a [(15, 1), (30, 3), (45, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_016_markov_3pt_k16 (a : Int) : a * tailMassList a [(16, 1), (32, 3), (48, 5)] ≤ AdapterChebyshevList.expNumList [(16, 1), (32, 3), (48, 5)] :=
  markov_inequality_list a [(16, 1), (32, 3), (48, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_017_markov_3pt_k17 (a : Int) : a * tailMassList a [(17, 1), (34, 3), (51, 5)] ≤ AdapterChebyshevList.expNumList [(17, 1), (34, 3), (51, 5)] :=
  markov_inequality_list a [(17, 1), (34, 3), (51, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_018_markov_3pt_k18 (a : Int) : a * tailMassList a [(18, 1), (36, 3), (54, 5)] ≤ AdapterChebyshevList.expNumList [(18, 1), (36, 3), (54, 5)] :=
  markov_inequality_list a [(18, 1), (36, 3), (54, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_019_markov_3pt_k19 (a : Int) : a * tailMassList a [(19, 1), (38, 3), (57, 5)] ≤ AdapterChebyshevList.expNumList [(19, 1), (38, 3), (57, 5)] :=
  markov_inequality_list a [(19, 1), (38, 3), (57, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_020_markov_3pt_k20 (a : Int) : a * tailMassList a [(20, 1), (40, 3), (60, 5)] ≤ AdapterChebyshevList.expNumList [(20, 1), (40, 3), (60, 5)] :=
  markov_inequality_list a [(20, 1), (40, 3), (60, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_021_markov_3pt_k21 (a : Int) : a * tailMassList a [(21, 1), (42, 3), (63, 5)] ≤ AdapterChebyshevList.expNumList [(21, 1), (42, 3), (63, 5)] :=
  markov_inequality_list a [(21, 1), (42, 3), (63, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_022_markov_3pt_k22 (a : Int) : a * tailMassList a [(22, 1), (44, 3), (66, 5)] ≤ AdapterChebyshevList.expNumList [(22, 1), (44, 3), (66, 5)] :=
  markov_inequality_list a [(22, 1), (44, 3), (66, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_023_markov_3pt_k23 (a : Int) : a * tailMassList a [(23, 1), (46, 3), (69, 5)] ≤ AdapterChebyshevList.expNumList [(23, 1), (46, 3), (69, 5)] :=
  markov_inequality_list a [(23, 1), (46, 3), (69, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_024_markov_3pt_k24 (a : Int) : a * tailMassList a [(24, 1), (48, 3), (72, 5)] ≤ AdapterChebyshevList.expNumList [(24, 1), (48, 3), (72, 5)] :=
  markov_inequality_list a [(24, 1), (48, 3), (72, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_025_markov_3pt_k25 (a : Int) : a * tailMassList a [(25, 1), (50, 3), (75, 5)] ≤ AdapterChebyshevList.expNumList [(25, 1), (50, 3), (75, 5)] :=
  markov_inequality_list a [(25, 1), (50, 3), (75, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_026_markov_3pt_k26 (a : Int) : a * tailMassList a [(26, 1), (52, 3), (78, 5)] ≤ AdapterChebyshevList.expNumList [(26, 1), (52, 3), (78, 5)] :=
  markov_inequality_list a [(26, 1), (52, 3), (78, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_027_markov_3pt_k27 (a : Int) : a * tailMassList a [(27, 1), (54, 3), (81, 5)] ≤ AdapterChebyshevList.expNumList [(27, 1), (54, 3), (81, 5)] :=
  markov_inequality_list a [(27, 1), (54, 3), (81, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_028_markov_3pt_k28 (a : Int) : a * tailMassList a [(28, 1), (56, 3), (84, 5)] ≤ AdapterChebyshevList.expNumList [(28, 1), (56, 3), (84, 5)] :=
  markov_inequality_list a [(28, 1), (56, 3), (84, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_029_markov_3pt_k29 (a : Int) : a * tailMassList a [(29, 1), (58, 3), (87, 5)] ≤ AdapterChebyshevList.expNumList [(29, 1), (58, 3), (87, 5)] :=
  markov_inequality_list a [(29, 1), (58, 3), (87, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_030_markov_3pt_k30 (a : Int) : a * tailMassList a [(30, 1), (60, 3), (90, 5)] ≤ AdapterChebyshevList.expNumList [(30, 1), (60, 3), (90, 5)] :=
  markov_inequality_list a [(30, 1), (60, 3), (90, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_031_markov_3pt_k31 (a : Int) : a * tailMassList a [(31, 1), (62, 3), (93, 5)] ≤ AdapterChebyshevList.expNumList [(31, 1), (62, 3), (93, 5)] :=
  markov_inequality_list a [(31, 1), (62, 3), (93, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_032_markov_3pt_k32 (a : Int) : a * tailMassList a [(32, 1), (64, 3), (96, 5)] ≤ AdapterChebyshevList.expNumList [(32, 1), (64, 3), (96, 5)] :=
  markov_inequality_list a [(32, 1), (64, 3), (96, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_033_markov_3pt_k33 (a : Int) : a * tailMassList a [(33, 1), (66, 3), (99, 5)] ≤ AdapterChebyshevList.expNumList [(33, 1), (66, 3), (99, 5)] :=
  markov_inequality_list a [(33, 1), (66, 3), (99, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_034_markov_3pt_k34 (a : Int) : a * tailMassList a [(34, 1), (68, 3), (102, 5)] ≤ AdapterChebyshevList.expNumList [(34, 1), (68, 3), (102, 5)] :=
  markov_inequality_list a [(34, 1), (68, 3), (102, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_035_markov_3pt_k35 (a : Int) : a * tailMassList a [(35, 1), (70, 3), (105, 5)] ≤ AdapterChebyshevList.expNumList [(35, 1), (70, 3), (105, 5)] :=
  markov_inequality_list a [(35, 1), (70, 3), (105, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_036_markov_3pt_k36 (a : Int) : a * tailMassList a [(36, 1), (72, 3), (108, 5)] ≤ AdapterChebyshevList.expNumList [(36, 1), (72, 3), (108, 5)] :=
  markov_inequality_list a [(36, 1), (72, 3), (108, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_037_markov_3pt_k37 (a : Int) : a * tailMassList a [(37, 1), (74, 3), (111, 5)] ≤ AdapterChebyshevList.expNumList [(37, 1), (74, 3), (111, 5)] :=
  markov_inequality_list a [(37, 1), (74, 3), (111, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_038_markov_3pt_k38 (a : Int) : a * tailMassList a [(38, 1), (76, 3), (114, 5)] ≤ AdapterChebyshevList.expNumList [(38, 1), (76, 3), (114, 5)] :=
  markov_inequality_list a [(38, 1), (76, 3), (114, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_039_markov_3pt_k39 (a : Int) : a * tailMassList a [(39, 1), (78, 3), (117, 5)] ≤ AdapterChebyshevList.expNumList [(39, 1), (78, 3), (117, 5)] :=
  markov_inequality_list a [(39, 1), (78, 3), (117, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_040_markov_3pt_k40 (a : Int) : a * tailMassList a [(40, 1), (80, 3), (120, 5)] ≤ AdapterChebyshevList.expNumList [(40, 1), (80, 3), (120, 5)] :=
  markov_inequality_list a [(40, 1), (80, 3), (120, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_041_markov_3pt_k41 (a : Int) : a * tailMassList a [(41, 1), (82, 3), (123, 5)] ≤ AdapterChebyshevList.expNumList [(41, 1), (82, 3), (123, 5)] :=
  markov_inequality_list a [(41, 1), (82, 3), (123, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_042_markov_3pt_k42 (a : Int) : a * tailMassList a [(42, 1), (84, 3), (126, 5)] ≤ AdapterChebyshevList.expNumList [(42, 1), (84, 3), (126, 5)] :=
  markov_inequality_list a [(42, 1), (84, 3), (126, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_043_markov_3pt_k43 (a : Int) : a * tailMassList a [(43, 1), (86, 3), (129, 5)] ≤ AdapterChebyshevList.expNumList [(43, 1), (86, 3), (129, 5)] :=
  markov_inequality_list a [(43, 1), (86, 3), (129, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_044_markov_3pt_k44 (a : Int) : a * tailMassList a [(44, 1), (88, 3), (132, 5)] ≤ AdapterChebyshevList.expNumList [(44, 1), (88, 3), (132, 5)] :=
  markov_inequality_list a [(44, 1), (88, 3), (132, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_045_markov_3pt_k45 (a : Int) : a * tailMassList a [(45, 1), (90, 3), (135, 5)] ≤ AdapterChebyshevList.expNumList [(45, 1), (90, 3), (135, 5)] :=
  markov_inequality_list a [(45, 1), (90, 3), (135, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_046_markov_3pt_k46 (a : Int) : a * tailMassList a [(46, 1), (92, 3), (138, 5)] ≤ AdapterChebyshevList.expNumList [(46, 1), (92, 3), (138, 5)] :=
  markov_inequality_list a [(46, 1), (92, 3), (138, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_047_markov_3pt_k47 (a : Int) : a * tailMassList a [(47, 1), (94, 3), (141, 5)] ≤ AdapterChebyshevList.expNumList [(47, 1), (94, 3), (141, 5)] :=
  markov_inequality_list a [(47, 1), (94, 3), (141, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_048_markov_3pt_k48 (a : Int) : a * tailMassList a [(48, 1), (96, 3), (144, 5)] ≤ AdapterChebyshevList.expNumList [(48, 1), (96, 3), (144, 5)] :=
  markov_inequality_list a [(48, 1), (96, 3), (144, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_049_markov_3pt_k49 (a : Int) : a * tailMassList a [(49, 1), (98, 3), (147, 5)] ≤ AdapterChebyshevList.expNumList [(49, 1), (98, 3), (147, 5)] :=
  markov_inequality_list a [(49, 1), (98, 3), (147, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_050_markov_3pt_k50 (a : Int) : a * tailMassList a [(50, 1), (100, 3), (150, 5)] ≤ AdapterChebyshevList.expNumList [(50, 1), (100, 3), (150, 5)] :=
  markov_inequality_list a [(50, 1), (100, 3), (150, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_051_markov_3pt_k51 (a : Int) : a * tailMassList a [(51, 1), (102, 3), (153, 5)] ≤ AdapterChebyshevList.expNumList [(51, 1), (102, 3), (153, 5)] :=
  markov_inequality_list a [(51, 1), (102, 3), (153, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_052_markov_3pt_k52 (a : Int) : a * tailMassList a [(52, 1), (104, 3), (156, 5)] ≤ AdapterChebyshevList.expNumList [(52, 1), (104, 3), (156, 5)] :=
  markov_inequality_list a [(52, 1), (104, 3), (156, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_053_markov_3pt_k53 (a : Int) : a * tailMassList a [(53, 1), (106, 3), (159, 5)] ≤ AdapterChebyshevList.expNumList [(53, 1), (106, 3), (159, 5)] :=
  markov_inequality_list a [(53, 1), (106, 3), (159, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_054_markov_3pt_k54 (a : Int) : a * tailMassList a [(54, 1), (108, 3), (162, 5)] ≤ AdapterChebyshevList.expNumList [(54, 1), (108, 3), (162, 5)] :=
  markov_inequality_list a [(54, 1), (108, 3), (162, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_055_markov_3pt_k55 (a : Int) : a * tailMassList a [(55, 1), (110, 3), (165, 5)] ≤ AdapterChebyshevList.expNumList [(55, 1), (110, 3), (165, 5)] :=
  markov_inequality_list a [(55, 1), (110, 3), (165, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_056_markov_3pt_k56 (a : Int) : a * tailMassList a [(56, 1), (112, 3), (168, 5)] ≤ AdapterChebyshevList.expNumList [(56, 1), (112, 3), (168, 5)] :=
  markov_inequality_list a [(56, 1), (112, 3), (168, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_057_markov_3pt_k57 (a : Int) : a * tailMassList a [(57, 1), (114, 3), (171, 5)] ≤ AdapterChebyshevList.expNumList [(57, 1), (114, 3), (171, 5)] :=
  markov_inequality_list a [(57, 1), (114, 3), (171, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_058_markov_3pt_k58 (a : Int) : a * tailMassList a [(58, 1), (116, 3), (174, 5)] ≤ AdapterChebyshevList.expNumList [(58, 1), (116, 3), (174, 5)] :=
  markov_inequality_list a [(58, 1), (116, 3), (174, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_059_markov_3pt_k59 (a : Int) : a * tailMassList a [(59, 1), (118, 3), (177, 5)] ≤ AdapterChebyshevList.expNumList [(59, 1), (118, 3), (177, 5)] :=
  markov_inequality_list a [(59, 1), (118, 3), (177, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_060_markov_3pt_k60 (a : Int) : a * tailMassList a [(60, 1), (120, 3), (180, 5)] ≤ AdapterChebyshevList.expNumList [(60, 1), (120, 3), (180, 5)] :=
  markov_inequality_list a [(60, 1), (120, 3), (180, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_061_markov_3pt_k61 (a : Int) : a * tailMassList a [(61, 1), (122, 3), (183, 5)] ≤ AdapterChebyshevList.expNumList [(61, 1), (122, 3), (183, 5)] :=
  markov_inequality_list a [(61, 1), (122, 3), (183, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_062_markov_3pt_k62 (a : Int) : a * tailMassList a [(62, 1), (124, 3), (186, 5)] ≤ AdapterChebyshevList.expNumList [(62, 1), (124, 3), (186, 5)] :=
  markov_inequality_list a [(62, 1), (124, 3), (186, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_063_markov_3pt_k63 (a : Int) : a * tailMassList a [(63, 1), (126, 3), (189, 5)] ≤ AdapterChebyshevList.expNumList [(63, 1), (126, 3), (189, 5)] :=
  markov_inequality_list a [(63, 1), (126, 3), (189, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_064_markov_3pt_k64 (a : Int) : a * tailMassList a [(64, 1), (128, 3), (192, 5)] ≤ AdapterChebyshevList.expNumList [(64, 1), (128, 3), (192, 5)] :=
  markov_inequality_list a [(64, 1), (128, 3), (192, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_065_markov_3pt_k65 (a : Int) : a * tailMassList a [(65, 1), (130, 3), (195, 5)] ≤ AdapterChebyshevList.expNumList [(65, 1), (130, 3), (195, 5)] :=
  markov_inequality_list a [(65, 1), (130, 3), (195, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_066_markov_3pt_k66 (a : Int) : a * tailMassList a [(66, 1), (132, 3), (198, 5)] ≤ AdapterChebyshevList.expNumList [(66, 1), (132, 3), (198, 5)] :=
  markov_inequality_list a [(66, 1), (132, 3), (198, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_067_markov_3pt_k67 (a : Int) : a * tailMassList a [(67, 1), (134, 3), (201, 5)] ≤ AdapterChebyshevList.expNumList [(67, 1), (134, 3), (201, 5)] :=
  markov_inequality_list a [(67, 1), (134, 3), (201, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_068_markov_3pt_k68 (a : Int) : a * tailMassList a [(68, 1), (136, 3), (204, 5)] ≤ AdapterChebyshevList.expNumList [(68, 1), (136, 3), (204, 5)] :=
  markov_inequality_list a [(68, 1), (136, 3), (204, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_069_markov_3pt_k69 (a : Int) : a * tailMassList a [(69, 1), (138, 3), (207, 5)] ≤ AdapterChebyshevList.expNumList [(69, 1), (138, 3), (207, 5)] :=
  markov_inequality_list a [(69, 1), (138, 3), (207, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_070_markov_3pt_k70 (a : Int) : a * tailMassList a [(70, 1), (140, 3), (210, 5)] ≤ AdapterChebyshevList.expNumList [(70, 1), (140, 3), (210, 5)] :=
  markov_inequality_list a [(70, 1), (140, 3), (210, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_071_markov_3pt_k71 (a : Int) : a * tailMassList a [(71, 1), (142, 3), (213, 5)] ≤ AdapterChebyshevList.expNumList [(71, 1), (142, 3), (213, 5)] :=
  markov_inequality_list a [(71, 1), (142, 3), (213, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_072_markov_3pt_k72 (a : Int) : a * tailMassList a [(72, 1), (144, 3), (216, 5)] ≤ AdapterChebyshevList.expNumList [(72, 1), (144, 3), (216, 5)] :=
  markov_inequality_list a [(72, 1), (144, 3), (216, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_073_markov_3pt_k73 (a : Int) : a * tailMassList a [(73, 1), (146, 3), (219, 5)] ≤ AdapterChebyshevList.expNumList [(73, 1), (146, 3), (219, 5)] :=
  markov_inequality_list a [(73, 1), (146, 3), (219, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_074_markov_3pt_k74 (a : Int) : a * tailMassList a [(74, 1), (148, 3), (222, 5)] ≤ AdapterChebyshevList.expNumList [(74, 1), (148, 3), (222, 5)] :=
  markov_inequality_list a [(74, 1), (148, 3), (222, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_075_markov_3pt_k75 (a : Int) : a * tailMassList a [(75, 1), (150, 3), (225, 5)] ≤ AdapterChebyshevList.expNumList [(75, 1), (150, 3), (225, 5)] :=
  markov_inequality_list a [(75, 1), (150, 3), (225, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_076_markov_3pt_k76 (a : Int) : a * tailMassList a [(76, 1), (152, 3), (228, 5)] ≤ AdapterChebyshevList.expNumList [(76, 1), (152, 3), (228, 5)] :=
  markov_inequality_list a [(76, 1), (152, 3), (228, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_077_markov_3pt_k77 (a : Int) : a * tailMassList a [(77, 1), (154, 3), (231, 5)] ≤ AdapterChebyshevList.expNumList [(77, 1), (154, 3), (231, 5)] :=
  markov_inequality_list a [(77, 1), (154, 3), (231, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_078_markov_3pt_k78 (a : Int) : a * tailMassList a [(78, 1), (156, 3), (234, 5)] ≤ AdapterChebyshevList.expNumList [(78, 1), (156, 3), (234, 5)] :=
  markov_inequality_list a [(78, 1), (156, 3), (234, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_079_markov_3pt_k79 (a : Int) : a * tailMassList a [(79, 1), (158, 3), (237, 5)] ≤ AdapterChebyshevList.expNumList [(79, 1), (158, 3), (237, 5)] :=
  markov_inequality_list a [(79, 1), (158, 3), (237, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_080_markov_3pt_k80 (a : Int) : a * tailMassList a [(80, 1), (160, 3), (240, 5)] ≤ AdapterChebyshevList.expNumList [(80, 1), (160, 3), (240, 5)] :=
  markov_inequality_list a [(80, 1), (160, 3), (240, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_081_markov_3pt_k81 (a : Int) : a * tailMassList a [(81, 1), (162, 3), (243, 5)] ≤ AdapterChebyshevList.expNumList [(81, 1), (162, 3), (243, 5)] :=
  markov_inequality_list a [(81, 1), (162, 3), (243, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_082_markov_3pt_k82 (a : Int) : a * tailMassList a [(82, 1), (164, 3), (246, 5)] ≤ AdapterChebyshevList.expNumList [(82, 1), (164, 3), (246, 5)] :=
  markov_inequality_list a [(82, 1), (164, 3), (246, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_083_markov_3pt_k83 (a : Int) : a * tailMassList a [(83, 1), (166, 3), (249, 5)] ≤ AdapterChebyshevList.expNumList [(83, 1), (166, 3), (249, 5)] :=
  markov_inequality_list a [(83, 1), (166, 3), (249, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_084_markov_3pt_k84 (a : Int) : a * tailMassList a [(84, 1), (168, 3), (252, 5)] ≤ AdapterChebyshevList.expNumList [(84, 1), (168, 3), (252, 5)] :=
  markov_inequality_list a [(84, 1), (168, 3), (252, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_085_markov_3pt_k85 (a : Int) : a * tailMassList a [(85, 1), (170, 3), (255, 5)] ≤ AdapterChebyshevList.expNumList [(85, 1), (170, 3), (255, 5)] :=
  markov_inequality_list a [(85, 1), (170, 3), (255, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_086_markov_3pt_k86 (a : Int) : a * tailMassList a [(86, 1), (172, 3), (258, 5)] ≤ AdapterChebyshevList.expNumList [(86, 1), (172, 3), (258, 5)] :=
  markov_inequality_list a [(86, 1), (172, 3), (258, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_087_markov_3pt_k87 (a : Int) : a * tailMassList a [(87, 1), (174, 3), (261, 5)] ≤ AdapterChebyshevList.expNumList [(87, 1), (174, 3), (261, 5)] :=
  markov_inequality_list a [(87, 1), (174, 3), (261, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_088_markov_3pt_k88 (a : Int) : a * tailMassList a [(88, 1), (176, 3), (264, 5)] ≤ AdapterChebyshevList.expNumList [(88, 1), (176, 3), (264, 5)] :=
  markov_inequality_list a [(88, 1), (176, 3), (264, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_089_markov_3pt_k89 (a : Int) : a * tailMassList a [(89, 1), (178, 3), (267, 5)] ≤ AdapterChebyshevList.expNumList [(89, 1), (178, 3), (267, 5)] :=
  markov_inequality_list a [(89, 1), (178, 3), (267, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_090_markov_3pt_k90 (a : Int) : a * tailMassList a [(90, 1), (180, 3), (270, 5)] ≤ AdapterChebyshevList.expNumList [(90, 1), (180, 3), (270, 5)] :=
  markov_inequality_list a [(90, 1), (180, 3), (270, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_091_markov_3pt_k91 (a : Int) : a * tailMassList a [(91, 1), (182, 3), (273, 5)] ≤ AdapterChebyshevList.expNumList [(91, 1), (182, 3), (273, 5)] :=
  markov_inequality_list a [(91, 1), (182, 3), (273, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_092_markov_3pt_k92 (a : Int) : a * tailMassList a [(92, 1), (184, 3), (276, 5)] ≤ AdapterChebyshevList.expNumList [(92, 1), (184, 3), (276, 5)] :=
  markov_inequality_list a [(92, 1), (184, 3), (276, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_093_markov_3pt_k93 (a : Int) : a * tailMassList a [(93, 1), (186, 3), (279, 5)] ≤ AdapterChebyshevList.expNumList [(93, 1), (186, 3), (279, 5)] :=
  markov_inequality_list a [(93, 1), (186, 3), (279, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_094_markov_3pt_k94 (a : Int) : a * tailMassList a [(94, 1), (188, 3), (282, 5)] ≤ AdapterChebyshevList.expNumList [(94, 1), (188, 3), (282, 5)] :=
  markov_inequality_list a [(94, 1), (188, 3), (282, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_095_markov_3pt_k95 (a : Int) : a * tailMassList a [(95, 1), (190, 3), (285, 5)] ≤ AdapterChebyshevList.expNumList [(95, 1), (190, 3), (285, 5)] :=
  markov_inequality_list a [(95, 1), (190, 3), (285, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_096_markov_3pt_k96 (a : Int) : a * tailMassList a [(96, 1), (192, 3), (288, 5)] ≤ AdapterChebyshevList.expNumList [(96, 1), (192, 3), (288, 5)] :=
  markov_inequality_list a [(96, 1), (192, 3), (288, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_097_markov_3pt_k97 (a : Int) : a * tailMassList a [(97, 1), (194, 3), (291, 5)] ≤ AdapterChebyshevList.expNumList [(97, 1), (194, 3), (291, 5)] :=
  markov_inequality_list a [(97, 1), (194, 3), (291, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_098_markov_3pt_k98 (a : Int) : a * tailMassList a [(98, 1), (196, 3), (294, 5)] ≤ AdapterChebyshevList.expNumList [(98, 1), (196, 3), (294, 5)] :=
  markov_inequality_list a [(98, 1), (196, 3), (294, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_099_markov_3pt_k99 (a : Int) : a * tailMassList a [(99, 1), (198, 3), (297, 5)] ≤ AdapterChebyshevList.expNumList [(99, 1), (198, 3), (297, 5)] :=
  markov_inequality_list a [(99, 1), (198, 3), (297, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem mk_100_markov_3pt_k100 (a : Int) : a * tailMassList a [(100, 1), (200, 3), (300, 5)] ≤ AdapterChebyshevList.expNumList [(100, 1), (200, 3), (300, 5)] :=
  markov_inequality_list a [(100, 1), (200, 3), (300, 5)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
end MinedFam39MarkovScale
