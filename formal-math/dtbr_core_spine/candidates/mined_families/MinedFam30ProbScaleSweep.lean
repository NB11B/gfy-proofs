import DTBRCore
import AdapterChebyshev
import AdapterChebyshevList
import AdapterProbabilityList
namespace MinedFam30ProbScaleSweep
open DTBRCore AdapterChebyshev AdapterChebyshevList AdapterProbabilityList

theorem ps_001_cheb_3pt_k1 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(1, 1), (2, 2), (3, 3)]) (omegaList [(1, 1), (2, 2), (3, 3)]) [(1, 1), (2, 2), (3, 3)] ≤ chebRhsList (expNumList [(1, 1), (2, 2), (3, 3)]) (omegaList [(1, 1), (2, 2), (3, 3)]) [(1, 1), (2, 2), (3, 3)] :=
  chebyshev_inequality_list t [(1, 1), (2, 2), (3, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_002_cheb_3pt_k2 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(2, 1), (4, 2), (6, 3)]) (omegaList [(2, 1), (4, 2), (6, 3)]) [(2, 1), (4, 2), (6, 3)] ≤ chebRhsList (expNumList [(2, 1), (4, 2), (6, 3)]) (omegaList [(2, 1), (4, 2), (6, 3)]) [(2, 1), (4, 2), (6, 3)] :=
  chebyshev_inequality_list t [(2, 1), (4, 2), (6, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_003_cheb_3pt_k3 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(3, 1), (6, 2), (9, 3)]) (omegaList [(3, 1), (6, 2), (9, 3)]) [(3, 1), (6, 2), (9, 3)] ≤ chebRhsList (expNumList [(3, 1), (6, 2), (9, 3)]) (omegaList [(3, 1), (6, 2), (9, 3)]) [(3, 1), (6, 2), (9, 3)] :=
  chebyshev_inequality_list t [(3, 1), (6, 2), (9, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_004_cheb_3pt_k4 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(4, 1), (8, 2), (12, 3)]) (omegaList [(4, 1), (8, 2), (12, 3)]) [(4, 1), (8, 2), (12, 3)] ≤ chebRhsList (expNumList [(4, 1), (8, 2), (12, 3)]) (omegaList [(4, 1), (8, 2), (12, 3)]) [(4, 1), (8, 2), (12, 3)] :=
  chebyshev_inequality_list t [(4, 1), (8, 2), (12, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_005_cheb_3pt_k5 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(5, 1), (10, 2), (15, 3)]) (omegaList [(5, 1), (10, 2), (15, 3)]) [(5, 1), (10, 2), (15, 3)] ≤ chebRhsList (expNumList [(5, 1), (10, 2), (15, 3)]) (omegaList [(5, 1), (10, 2), (15, 3)]) [(5, 1), (10, 2), (15, 3)] :=
  chebyshev_inequality_list t [(5, 1), (10, 2), (15, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_006_cheb_3pt_k6 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(6, 1), (12, 2), (18, 3)]) (omegaList [(6, 1), (12, 2), (18, 3)]) [(6, 1), (12, 2), (18, 3)] ≤ chebRhsList (expNumList [(6, 1), (12, 2), (18, 3)]) (omegaList [(6, 1), (12, 2), (18, 3)]) [(6, 1), (12, 2), (18, 3)] :=
  chebyshev_inequality_list t [(6, 1), (12, 2), (18, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_007_cheb_3pt_k7 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(7, 1), (14, 2), (21, 3)]) (omegaList [(7, 1), (14, 2), (21, 3)]) [(7, 1), (14, 2), (21, 3)] ≤ chebRhsList (expNumList [(7, 1), (14, 2), (21, 3)]) (omegaList [(7, 1), (14, 2), (21, 3)]) [(7, 1), (14, 2), (21, 3)] :=
  chebyshev_inequality_list t [(7, 1), (14, 2), (21, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_008_cheb_3pt_k8 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(8, 1), (16, 2), (24, 3)]) (omegaList [(8, 1), (16, 2), (24, 3)]) [(8, 1), (16, 2), (24, 3)] ≤ chebRhsList (expNumList [(8, 1), (16, 2), (24, 3)]) (omegaList [(8, 1), (16, 2), (24, 3)]) [(8, 1), (16, 2), (24, 3)] :=
  chebyshev_inequality_list t [(8, 1), (16, 2), (24, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_009_cheb_3pt_k9 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(9, 1), (18, 2), (27, 3)]) (omegaList [(9, 1), (18, 2), (27, 3)]) [(9, 1), (18, 2), (27, 3)] ≤ chebRhsList (expNumList [(9, 1), (18, 2), (27, 3)]) (omegaList [(9, 1), (18, 2), (27, 3)]) [(9, 1), (18, 2), (27, 3)] :=
  chebyshev_inequality_list t [(9, 1), (18, 2), (27, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_010_cheb_3pt_k10 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(10, 1), (20, 2), (30, 3)]) (omegaList [(10, 1), (20, 2), (30, 3)]) [(10, 1), (20, 2), (30, 3)] ≤ chebRhsList (expNumList [(10, 1), (20, 2), (30, 3)]) (omegaList [(10, 1), (20, 2), (30, 3)]) [(10, 1), (20, 2), (30, 3)] :=
  chebyshev_inequality_list t [(10, 1), (20, 2), (30, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_011_cheb_3pt_k11 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(11, 1), (22, 2), (33, 3)]) (omegaList [(11, 1), (22, 2), (33, 3)]) [(11, 1), (22, 2), (33, 3)] ≤ chebRhsList (expNumList [(11, 1), (22, 2), (33, 3)]) (omegaList [(11, 1), (22, 2), (33, 3)]) [(11, 1), (22, 2), (33, 3)] :=
  chebyshev_inequality_list t [(11, 1), (22, 2), (33, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_012_cheb_3pt_k12 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(12, 1), (24, 2), (36, 3)]) (omegaList [(12, 1), (24, 2), (36, 3)]) [(12, 1), (24, 2), (36, 3)] ≤ chebRhsList (expNumList [(12, 1), (24, 2), (36, 3)]) (omegaList [(12, 1), (24, 2), (36, 3)]) [(12, 1), (24, 2), (36, 3)] :=
  chebyshev_inequality_list t [(12, 1), (24, 2), (36, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_013_cheb_3pt_k13 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(13, 1), (26, 2), (39, 3)]) (omegaList [(13, 1), (26, 2), (39, 3)]) [(13, 1), (26, 2), (39, 3)] ≤ chebRhsList (expNumList [(13, 1), (26, 2), (39, 3)]) (omegaList [(13, 1), (26, 2), (39, 3)]) [(13, 1), (26, 2), (39, 3)] :=
  chebyshev_inequality_list t [(13, 1), (26, 2), (39, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_014_cheb_3pt_k14 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(14, 1), (28, 2), (42, 3)]) (omegaList [(14, 1), (28, 2), (42, 3)]) [(14, 1), (28, 2), (42, 3)] ≤ chebRhsList (expNumList [(14, 1), (28, 2), (42, 3)]) (omegaList [(14, 1), (28, 2), (42, 3)]) [(14, 1), (28, 2), (42, 3)] :=
  chebyshev_inequality_list t [(14, 1), (28, 2), (42, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_015_cheb_3pt_k15 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(15, 1), (30, 2), (45, 3)]) (omegaList [(15, 1), (30, 2), (45, 3)]) [(15, 1), (30, 2), (45, 3)] ≤ chebRhsList (expNumList [(15, 1), (30, 2), (45, 3)]) (omegaList [(15, 1), (30, 2), (45, 3)]) [(15, 1), (30, 2), (45, 3)] :=
  chebyshev_inequality_list t [(15, 1), (30, 2), (45, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_016_cheb_3pt_k16 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(16, 1), (32, 2), (48, 3)]) (omegaList [(16, 1), (32, 2), (48, 3)]) [(16, 1), (32, 2), (48, 3)] ≤ chebRhsList (expNumList [(16, 1), (32, 2), (48, 3)]) (omegaList [(16, 1), (32, 2), (48, 3)]) [(16, 1), (32, 2), (48, 3)] :=
  chebyshev_inequality_list t [(16, 1), (32, 2), (48, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_017_cheb_3pt_k17 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(17, 1), (34, 2), (51, 3)]) (omegaList [(17, 1), (34, 2), (51, 3)]) [(17, 1), (34, 2), (51, 3)] ≤ chebRhsList (expNumList [(17, 1), (34, 2), (51, 3)]) (omegaList [(17, 1), (34, 2), (51, 3)]) [(17, 1), (34, 2), (51, 3)] :=
  chebyshev_inequality_list t [(17, 1), (34, 2), (51, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_018_cheb_3pt_k18 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(18, 1), (36, 2), (54, 3)]) (omegaList [(18, 1), (36, 2), (54, 3)]) [(18, 1), (36, 2), (54, 3)] ≤ chebRhsList (expNumList [(18, 1), (36, 2), (54, 3)]) (omegaList [(18, 1), (36, 2), (54, 3)]) [(18, 1), (36, 2), (54, 3)] :=
  chebyshev_inequality_list t [(18, 1), (36, 2), (54, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_019_cheb_3pt_k19 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(19, 1), (38, 2), (57, 3)]) (omegaList [(19, 1), (38, 2), (57, 3)]) [(19, 1), (38, 2), (57, 3)] ≤ chebRhsList (expNumList [(19, 1), (38, 2), (57, 3)]) (omegaList [(19, 1), (38, 2), (57, 3)]) [(19, 1), (38, 2), (57, 3)] :=
  chebyshev_inequality_list t [(19, 1), (38, 2), (57, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_020_cheb_3pt_k20 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(20, 1), (40, 2), (60, 3)]) (omegaList [(20, 1), (40, 2), (60, 3)]) [(20, 1), (40, 2), (60, 3)] ≤ chebRhsList (expNumList [(20, 1), (40, 2), (60, 3)]) (omegaList [(20, 1), (40, 2), (60, 3)]) [(20, 1), (40, 2), (60, 3)] :=
  chebyshev_inequality_list t [(20, 1), (40, 2), (60, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_021_cheb_3pt_k21 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(21, 1), (42, 2), (63, 3)]) (omegaList [(21, 1), (42, 2), (63, 3)]) [(21, 1), (42, 2), (63, 3)] ≤ chebRhsList (expNumList [(21, 1), (42, 2), (63, 3)]) (omegaList [(21, 1), (42, 2), (63, 3)]) [(21, 1), (42, 2), (63, 3)] :=
  chebyshev_inequality_list t [(21, 1), (42, 2), (63, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_022_cheb_3pt_k22 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(22, 1), (44, 2), (66, 3)]) (omegaList [(22, 1), (44, 2), (66, 3)]) [(22, 1), (44, 2), (66, 3)] ≤ chebRhsList (expNumList [(22, 1), (44, 2), (66, 3)]) (omegaList [(22, 1), (44, 2), (66, 3)]) [(22, 1), (44, 2), (66, 3)] :=
  chebyshev_inequality_list t [(22, 1), (44, 2), (66, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_023_cheb_3pt_k23 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(23, 1), (46, 2), (69, 3)]) (omegaList [(23, 1), (46, 2), (69, 3)]) [(23, 1), (46, 2), (69, 3)] ≤ chebRhsList (expNumList [(23, 1), (46, 2), (69, 3)]) (omegaList [(23, 1), (46, 2), (69, 3)]) [(23, 1), (46, 2), (69, 3)] :=
  chebyshev_inequality_list t [(23, 1), (46, 2), (69, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_024_cheb_3pt_k24 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(24, 1), (48, 2), (72, 3)]) (omegaList [(24, 1), (48, 2), (72, 3)]) [(24, 1), (48, 2), (72, 3)] ≤ chebRhsList (expNumList [(24, 1), (48, 2), (72, 3)]) (omegaList [(24, 1), (48, 2), (72, 3)]) [(24, 1), (48, 2), (72, 3)] :=
  chebyshev_inequality_list t [(24, 1), (48, 2), (72, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_025_cheb_3pt_k25 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(25, 1), (50, 2), (75, 3)]) (omegaList [(25, 1), (50, 2), (75, 3)]) [(25, 1), (50, 2), (75, 3)] ≤ chebRhsList (expNumList [(25, 1), (50, 2), (75, 3)]) (omegaList [(25, 1), (50, 2), (75, 3)]) [(25, 1), (50, 2), (75, 3)] :=
  chebyshev_inequality_list t [(25, 1), (50, 2), (75, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_026_cheb_3pt_k26 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(26, 1), (52, 2), (78, 3)]) (omegaList [(26, 1), (52, 2), (78, 3)]) [(26, 1), (52, 2), (78, 3)] ≤ chebRhsList (expNumList [(26, 1), (52, 2), (78, 3)]) (omegaList [(26, 1), (52, 2), (78, 3)]) [(26, 1), (52, 2), (78, 3)] :=
  chebyshev_inequality_list t [(26, 1), (52, 2), (78, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_027_cheb_3pt_k27 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(27, 1), (54, 2), (81, 3)]) (omegaList [(27, 1), (54, 2), (81, 3)]) [(27, 1), (54, 2), (81, 3)] ≤ chebRhsList (expNumList [(27, 1), (54, 2), (81, 3)]) (omegaList [(27, 1), (54, 2), (81, 3)]) [(27, 1), (54, 2), (81, 3)] :=
  chebyshev_inequality_list t [(27, 1), (54, 2), (81, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_028_cheb_3pt_k28 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(28, 1), (56, 2), (84, 3)]) (omegaList [(28, 1), (56, 2), (84, 3)]) [(28, 1), (56, 2), (84, 3)] ≤ chebRhsList (expNumList [(28, 1), (56, 2), (84, 3)]) (omegaList [(28, 1), (56, 2), (84, 3)]) [(28, 1), (56, 2), (84, 3)] :=
  chebyshev_inequality_list t [(28, 1), (56, 2), (84, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_029_cheb_3pt_k29 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(29, 1), (58, 2), (87, 3)]) (omegaList [(29, 1), (58, 2), (87, 3)]) [(29, 1), (58, 2), (87, 3)] ≤ chebRhsList (expNumList [(29, 1), (58, 2), (87, 3)]) (omegaList [(29, 1), (58, 2), (87, 3)]) [(29, 1), (58, 2), (87, 3)] :=
  chebyshev_inequality_list t [(29, 1), (58, 2), (87, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_030_cheb_3pt_k30 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(30, 1), (60, 2), (90, 3)]) (omegaList [(30, 1), (60, 2), (90, 3)]) [(30, 1), (60, 2), (90, 3)] ≤ chebRhsList (expNumList [(30, 1), (60, 2), (90, 3)]) (omegaList [(30, 1), (60, 2), (90, 3)]) [(30, 1), (60, 2), (90, 3)] :=
  chebyshev_inequality_list t [(30, 1), (60, 2), (90, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_031_cheb_3pt_k31 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(31, 1), (62, 2), (93, 3)]) (omegaList [(31, 1), (62, 2), (93, 3)]) [(31, 1), (62, 2), (93, 3)] ≤ chebRhsList (expNumList [(31, 1), (62, 2), (93, 3)]) (omegaList [(31, 1), (62, 2), (93, 3)]) [(31, 1), (62, 2), (93, 3)] :=
  chebyshev_inequality_list t [(31, 1), (62, 2), (93, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_032_cheb_3pt_k32 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(32, 1), (64, 2), (96, 3)]) (omegaList [(32, 1), (64, 2), (96, 3)]) [(32, 1), (64, 2), (96, 3)] ≤ chebRhsList (expNumList [(32, 1), (64, 2), (96, 3)]) (omegaList [(32, 1), (64, 2), (96, 3)]) [(32, 1), (64, 2), (96, 3)] :=
  chebyshev_inequality_list t [(32, 1), (64, 2), (96, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_033_cheb_3pt_k33 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(33, 1), (66, 2), (99, 3)]) (omegaList [(33, 1), (66, 2), (99, 3)]) [(33, 1), (66, 2), (99, 3)] ≤ chebRhsList (expNumList [(33, 1), (66, 2), (99, 3)]) (omegaList [(33, 1), (66, 2), (99, 3)]) [(33, 1), (66, 2), (99, 3)] :=
  chebyshev_inequality_list t [(33, 1), (66, 2), (99, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_034_cheb_3pt_k34 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(34, 1), (68, 2), (102, 3)]) (omegaList [(34, 1), (68, 2), (102, 3)]) [(34, 1), (68, 2), (102, 3)] ≤ chebRhsList (expNumList [(34, 1), (68, 2), (102, 3)]) (omegaList [(34, 1), (68, 2), (102, 3)]) [(34, 1), (68, 2), (102, 3)] :=
  chebyshev_inequality_list t [(34, 1), (68, 2), (102, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_035_cheb_3pt_k35 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(35, 1), (70, 2), (105, 3)]) (omegaList [(35, 1), (70, 2), (105, 3)]) [(35, 1), (70, 2), (105, 3)] ≤ chebRhsList (expNumList [(35, 1), (70, 2), (105, 3)]) (omegaList [(35, 1), (70, 2), (105, 3)]) [(35, 1), (70, 2), (105, 3)] :=
  chebyshev_inequality_list t [(35, 1), (70, 2), (105, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_036_cheb_3pt_k36 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(36, 1), (72, 2), (108, 3)]) (omegaList [(36, 1), (72, 2), (108, 3)]) [(36, 1), (72, 2), (108, 3)] ≤ chebRhsList (expNumList [(36, 1), (72, 2), (108, 3)]) (omegaList [(36, 1), (72, 2), (108, 3)]) [(36, 1), (72, 2), (108, 3)] :=
  chebyshev_inequality_list t [(36, 1), (72, 2), (108, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_037_cheb_3pt_k37 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(37, 1), (74, 2), (111, 3)]) (omegaList [(37, 1), (74, 2), (111, 3)]) [(37, 1), (74, 2), (111, 3)] ≤ chebRhsList (expNumList [(37, 1), (74, 2), (111, 3)]) (omegaList [(37, 1), (74, 2), (111, 3)]) [(37, 1), (74, 2), (111, 3)] :=
  chebyshev_inequality_list t [(37, 1), (74, 2), (111, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_038_cheb_3pt_k38 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(38, 1), (76, 2), (114, 3)]) (omegaList [(38, 1), (76, 2), (114, 3)]) [(38, 1), (76, 2), (114, 3)] ≤ chebRhsList (expNumList [(38, 1), (76, 2), (114, 3)]) (omegaList [(38, 1), (76, 2), (114, 3)]) [(38, 1), (76, 2), (114, 3)] :=
  chebyshev_inequality_list t [(38, 1), (76, 2), (114, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_039_cheb_3pt_k39 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(39, 1), (78, 2), (117, 3)]) (omegaList [(39, 1), (78, 2), (117, 3)]) [(39, 1), (78, 2), (117, 3)] ≤ chebRhsList (expNumList [(39, 1), (78, 2), (117, 3)]) (omegaList [(39, 1), (78, 2), (117, 3)]) [(39, 1), (78, 2), (117, 3)] :=
  chebyshev_inequality_list t [(39, 1), (78, 2), (117, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_040_cheb_3pt_k40 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(40, 1), (80, 2), (120, 3)]) (omegaList [(40, 1), (80, 2), (120, 3)]) [(40, 1), (80, 2), (120, 3)] ≤ chebRhsList (expNumList [(40, 1), (80, 2), (120, 3)]) (omegaList [(40, 1), (80, 2), (120, 3)]) [(40, 1), (80, 2), (120, 3)] :=
  chebyshev_inequality_list t [(40, 1), (80, 2), (120, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_041_cheb_3pt_k41 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(41, 1), (82, 2), (123, 3)]) (omegaList [(41, 1), (82, 2), (123, 3)]) [(41, 1), (82, 2), (123, 3)] ≤ chebRhsList (expNumList [(41, 1), (82, 2), (123, 3)]) (omegaList [(41, 1), (82, 2), (123, 3)]) [(41, 1), (82, 2), (123, 3)] :=
  chebyshev_inequality_list t [(41, 1), (82, 2), (123, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_042_cheb_3pt_k42 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(42, 1), (84, 2), (126, 3)]) (omegaList [(42, 1), (84, 2), (126, 3)]) [(42, 1), (84, 2), (126, 3)] ≤ chebRhsList (expNumList [(42, 1), (84, 2), (126, 3)]) (omegaList [(42, 1), (84, 2), (126, 3)]) [(42, 1), (84, 2), (126, 3)] :=
  chebyshev_inequality_list t [(42, 1), (84, 2), (126, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_043_cheb_3pt_k43 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(43, 1), (86, 2), (129, 3)]) (omegaList [(43, 1), (86, 2), (129, 3)]) [(43, 1), (86, 2), (129, 3)] ≤ chebRhsList (expNumList [(43, 1), (86, 2), (129, 3)]) (omegaList [(43, 1), (86, 2), (129, 3)]) [(43, 1), (86, 2), (129, 3)] :=
  chebyshev_inequality_list t [(43, 1), (86, 2), (129, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_044_cheb_3pt_k44 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(44, 1), (88, 2), (132, 3)]) (omegaList [(44, 1), (88, 2), (132, 3)]) [(44, 1), (88, 2), (132, 3)] ≤ chebRhsList (expNumList [(44, 1), (88, 2), (132, 3)]) (omegaList [(44, 1), (88, 2), (132, 3)]) [(44, 1), (88, 2), (132, 3)] :=
  chebyshev_inequality_list t [(44, 1), (88, 2), (132, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_045_cheb_3pt_k45 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(45, 1), (90, 2), (135, 3)]) (omegaList [(45, 1), (90, 2), (135, 3)]) [(45, 1), (90, 2), (135, 3)] ≤ chebRhsList (expNumList [(45, 1), (90, 2), (135, 3)]) (omegaList [(45, 1), (90, 2), (135, 3)]) [(45, 1), (90, 2), (135, 3)] :=
  chebyshev_inequality_list t [(45, 1), (90, 2), (135, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_046_cheb_3pt_k46 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(46, 1), (92, 2), (138, 3)]) (omegaList [(46, 1), (92, 2), (138, 3)]) [(46, 1), (92, 2), (138, 3)] ≤ chebRhsList (expNumList [(46, 1), (92, 2), (138, 3)]) (omegaList [(46, 1), (92, 2), (138, 3)]) [(46, 1), (92, 2), (138, 3)] :=
  chebyshev_inequality_list t [(46, 1), (92, 2), (138, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_047_cheb_3pt_k47 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(47, 1), (94, 2), (141, 3)]) (omegaList [(47, 1), (94, 2), (141, 3)]) [(47, 1), (94, 2), (141, 3)] ≤ chebRhsList (expNumList [(47, 1), (94, 2), (141, 3)]) (omegaList [(47, 1), (94, 2), (141, 3)]) [(47, 1), (94, 2), (141, 3)] :=
  chebyshev_inequality_list t [(47, 1), (94, 2), (141, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_048_cheb_3pt_k48 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(48, 1), (96, 2), (144, 3)]) (omegaList [(48, 1), (96, 2), (144, 3)]) [(48, 1), (96, 2), (144, 3)] ≤ chebRhsList (expNumList [(48, 1), (96, 2), (144, 3)]) (omegaList [(48, 1), (96, 2), (144, 3)]) [(48, 1), (96, 2), (144, 3)] :=
  chebyshev_inequality_list t [(48, 1), (96, 2), (144, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_049_cheb_3pt_k49 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(49, 1), (98, 2), (147, 3)]) (omegaList [(49, 1), (98, 2), (147, 3)]) [(49, 1), (98, 2), (147, 3)] ≤ chebRhsList (expNumList [(49, 1), (98, 2), (147, 3)]) (omegaList [(49, 1), (98, 2), (147, 3)]) [(49, 1), (98, 2), (147, 3)] :=
  chebyshev_inequality_list t [(49, 1), (98, 2), (147, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_050_cheb_3pt_k50 (t : Int) (ht : 0 ≤ t) :
    sq t * chebTailList t (expNumList [(50, 1), (100, 2), (150, 3)]) (omegaList [(50, 1), (100, 2), (150, 3)]) [(50, 1), (100, 2), (150, 3)] ≤ chebRhsList (expNumList [(50, 1), (100, 2), (150, 3)]) (omegaList [(50, 1), (100, 2), (150, 3)]) [(50, 1), (100, 2), (150, 3)] :=
  chebyshev_inequality_list t [(50, 1), (100, 2), (150, 3)] ht (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_051_var_3pt_k1 : 0 ≤ omegaList [(1, 2), (3, 3), (6, 4)] * expSqNumList [(1, 2), (3, 3), (6, 4)] - expNumList [(1, 2), (3, 3), (6, 4)] * expNumList [(1, 2), (3, 3), (6, 4)] :=
  variance_nonneg_list [(1, 2), (3, 3), (6, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_052_var_3pt_k2 : 0 ≤ omegaList [(2, 2), (4, 3), (7, 4)] * expSqNumList [(2, 2), (4, 3), (7, 4)] - expNumList [(2, 2), (4, 3), (7, 4)] * expNumList [(2, 2), (4, 3), (7, 4)] :=
  variance_nonneg_list [(2, 2), (4, 3), (7, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_053_var_3pt_k3 : 0 ≤ omegaList [(3, 2), (5, 3), (8, 4)] * expSqNumList [(3, 2), (5, 3), (8, 4)] - expNumList [(3, 2), (5, 3), (8, 4)] * expNumList [(3, 2), (5, 3), (8, 4)] :=
  variance_nonneg_list [(3, 2), (5, 3), (8, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_054_var_3pt_k4 : 0 ≤ omegaList [(4, 2), (6, 3), (9, 4)] * expSqNumList [(4, 2), (6, 3), (9, 4)] - expNumList [(4, 2), (6, 3), (9, 4)] * expNumList [(4, 2), (6, 3), (9, 4)] :=
  variance_nonneg_list [(4, 2), (6, 3), (9, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_055_var_3pt_k5 : 0 ≤ omegaList [(5, 2), (7, 3), (10, 4)] * expSqNumList [(5, 2), (7, 3), (10, 4)] - expNumList [(5, 2), (7, 3), (10, 4)] * expNumList [(5, 2), (7, 3), (10, 4)] :=
  variance_nonneg_list [(5, 2), (7, 3), (10, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_056_var_3pt_k6 : 0 ≤ omegaList [(6, 2), (8, 3), (11, 4)] * expSqNumList [(6, 2), (8, 3), (11, 4)] - expNumList [(6, 2), (8, 3), (11, 4)] * expNumList [(6, 2), (8, 3), (11, 4)] :=
  variance_nonneg_list [(6, 2), (8, 3), (11, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_057_var_3pt_k7 : 0 ≤ omegaList [(7, 2), (9, 3), (12, 4)] * expSqNumList [(7, 2), (9, 3), (12, 4)] - expNumList [(7, 2), (9, 3), (12, 4)] * expNumList [(7, 2), (9, 3), (12, 4)] :=
  variance_nonneg_list [(7, 2), (9, 3), (12, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_058_var_3pt_k8 : 0 ≤ omegaList [(8, 2), (10, 3), (13, 4)] * expSqNumList [(8, 2), (10, 3), (13, 4)] - expNumList [(8, 2), (10, 3), (13, 4)] * expNumList [(8, 2), (10, 3), (13, 4)] :=
  variance_nonneg_list [(8, 2), (10, 3), (13, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_059_var_3pt_k9 : 0 ≤ omegaList [(9, 2), (11, 3), (14, 4)] * expSqNumList [(9, 2), (11, 3), (14, 4)] - expNumList [(9, 2), (11, 3), (14, 4)] * expNumList [(9, 2), (11, 3), (14, 4)] :=
  variance_nonneg_list [(9, 2), (11, 3), (14, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_060_var_3pt_k10 : 0 ≤ omegaList [(10, 2), (12, 3), (15, 4)] * expSqNumList [(10, 2), (12, 3), (15, 4)] - expNumList [(10, 2), (12, 3), (15, 4)] * expNumList [(10, 2), (12, 3), (15, 4)] :=
  variance_nonneg_list [(10, 2), (12, 3), (15, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_061_var_3pt_k11 : 0 ≤ omegaList [(11, 2), (13, 3), (16, 4)] * expSqNumList [(11, 2), (13, 3), (16, 4)] - expNumList [(11, 2), (13, 3), (16, 4)] * expNumList [(11, 2), (13, 3), (16, 4)] :=
  variance_nonneg_list [(11, 2), (13, 3), (16, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_062_var_3pt_k12 : 0 ≤ omegaList [(12, 2), (14, 3), (17, 4)] * expSqNumList [(12, 2), (14, 3), (17, 4)] - expNumList [(12, 2), (14, 3), (17, 4)] * expNumList [(12, 2), (14, 3), (17, 4)] :=
  variance_nonneg_list [(12, 2), (14, 3), (17, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_063_var_3pt_k13 : 0 ≤ omegaList [(13, 2), (15, 3), (18, 4)] * expSqNumList [(13, 2), (15, 3), (18, 4)] - expNumList [(13, 2), (15, 3), (18, 4)] * expNumList [(13, 2), (15, 3), (18, 4)] :=
  variance_nonneg_list [(13, 2), (15, 3), (18, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_064_var_3pt_k14 : 0 ≤ omegaList [(14, 2), (16, 3), (19, 4)] * expSqNumList [(14, 2), (16, 3), (19, 4)] - expNumList [(14, 2), (16, 3), (19, 4)] * expNumList [(14, 2), (16, 3), (19, 4)] :=
  variance_nonneg_list [(14, 2), (16, 3), (19, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_065_var_3pt_k15 : 0 ≤ omegaList [(15, 2), (17, 3), (20, 4)] * expSqNumList [(15, 2), (17, 3), (20, 4)] - expNumList [(15, 2), (17, 3), (20, 4)] * expNumList [(15, 2), (17, 3), (20, 4)] :=
  variance_nonneg_list [(15, 2), (17, 3), (20, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_066_var_3pt_k16 : 0 ≤ omegaList [(16, 2), (18, 3), (21, 4)] * expSqNumList [(16, 2), (18, 3), (21, 4)] - expNumList [(16, 2), (18, 3), (21, 4)] * expNumList [(16, 2), (18, 3), (21, 4)] :=
  variance_nonneg_list [(16, 2), (18, 3), (21, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_067_var_3pt_k17 : 0 ≤ omegaList [(17, 2), (19, 3), (22, 4)] * expSqNumList [(17, 2), (19, 3), (22, 4)] - expNumList [(17, 2), (19, 3), (22, 4)] * expNumList [(17, 2), (19, 3), (22, 4)] :=
  variance_nonneg_list [(17, 2), (19, 3), (22, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_068_var_3pt_k18 : 0 ≤ omegaList [(18, 2), (20, 3), (23, 4)] * expSqNumList [(18, 2), (20, 3), (23, 4)] - expNumList [(18, 2), (20, 3), (23, 4)] * expNumList [(18, 2), (20, 3), (23, 4)] :=
  variance_nonneg_list [(18, 2), (20, 3), (23, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_069_var_3pt_k19 : 0 ≤ omegaList [(19, 2), (21, 3), (24, 4)] * expSqNumList [(19, 2), (21, 3), (24, 4)] - expNumList [(19, 2), (21, 3), (24, 4)] * expNumList [(19, 2), (21, 3), (24, 4)] :=
  variance_nonneg_list [(19, 2), (21, 3), (24, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_070_var_3pt_k20 : 0 ≤ omegaList [(20, 2), (22, 3), (25, 4)] * expSqNumList [(20, 2), (22, 3), (25, 4)] - expNumList [(20, 2), (22, 3), (25, 4)] * expNumList [(20, 2), (22, 3), (25, 4)] :=
  variance_nonneg_list [(20, 2), (22, 3), (25, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_071_var_3pt_k21 : 0 ≤ omegaList [(21, 2), (23, 3), (26, 4)] * expSqNumList [(21, 2), (23, 3), (26, 4)] - expNumList [(21, 2), (23, 3), (26, 4)] * expNumList [(21, 2), (23, 3), (26, 4)] :=
  variance_nonneg_list [(21, 2), (23, 3), (26, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_072_var_3pt_k22 : 0 ≤ omegaList [(22, 2), (24, 3), (27, 4)] * expSqNumList [(22, 2), (24, 3), (27, 4)] - expNumList [(22, 2), (24, 3), (27, 4)] * expNumList [(22, 2), (24, 3), (27, 4)] :=
  variance_nonneg_list [(22, 2), (24, 3), (27, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_073_var_3pt_k23 : 0 ≤ omegaList [(23, 2), (25, 3), (28, 4)] * expSqNumList [(23, 2), (25, 3), (28, 4)] - expNumList [(23, 2), (25, 3), (28, 4)] * expNumList [(23, 2), (25, 3), (28, 4)] :=
  variance_nonneg_list [(23, 2), (25, 3), (28, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_074_var_3pt_k24 : 0 ≤ omegaList [(24, 2), (26, 3), (29, 4)] * expSqNumList [(24, 2), (26, 3), (29, 4)] - expNumList [(24, 2), (26, 3), (29, 4)] * expNumList [(24, 2), (26, 3), (29, 4)] :=
  variance_nonneg_list [(24, 2), (26, 3), (29, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_075_var_3pt_k25 : 0 ≤ omegaList [(25, 2), (27, 3), (30, 4)] * expSqNumList [(25, 2), (27, 3), (30, 4)] - expNumList [(25, 2), (27, 3), (30, 4)] * expNumList [(25, 2), (27, 3), (30, 4)] :=
  variance_nonneg_list [(25, 2), (27, 3), (30, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_076_var_3pt_k26 : 0 ≤ omegaList [(26, 2), (28, 3), (31, 4)] * expSqNumList [(26, 2), (28, 3), (31, 4)] - expNumList [(26, 2), (28, 3), (31, 4)] * expNumList [(26, 2), (28, 3), (31, 4)] :=
  variance_nonneg_list [(26, 2), (28, 3), (31, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_077_var_3pt_k27 : 0 ≤ omegaList [(27, 2), (29, 3), (32, 4)] * expSqNumList [(27, 2), (29, 3), (32, 4)] - expNumList [(27, 2), (29, 3), (32, 4)] * expNumList [(27, 2), (29, 3), (32, 4)] :=
  variance_nonneg_list [(27, 2), (29, 3), (32, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_078_var_3pt_k28 : 0 ≤ omegaList [(28, 2), (30, 3), (33, 4)] * expSqNumList [(28, 2), (30, 3), (33, 4)] - expNumList [(28, 2), (30, 3), (33, 4)] * expNumList [(28, 2), (30, 3), (33, 4)] :=
  variance_nonneg_list [(28, 2), (30, 3), (33, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_079_var_3pt_k29 : 0 ≤ omegaList [(29, 2), (31, 3), (34, 4)] * expSqNumList [(29, 2), (31, 3), (34, 4)] - expNumList [(29, 2), (31, 3), (34, 4)] * expNumList [(29, 2), (31, 3), (34, 4)] :=
  variance_nonneg_list [(29, 2), (31, 3), (34, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_080_var_3pt_k30 : 0 ≤ omegaList [(30, 2), (32, 3), (35, 4)] * expSqNumList [(30, 2), (32, 3), (35, 4)] - expNumList [(30, 2), (32, 3), (35, 4)] * expNumList [(30, 2), (32, 3), (35, 4)] :=
  variance_nonneg_list [(30, 2), (32, 3), (35, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_081_var_3pt_k31 : 0 ≤ omegaList [(31, 2), (33, 3), (36, 4)] * expSqNumList [(31, 2), (33, 3), (36, 4)] - expNumList [(31, 2), (33, 3), (36, 4)] * expNumList [(31, 2), (33, 3), (36, 4)] :=
  variance_nonneg_list [(31, 2), (33, 3), (36, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_082_var_3pt_k32 : 0 ≤ omegaList [(32, 2), (34, 3), (37, 4)] * expSqNumList [(32, 2), (34, 3), (37, 4)] - expNumList [(32, 2), (34, 3), (37, 4)] * expNumList [(32, 2), (34, 3), (37, 4)] :=
  variance_nonneg_list [(32, 2), (34, 3), (37, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_083_var_3pt_k33 : 0 ≤ omegaList [(33, 2), (35, 3), (38, 4)] * expSqNumList [(33, 2), (35, 3), (38, 4)] - expNumList [(33, 2), (35, 3), (38, 4)] * expNumList [(33, 2), (35, 3), (38, 4)] :=
  variance_nonneg_list [(33, 2), (35, 3), (38, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_084_var_3pt_k34 : 0 ≤ omegaList [(34, 2), (36, 3), (39, 4)] * expSqNumList [(34, 2), (36, 3), (39, 4)] - expNumList [(34, 2), (36, 3), (39, 4)] * expNumList [(34, 2), (36, 3), (39, 4)] :=
  variance_nonneg_list [(34, 2), (36, 3), (39, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_085_var_3pt_k35 : 0 ≤ omegaList [(35, 2), (37, 3), (40, 4)] * expSqNumList [(35, 2), (37, 3), (40, 4)] - expNumList [(35, 2), (37, 3), (40, 4)] * expNumList [(35, 2), (37, 3), (40, 4)] :=
  variance_nonneg_list [(35, 2), (37, 3), (40, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_086_var_3pt_k36 : 0 ≤ omegaList [(36, 2), (38, 3), (41, 4)] * expSqNumList [(36, 2), (38, 3), (41, 4)] - expNumList [(36, 2), (38, 3), (41, 4)] * expNumList [(36, 2), (38, 3), (41, 4)] :=
  variance_nonneg_list [(36, 2), (38, 3), (41, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_087_var_3pt_k37 : 0 ≤ omegaList [(37, 2), (39, 3), (42, 4)] * expSqNumList [(37, 2), (39, 3), (42, 4)] - expNumList [(37, 2), (39, 3), (42, 4)] * expNumList [(37, 2), (39, 3), (42, 4)] :=
  variance_nonneg_list [(37, 2), (39, 3), (42, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_088_var_3pt_k38 : 0 ≤ omegaList [(38, 2), (40, 3), (43, 4)] * expSqNumList [(38, 2), (40, 3), (43, 4)] - expNumList [(38, 2), (40, 3), (43, 4)] * expNumList [(38, 2), (40, 3), (43, 4)] :=
  variance_nonneg_list [(38, 2), (40, 3), (43, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_089_var_3pt_k39 : 0 ≤ omegaList [(39, 2), (41, 3), (44, 4)] * expSqNumList [(39, 2), (41, 3), (44, 4)] - expNumList [(39, 2), (41, 3), (44, 4)] * expNumList [(39, 2), (41, 3), (44, 4)] :=
  variance_nonneg_list [(39, 2), (41, 3), (44, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_090_var_3pt_k40 : 0 ≤ omegaList [(40, 2), (42, 3), (45, 4)] * expSqNumList [(40, 2), (42, 3), (45, 4)] - expNumList [(40, 2), (42, 3), (45, 4)] * expNumList [(40, 2), (42, 3), (45, 4)] :=
  variance_nonneg_list [(40, 2), (42, 3), (45, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_091_var_3pt_k41 : 0 ≤ omegaList [(41, 2), (43, 3), (46, 4)] * expSqNumList [(41, 2), (43, 3), (46, 4)] - expNumList [(41, 2), (43, 3), (46, 4)] * expNumList [(41, 2), (43, 3), (46, 4)] :=
  variance_nonneg_list [(41, 2), (43, 3), (46, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_092_var_3pt_k42 : 0 ≤ omegaList [(42, 2), (44, 3), (47, 4)] * expSqNumList [(42, 2), (44, 3), (47, 4)] - expNumList [(42, 2), (44, 3), (47, 4)] * expNumList [(42, 2), (44, 3), (47, 4)] :=
  variance_nonneg_list [(42, 2), (44, 3), (47, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_093_var_3pt_k43 : 0 ≤ omegaList [(43, 2), (45, 3), (48, 4)] * expSqNumList [(43, 2), (45, 3), (48, 4)] - expNumList [(43, 2), (45, 3), (48, 4)] * expNumList [(43, 2), (45, 3), (48, 4)] :=
  variance_nonneg_list [(43, 2), (45, 3), (48, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_094_var_3pt_k44 : 0 ≤ omegaList [(44, 2), (46, 3), (49, 4)] * expSqNumList [(44, 2), (46, 3), (49, 4)] - expNumList [(44, 2), (46, 3), (49, 4)] * expNumList [(44, 2), (46, 3), (49, 4)] :=
  variance_nonneg_list [(44, 2), (46, 3), (49, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_095_var_3pt_k45 : 0 ≤ omegaList [(45, 2), (47, 3), (50, 4)] * expSqNumList [(45, 2), (47, 3), (50, 4)] - expNumList [(45, 2), (47, 3), (50, 4)] * expNumList [(45, 2), (47, 3), (50, 4)] :=
  variance_nonneg_list [(45, 2), (47, 3), (50, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_096_var_3pt_k46 : 0 ≤ omegaList [(46, 2), (48, 3), (51, 4)] * expSqNumList [(46, 2), (48, 3), (51, 4)] - expNumList [(46, 2), (48, 3), (51, 4)] * expNumList [(46, 2), (48, 3), (51, 4)] :=
  variance_nonneg_list [(46, 2), (48, 3), (51, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_097_var_3pt_k47 : 0 ≤ omegaList [(47, 2), (49, 3), (52, 4)] * expSqNumList [(47, 2), (49, 3), (52, 4)] - expNumList [(47, 2), (49, 3), (52, 4)] * expNumList [(47, 2), (49, 3), (52, 4)] :=
  variance_nonneg_list [(47, 2), (49, 3), (52, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_098_var_3pt_k48 : 0 ≤ omegaList [(48, 2), (50, 3), (53, 4)] * expSqNumList [(48, 2), (50, 3), (53, 4)] - expNumList [(48, 2), (50, 3), (53, 4)] * expNumList [(48, 2), (50, 3), (53, 4)] :=
  variance_nonneg_list [(48, 2), (50, 3), (53, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_099_var_3pt_k49 : 0 ≤ omegaList [(49, 2), (51, 3), (54, 4)] * expSqNumList [(49, 2), (51, 3), (54, 4)] - expNumList [(49, 2), (51, 3), (54, 4)] * expNumList [(49, 2), (51, 3), (54, 4)] :=
  variance_nonneg_list [(49, 2), (51, 3), (54, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
theorem ps_100_var_3pt_k50 : 0 ≤ omegaList [(50, 2), (52, 3), (55, 4)] * expSqNumList [(50, 2), (52, 3), (55, 4)] - expNumList [(50, 2), (52, 3), (55, 4)] * expNumList [(50, 2), (52, 3), (55, 4)] :=
  variance_nonneg_list [(50, 2), (52, 3), (55, 4)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide)
end MinedFam30ProbScaleSweep
