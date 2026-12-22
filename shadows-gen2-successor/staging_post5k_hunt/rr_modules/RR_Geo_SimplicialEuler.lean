import DTBRCore
namespace RR_Geo_SimplicialEuler

def euler (v e f : Int) : Int := v - e + f

theorem euler_subdivide_edge (v e f : Int) :
    euler (v + 1) (e + 1) f = euler v e f := by unfold euler; omega

theorem euler_split_face (v e f : Int) :
    euler v (e + 1) (f + 1) = euler v e f := by unfold euler; omega

theorem euler_tetrahedron : euler 4 6 4 = 2 := by decide

theorem boundary_d2_d1_zero_tetra (a b c d : Int) :
    ((b - a) + (c - b) + (d - c) + (a - d)) = 0 := by omega

end RR_Geo_SimplicialEuler
