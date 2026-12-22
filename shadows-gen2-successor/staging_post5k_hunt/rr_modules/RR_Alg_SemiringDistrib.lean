import DTBRCore
namespace RR_Alg_SemiringDistrib

theorem mul_add_left (a b c : Int) : a * (b + c) = a * b + a * c := Int.mul_add a b c

theorem add_mul_right (a b c : Int) : (a + b) * c = a * c + b * c := Int.add_mul a b c

theorem mul_zero_right_int (a : Int) : a * 0 = 0 := Int.mul_zero a

theorem neg_mul_neg_int (a b : Int) : (-a) * (-b) = a * b := Int.neg_mul_neg a b

theorem sq_diff_factor (a b : Int) : (a - b) * (a + b) = a * a - b * b := by
  have h1 : (a - b) * (a + b) = a * a + a * b - (b * a + b * b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have hc : a * b = b * a := Int.mul_comm a b
  rw [h1, hc]; omega

end RR_Alg_SemiringDistrib
