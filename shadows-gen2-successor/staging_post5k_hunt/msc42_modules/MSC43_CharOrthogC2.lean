import DTBRCore
namespace MSC43_CharOrthogC2
def chi (k x : Bool) : Int := if k && x then -1 else 1
theorem c2_char_orthog (x : Bool) :
    chi false x + chi true x = if x == false then 2 else 0 := by
  cases x <;> decide
end MSC43_CharOrthogC2
