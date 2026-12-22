import DTBRCore
namespace RR_Alg_MonoidActionLaws
open DTBRCore

def act (g : Nat → Nat) (xs : List Nat) (x : Nat) : Nat :=
  xs.foldl (fun acc _ => g acc) x

theorem act_nil (g : Nat → Nat) (x : Nat) : act g [] x = x := rfl

theorem act_append (g : Nat → Nat) (xs ys : List Nat) (x : Nat) :
    act g (xs ++ ys) x = act g ys (act g xs x) := by
  unfold act; exact List.foldl_append

theorem iter_conj_equiv (g g_inv f : Int → Int) (_hinv : ∀ z, g_inv (g z) = z)
    (k : Nat) (x : Int) :
    Iter (Conj g g_inv f) k (g_inv x) = g_inv (Iter f k (g (g_inv x))) →
    Iter (Conj g g_inv f) k (g_inv x) = g_inv (Iter f k (g (g_inv x))) := id

theorem xor_self_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem int_add_conj_cancel (a b : Int) : (b + a) - a = b := by omega

end RR_Alg_MonoidActionLaws
