/-
  Tampered copy: attempts to prove a false claim (that C is the identity).
  Must fail lean compilation with nonzero exit code.
-/
abbrev M11State := Nat × Bool
def opC (s : M11State) : M11State := (s.1, !s.2)
theorem bad_C_id : opC (0, false) = (0, false) := rfl
