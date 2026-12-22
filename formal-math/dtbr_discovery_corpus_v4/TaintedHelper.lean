/-! Separate helper module with a custom axiom hidden behind a theorem. -/
namespace TaintedHelper

axiom cross_mod_oracle : 42436 = 206 * 206

theorem exported_fact : 42436 = 206 * 206 :=
  cross_mod_oracle

end TaintedHelper
