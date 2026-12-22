import TaintedHelper

namespace CrossModWrapper

theorem wrapped_fact : 42436 = 206 * 206 :=
  TaintedHelper.exported_fact

end CrossModWrapper
