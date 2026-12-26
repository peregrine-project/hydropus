import Middle.RouteRR.RcM.Build
import PureVeirTest.VeirHarness

/-!
# The environment of the built module

`Built.env` is `moduleEnv` of the test harness without its `partial` list of the top-level operations: the
functions of the module by symbol, and the same externals.
-/

open Veir PureVeir.Compiler PureVeir.Proof

namespace Middle.RouteRR.RcM

/-- The module environment of the built module. -/
def Built.env (b : Built) : ModuleEnv b.ctx :=
  { functions := b.functions, externals := PureVeirTest.VeirCheck.externals }

end Middle.RouteRR.RcM
