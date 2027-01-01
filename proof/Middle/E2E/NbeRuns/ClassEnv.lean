import Middle.E2E.NbeRuns.Cl0
import Middle.E2E.FoldParts
namespace KleeneReal.Nbe
/-- The literals are those of the declarations of the model. -/
theorem cl_prog : nfP = cl.tl0 := by kernel_rfl
theorem cl.lit : Middle.Prim.LitAt nfP cl.at0 := Middle.E2E.EnvSteps.litAt_eq cl_prog cl.h0
end KleeneReal.Nbe
