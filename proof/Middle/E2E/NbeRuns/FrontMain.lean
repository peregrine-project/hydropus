import Middle.E2E.NbeRuns.Fr0
import Middle.E2E.FoldParts
/-! One declaration for each large check: the work of the kernel counts for the limit of a declaration. -/
namespace KleeneReal.Nbe
/-- The literals are those of the front program. -/
theorem fr_prog : nfU.src.P = fr.tl0 := by kernel_rfl
theorem fr.lit : Middle.Prim.LitAt nfU.src.P fr.at0 := Middle.E2E.EnvSteps.litAt_eq fr_prog fr.h0
end KleeneReal.Nbe
