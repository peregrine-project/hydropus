import Middle.Inline.Pass.List

/-!
# The optimiser on λpure: the stage

`specHydDs n o ds` runs the default list of passes (`Pass/List.lean`), with `n` rounds of copies for function arguments. `specHydDs_num`, `specHydDs_wcheck`: what the route asks for;
`specHydDs_size`: the bound on the number of declarations. They are the theorems of `Passes.runPasses`, which hold for every list. A result that fails `wcheck` is not taken by the pass that
made it, so there is no way back to the program without the copies here.

**There is no theorem that this stage keeps divergence**, as there is for the optimiser (`optRounds_div`). The end theorems speak only about
programs that return a number.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline.Spec

open Middle.Inline.Passes (runPasses defaultPasses growOf)

/-- **The stage between λpure and the reference counting, with `n` rounds of copies**: the default list of passes. -/
def specHydDs (n : Nat) (o : Hyd.Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) := runPasses {} (defaultPasses n o) ds

/-- **The stage keeps the number that the program returns.** -/
theorem specHydDs_num {r : Nat} {o : Hyd.Opt.Opts} {ds : Array (Decl .impure)} {n : Nat} (h : PureNL.Eval ds (.num n)) :
    PureNL.Eval (specHydDs r o ds) (.num n) := Passes.runPasses_returns _ _ h

theorem specHydDs_wcheck {r : Nat} {o : Hyd.Opt.Opts} {ds : Array (Decl .impure)} (h : E2E.NatW.wcheck ds = true) :
    E2E.NatW.wcheck (specHydDs r o ds) = true := Passes.runPasses_wcheck _ _ h

/-- **The bound on the number of declarations.** -/
theorem specHydDs_size (r : Nat) (o : Hyd.Opt.Opts) (ds : Array (Decl .impure)) :
    (specHydDs r o ds).size ≤ (growOf (defaultPasses r o)).at ds.size := Passes.runPasses_size _ _ ds

end Middle.Inline.Spec
