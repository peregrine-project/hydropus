import Lean.AddDecl

/-!
# A declaration that Lean's kernel has checked

`addDecl` can check in another thread (`Elab.async`), where an error is not thrown and the refused declaration becomes an axiom, or not at all (`debug.skipKernelTC`). Whoever says
that Lean's kernel has checked a theorem adds it with `addChecked`.
-/

open Lean

namespace Middle.Inline.Hyd

/-- The options for declarations that Lean's kernel has to accept before the next one: it checks each at once, also if the user's options say that it checks
in another thread (`Elab.async`), where `addDecl` gives no error and leaves an axiom, or not at all (`debug.skipKernelTC`). -/
def kernelNow (o : Options) : Options := debug.skipKernelTC.set (Elab.async.set o false) false

/-- **Adds a declaration that Lean's kernel accepts**, or fails and adds nothing: `addDecl` leaves an axiom for a refused declaration. -/
def addChecked (name : Name) (d : Declaration) : CoreM Unit := withOptions kernelNow do
  let env ← getEnv
  try addDecl d
  catch ex =>
    setEnv env
    throwError "Lean's kernel refuses the step `{name}`, so there is no theorem.{indentD ex.toMessageData}"

end Middle.Inline.Hyd
