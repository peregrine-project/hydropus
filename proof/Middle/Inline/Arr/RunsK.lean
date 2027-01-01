import Middle.Inline.Arr.Runs
import Middle.Inline.Arr.Checked

/-!
# Runs of programs with primitive types in the front `.kernel`

`primk_ok f …`: for the declaration `f : Nat`, all computed premises of `kernel_correct_words_replaced` (`KernelEnd.lean`) hold for the source of
`sourceCheckedP`, and for three settings of the emitter VeIR's run of the smaller module returns the value of `f` and frees every object. `primk_show` runs
only, for the source of `sourceP`. `primk_axioms` shows which declarations are axioms in the source of the theorem and not in Lean. These are evaluations,
not proofs.
-/

open Lean Meta

namespace Middle.Inline.Arr.Runs

/-- The program of the front `.kernel` for a source, or a message. -/
def kernelProg (s : RCBDriver.Source) : Except String ArrProg :=
  let why := String.join ((s.stays.map fun (n, w, _) => s!"\nnot replaced in {n}: {w}") ++ s.refused.map fun (f, g, w) => s!"\n{f} is not replaced by {g}: {w}")
  match boxP s.src with
  | .error e => .error (e.describe ++ why)
  | .ok q => match arrOfBoxK q with
    | .error e => .error (e ++ why)
    | .ok p => if boxChecksK q then .ok p else .error "boxChecksK"

elab "primk_show " ns:ident+ : command => Elab.Command.liftTermElabM do
  for n in ns do withCurrHeartbeats do
    let f ← realizeGlobalConstNoOverload n
    let k ← unsafe evalConst Nat f
    logInfoAt n (showRun f k (kernelProg (← sourceP (.const f .nil))))

elab "primk_ok " ns:ident+ : command => Elab.Command.liftTermElabM do
  for n in ns do withCurrHeartbeats do
    let f ← realizeGlobalConstNoOverload n
    let k ← unsafe evalConst Nat f
    let ⟨s, _, w⟩ ← sourceCheckedP (.const f .nil)
    let bad := (match w with | .ok _ => List.nil | .error m => ["envB': " ++ m]) ++ failsP s
    unless bad.isEmpty do throwErrorAt n "{f}: {bad}"
    match kernelProg s with
    | .error e => throwErrorAt n "{f}: {e}"
    | .ok p => okRun f k p

elab "primk_axioms " n:ident : command => Elab.Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ⟨s, _, _⟩ ← sourceCheckedP (.const f .nil)
  logInfo m!"{s.axioms.filter fun n => !Middle.Inline.Hyd.Prep.isMessage n}"

elab "primk_trees " n:ident : command => Elab.Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  match kernelProg (← sourceP (.const f .nil)) with
  | .error e => throwErrorAt n "{f}: {e}"
  | .ok p => logInfo ("\n".intercalate (trees p))

end Middle.Inline.Arr.Runs
