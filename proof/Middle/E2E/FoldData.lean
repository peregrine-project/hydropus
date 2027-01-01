import Middle.E2E.FoldWord
import Middle.E2E.ClassShort
import Hydropus.IO.CodePairData
import Hydropus.AccView
import Hydropus.WfProof

/-!
# The data of a fold for the end theorem

`#io_fold x := c, S` adds the source of the selector `c` with the state type `S` as data (`x.source`, `x.new`, `x.main`), and the declarations of the model
(`x.model`) with the short proofs of the unfolding equations (`shortEqns`). Compiled code runs the checks that `code_of_runs_fold` has as premises, so that a
refusal has a message; which of them the kernel makes again is said where they are used.
-/

set_option autoImplicit false

open Lean Elab Command EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Hydropus.IO.Fold
open Hydropus.IO.Instance

/-- The premises that the kernel does not evaluate, at the default options with `io`. -/
def outFoldB (s : FrontSrc) : Bool :=
  match kernelPure ({} : Config).route.box s with
  | .ok ds => (match emit { io := .function } ds with | .ok o => o.whole | .error _ => false)
  | .error _ => false

/-- The view from which the declarations of the model are taken. Lean's proof of `funext` is not typed in the model, where `Quot` is in `Sort (max 1 u)`: it applies
`congrArg` to an equation in a quotient of `Sort (imax u v)`. `accView` has another proof of the same statement (`funextM`), and `Acc` as a definition. The class checks
the changed declarations, and its theorems hold for every view, so nothing is assumed here. -/
def declView (env : Environment) (s : FrontSrc) : Erasure.EnvView := accView (proofView (classView (Erasure.EnvView.ofEnvironment env) s))

/-- `sourceOf`. If the source has the proof of `funext`, this theorem is an axiom of the source, as in every program with replacements (`Prep.hideDecls`): the check of the
source does not accept `Quot` at Lean's universe. The end theorem holds for each source that passes the checks, and the class checks a proof of `funext` (`declView`). -/
def sourceQ (e : Lean.Expr) : MetaM Middle.Inline.Hyd.Prep.UserSource := do
  let c : Config := {}
  let u ← sourceOf c e
  let u ← if !u.user.names.contains ``funext then pure u else
    RCBDriver.sourceW e (Middle.Inline.Hyd.Prep.hideDecls [``funext] ∘ RCBDriver.natExternView) c.panicAsDefault (repls := c.replace) (unfold := c.unfold)
      (stay := isPrimEq (← getEnv))
  unless u.repl.isNone do throwError "the source has replacements"
  return u.toUserSource

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- The source of the selector `cn`, and the declarations of the model. -/
def dataOf (cn : Name) : TermElabM (Middle.Inline.Hyd.Prep.UserSource × List ConstantInfo) := do
  -- the unfolding equations have to be in the environment before the view is taken
  discard <| progM cn cfgM
  let u ← (sourceQ (mkConst cn)).run'
  let v := declView (← getEnv) u.src
  let ns := classNames v u.src.cfg u.src.e
  let find ← KleeneReal.shortEqns v.find? ns
  -- the declarations that only the long proofs need are left out
  let ns := classNames { v with find? := find } u.src.cfg u.src.e
  return (u, ns.filterMap find)

open NaturalModel.E4.Gen.Mach in
/-- `#io_fold x := c, S`. With `unchecked` at the end the test of the class is not run here. -/
elab "#io_fold " x:ident " := " c:ident ", " S:ident un:(" unchecked")? : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let sn ← liftCoreM <| realizeGlobalConstNoOverload S
  let (u, D) ← liftTermElabM <| dataOf cn
  let more := modelNames D
  let s := (storedOf (← getEnv) u more).src
  unless outFoldB s do throwErrorAt c "no module"
  if un.isNone then
    if let .error m := acceptFoldM (opsChk (opsKB 300)) 300 (classP (modelView D) (modelNames D)) s.view s.cfg s.e (mkConst sn) then
      throwErrorAt c "the class refuses: {m}"
  let n := (← getCurrNamespace) ++ x.getId
  liftCoreM <| addSourceWith n u more
  liftCoreM <| discard <| Steps.addData (n ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)

end Hydropus.IO.Fold
