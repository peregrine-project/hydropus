import Hydropus.IO.CodeMap
import Hydropus.IO.InstanceData
import Middle.E2E.RealRunsRec
import NaturalModel.Er.Gen.MachAccTest

/-!
# Instances of `code_of_runs_word` and `map_of_runs`: the data

The programs are `addTwo` (`InstanceData.lean`) and `double`, `x + x`.

* `#io_class x := c` adds the declarations of the model for the constant `c` as data (`x.model`), the newest first, as `classP` reads them at
  `classView`. The command runs the check `inClassFun` in compiled code, so that a refusal has a message; the kernel makes it again in
  `CodeWordEnv*.lean`, in three parts (`CodeWordParts.lean`).
* `modelView`, `modelNames`: the view and the names for `inClassFun` over these data.
-/

open Lean Elab Command EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Hydropus.IO.Instance

/-- The view over the declarations of the model. `classP` reads only its declarations. -/
def modelView (D : List ConstantInfo) : Erasure.EnvView := viewOf D List.nil List.nil

/-- Their names. -/
def modelNames (D : List ConstantInfo) : List Name := D.map (·.name)

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- `#io_class x := c` adds the declarations of the model for the constant `c` as `x.model`. An error if the class refuses them. -/
elab "#io_class " x:ident " := " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  -- the unfolding equations have to be in the environment before the view is taken
  discard <| liftTermElabM <| progM cn cfgM
  let s := (← liftCoreM <| (sourceOf {} (mkConst cn)).run').toUserSource.src
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) s
  let D := (classNames v s.cfg s.e).filterMap v.find?
  if let .error m := acceptFunM (opsChk (opsKB 300)) 300 (classP (modelView D) (modelNames D)) s.view s.cfg s.e then
    throwErrorAt c "the class refuses: {m}"
  liftCoreM <| discard <| Steps.addData ((← getCurrNamespace) ++ x.getId ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)

#io_class two := addTwo

/-- Doubling. -/
def double (x : Nat) : Nat := x + x

#io_source dbl := double
#io_class dbl := double

/-- The source of `double`. -/
noncomputable abbrev dblU : Middle.Inline.Hyd.Prep.UserSource := userOf dbl.source dbl.new dbl.main

end Hydropus.IO.Instance
