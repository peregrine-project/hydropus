import Middle.Inline.Arr.Text
import Middle.Inline.Hyd.Fast.Shapes
import Middle.Inline.Hyd.Fast.Text

/-!
# The text of a program with arrays, with tables

`progOK`, `modOK` and `textArr` were compiled in modules that do not know the fast forms of `Hyd/Fast`: the checks of the shapes and of the part of the module, the
building of the module and the check of its text took quadratic time in the length of a function. Here they are compiled once more, where the fast forms are known, and the
counted program and the two modules are computed once. Each equation is `rfl`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF PureVeir.Proof.ArrFront
open PureVeir.Proof.Used PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.RcFront PureVeir.Proof.RcLink
open Middle.Inline.Hyd.Fast
open Middle.RouteRR.RcM (Built buildModule checkedText)

namespace Middle.Inline.Arr.Fast

/-! ## The checks of the built module -/

/-- The checks of single functions are unfolded, since they were compiled with the slow `funcShapedA` and `funcShapedB`. -/
def shapesAF := unfolded% shapesA [shapedN, shapedB]
@[csimp] theorem shapesA_csimp : @shapesA = @shapesAF := rfl

/-- `ArrI.fns` with the counted program computed once. -/
def fnsF (a : ArrI) (ds : Array (Decl .impure)) : List (ByteArray × MFunc) :=
  let D := a.ds ds
  let X := cntOfA a.e rootA D a.K
  finA a.on a.lp (tableA X.dr X.ss (csA rootA D) (bsA rootA D))
@[csimp] theorem fns_csimp : @ArrI.fns = @fnsF := rfl

variable {ctx ctx' : WfIRContext OpCode}

def modOKF (a : ArrI) (ds : Array (Decl .impure)) (T : MTy → TypeAttr) (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Bool :=
  PureVeir.Proof.NumAlloc.ownShapesB M T && shapesA M T (a.fns ds) && partB K a.fuel M M' (sym (mangle (nameStr rootA)))
@[csimp] theorem modOK_csimp : @ArrI.modOK = @modOKF := rfl

/-! ## The checks of the program -/

def srcArrF := unfolded% srcArr []
@[csimp] theorem srcArr_csimp : @srcArr = @srcArrF := rfl

def srcGateAF := unfolded% srcGateA []
@[csimp] theorem srcGateA_csimp : @srcGateA = @srcGateAF := rfl

/-- `ArrI.progOK` with the counted program computed once. -/
def progOKF (a : ArrI) (ds : Array (Decl .impure)) : Bool :=
  let D := a.ds ds
  let X := cntOfA a.e rootA D a.K
  let Cs := csA rootA D
  let Bs := bsA rootA D
  srcArr a.A a.fuel a.ren a.I ds && rcFragA X.dr X.ss X.F X.Yv Cs Bs && outA a.on a.lp X.dr X.ss Cs Bs && decide (rootA ∈ X.dr.map (·.name)) &&
    decide (arA X.dr X.ss rootA = 0) && srcGateA a.B a.fuel a.fuel a.e rootA D X.dr X.ss
@[csimp] theorem progOK_csimp : @ArrI.progOK = @progOKF := rfl

/-! ## The text -/

/-- `textArr` with each module computed once. -/
def textArrF (a : ArrI) (ds : Array (Decl .impure)) : Except String String :=
  if a.progOK ds then
    match unansweredA (a.fns ds) with
    | .nil =>
      let m := a.mod ds
      let m' := pruneMod arrRoots m
      match buildModule m, buildModule m' with
      | some b, some b' =>
        if m'.funcs.length < 2 ^ 59 then
          if linkedA b && a.modOK ds E2E.Tm ((usedNames arrRoots m).map sym) (bareA b) (bareA b') then
            checkedText { module := m', clos := List.nil, arities := List.nil, widths := List.nil }
          else .error "a check of the module with arrays is false"
        else .error "too many functions"
      | _, _ => .error "buildModule gives no module"
    | l => .error (Big.unansweredMsg l)
  else .error "the gate for arrays rejects the program"
@[csimp] theorem textArr_csimp : @textArr = @textArrF := rfl

end Middle.Inline.Arr.Fast
