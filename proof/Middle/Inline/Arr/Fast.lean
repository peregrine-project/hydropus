import PureVeir.Proof.ArrFront.Src
import PureVeir.Proof.ArrFront.EmitA
import Middle.Inline.Hyd.Fast.Own

/-!
# The counting passes and the checks for programs with arrays, with tables

pure-veir compiles `cntOfA` and the checks `rcFragA`, `outA` in modules that do not import the fast forms (`PureVeir/Compiler/EmitFast.lean`, and here
`Inline/Hyd/Fast/Gate.lean` and `Own.lean`), so the compiled code has the slow ones. Two of them are exponential: a counting pass computes the passes before it
again at each look-up of a declaration, and the ownership check `ownB` repeats the free variables of a join point at each jump. A program after the inliner has
many nested join points. Here the same definitions are compiled again where the fast forms are known. Each equation is `rfl`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcRlink PureVeir.Proof.ArrFront
open PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeir.Proof.RcMain.Live.Reu (Sk)
open Middle.Inline.Hyd.Fast

namespace Middle.Inline.Arr.Fast

/-! ## The counting passes -/

def inferAF : IProg → List Name → Bool → RCB.Sig := unfolded% inferA []
@[csimp] theorem inferA_csimp : @inferA = @inferAF := rfl

def cntOfAF : FVarId → Name → List (Decl .impure) → Kd → Cnt := unfolded% cntOfA []
@[csimp] theorem cntOfA_csimp : @cntOfA = @cntOfAF := rfl

/-! ## The checks -/

def declAF : List (Decl .impure) → List Sk → (Name → List Bool) → (Name → List FVarId) → List Name → List Name → Decl .impure → Bool := unfolded% declA []
@[csimp] theorem declA_csimp : @declA = @declAF := rfl

def rcFragAF : List (Decl .impure) → List Sk → (Name → List Bool) → (Name → List FVarId) → List Name → List Name → Bool := unfolded% rcFragA []
@[csimp] theorem rcFragA_csimp : @rcFragA = @rcFragAF := rfl

def outAF : Bool → Bool → List (Decl .impure) → List Sk → List Name → List Name → Bool := unfolded% outA [PureVeir.Proof.Loop.rcOutL]
@[csimp] theorem outA_csimp : @outA = @outAF := rfl

end Middle.Inline.Arr.Fast
