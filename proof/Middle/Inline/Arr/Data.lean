import Middle.Inline.Arr.Find
import Middle.Inline.Arr.Solve
import Middle.Inline.Arr.FastText

/-!
# The data of `textArr`

`findArr` computes it (`ArrI`): untrusted, `textArr` checks everything. `failedArr` names the premises on the program that fail, for messages.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcMain.Free.Reu.ArrS

namespace Middle.Inline.Arr

/-- The name for an erased argument. -/
def eA : FVarId := ⟨`rcFront.erased⟩

/-- **The data for `textArr`**, for the constants `want` with their builtins. The variables are renamed if one is bound twice, or if the program is refused
without. The table of the program before the counts (`srcD`) usually serves for the linked program too. The first try has one instance of each function: this
is enough for most programs, and its table is many times smaller. A function that is used for two types of objects needs an instance for each, which the
last calls that lead to it tell apart (`instsK`). -/
def findArr (ds : Array (Decl .impure)) (want : List (Name × Name)) (K : RcRlink.Kd) (on lp : Bool) : Except String ArrI := do
  let mk (ren : Bool) (k : Nat) : Except String ArrI := do
    let I ← findI primOps (progC (wrapQ ren ds)) 1000 want
    let D := arrDs ren I ds
    let mB := solveF k 100000 rootA (RcRlink.srcD eA rootA D) 1000
    let mA := if Fl.flowA (Fl.tabM mB) 100000 rootA D then mB else solveF k 100000 rootA D 1000
    return { A := Fl.tabM mA, B := Fl.tabM mB, fuel := 100000, ren, I, e := eA, K, on, lp }
  let dup := dupVars ds
  for k in [0, 1, 2, 4, 8, 16] do
    let a ← mk dup k
    if a.progOK ds then return a
  mk true 64

/-- The premises that fail. -/
def failedArr (a : ArrI) (ds : Array (Decl .impure)) : List String :=
  (("wcheck", E2E.NatW.wcheck ds) :: ("names", Middle.RouteRR.Rc0.refsB rootA (E2E.NatW.wrapDs ds)) ::
    ("linkP", linkP primOps a.A a.fuel rootA a.I (wrapQ a.ren ds)) :: ("gate", rcFragA (a.X ds).dr (a.X ds).ss (a.X ds).F (a.X ds).Yv (a.Cs ds) (a.Bs ds)) ::
    ("out", outA a.on a.lp (a.X ds).dr (a.X ds).ss (a.Cs ds) (a.Bs ds)) ::
    ("source", srcGateA a.B a.fuel a.fuel a.e rootA (a.ds ds) (a.X ds).dr (a.X ds).ss) :: .nil).filterMap fun q => if q.2 then none else some q.1

end Middle.Inline.Arr
