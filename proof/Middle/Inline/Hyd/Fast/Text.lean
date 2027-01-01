import Middle.Inline.Hyd.Fast.Own
import Middle.Inline.Hyd.Fast.Build
import Middle.Inline.Hyd.Fast.Check
import Middle.Inline.Hyd.Fast.Run
import Middle.Inline.Hyd.Fast.Round
import Middle.Inline.Hyd.Text
import Middle.Inline.Big.Class

/-!
# The text of the route, with each stage computed once

* `partsF`: the gate and the output of the emitter for one λpure program: the source, the counting passes, the tables of the functions and the emitted
  module are computed once each. `dsPartsF`: the same for the program that `Route.ds` chooses.
* `text_csimp`: `Route.text` from these.
* `tailChecked_csimp`: the stages after the front, by `tailRun` of `Run.lean`.
* `gateP_csimp`, `gateWhy_csimp`, `callsOnlyCode_csimp`, `sourceOf_csimp`, `frontText_csimp`: the callers, compiled again.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.Inline.Tag Middle.Inline.Dir Middle.RouteRR.RcR
open Middle.RouteRR.Rc0 hiding srcDs

namespace Middle.Inline.Hyd.Fast

def checkedTextF : Compiled → Except String String := unfolded% Middle.RouteRR.RcM.checkedText []
@[csimp] theorem checkedText_csimp : @Middle.RouteRR.RcM.checkedText = @checkedTextF := rfl

/-! ## The gate and the emitter -/

/-- What the gates and the emitter compute from one λpure program and the kind `K`, each once. The options `loops`, `natTag` and `direct` do not change it, and the module for numbers of any size (`Fast/Big.lean`) starts from it too. -/
structure Core where
  /-- the λpure program that the emitter gets -/
  ds : Array (Decl .impure)
  /-- the programs of the counting passes; `q.Ds` is `srcD eV mainName (srcDs ds)` -/
  q : Passes
  /-- the counted program -/
  X : Cnt
  /-- `ds` is of the class of `Big/Class.lean`. Then the checks of the counted program and of the emitted code hold by proof, and are not computed. -/
  cls : Thunk Bool
  /-- the check `rcCheckR` of the source and the counted program -/
  base : Thunk Bool
  /-- the output of the emitter -/
  out : Thunk (Except CompileError Compiled)

/-- The class, with the condition on the kind of the passes that its theorems have. -/
def clsB (K : Kd) (ds : Array (Decl .impure)) : Bool := K.projB && Middle.Inline.Big.classB true ds

def coreOf (K : Kd) (ds : Array (Decl .impure)) : Core :=
  let main := LcnfProof.PassB.mainName
  let S := srcDs ds
  let q := passesF eV main S K
  let X := cntP K q
  let cls := Thunk.mk fun _ => clsB K ds
  { ds, q, X, cls
    base := Thunk.mk fun _ => cls.get || (srcB eV main S && cntGate main X && fwdB (fuelR X) q.Ds X.dr X.ss)
    out := Thunk.mk fun _ => emitP main K q }

theorem passesF_Ds (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : (passesF e root ds K).Ds = srcD e root ds := rfl

theorem coreOf_X (K : Kd) (ds : Array (Decl .impure)) : (coreOf K ds).X = cntR K ds := (cntOf_passes _ _ _ _).symm

theorem coreOf_base (K : Kd) (ds : Array (Decl .impure)) :
    (coreOf K ds).base.get = rcCheckR (fuelR (cntR K ds)) eV LcnfProof.PassB.mainName (srcDs ds) (cntR K ds) := by
  have h : (coreOf K ds).base.get =
      (clsB K ds || rcCheckR (fuelR (cntR K ds)) eV LcnfProof.PassB.mainName (srcDs ds) (cntR K ds)) := by
    rw [← coreOf_X]; rfl
  rw [h]
  cases hc : clsB K ds with
  | false => rfl
  | true =>
    have h1 := Bool.and_eq_true _ _ ▸ hc
    have h2 : (rcCheckR (fuelR (cntR K ds)) eV LcnfProof.PassB.mainName (srcDs ds) (cntR K ds) &&
        rcOutR LcnfProof.PassB.mainName (cntR K ds)) = true := Middle.Inline.Big.class_gate h1.1 h1.2
    rw [Bool.and_eq_true] at h2
    rw [h2.1]; rfl

theorem coreOf_out (K : Kd) (ds : Array (Decl .impure)) :
    (coreOf K ds).out.get = emitR eV LcnfProof.PassB.mainName (srcDs ds) K := (emitR_passes _ _ _ _).symm

theorem coreOf_Ds (K : Kd) (ds : Array (Decl .impure)) : (coreOf K ds).q.Ds = srcD eV LcnfProof.PassB.mainName (srcDs ds) := passesF_Ds _ _ _ _

/-- `Route.gateP` from `Core`. -/
def gateC (r : Route) (c : Core) : Bool :=
  c.base.get &&
    (let T := tableGR LcnfProof.PassB.mainName c.X
     let I := T.map fun q => (q.1, inlineDec q.2)
     rcOutT T I && if r.direct then (match c.out.get with
        | .ok C => dirOutB true r.natTag r.loops C c.X
        | .error _ => false)
      else ((!r.natTag && !r.loops) || tagOutT r.natTag r.loops I))

theorem gateC_eq (r : Route) (ds : Array (Decl .impure)) : gateC r (coreOf r.kind ds) = r.gateP ds := by
  unfold gateC Route.gateP rcCheckDir rcCheckTag rcCheckR0
  simp only [coreOf_base, coreOf_X, coreOf_out, Bool.and_assoc]
  cases r.direct <;> rfl

/-- The gate on the λpure program `ds` that the emitter gets, and the output of the emitter, with each stage computed once. -/
def partsF (r : Route) (ds : Array (Decl .impure)) : Bool × Thunk (Except CompileError Compiled) :=
  let c := coreOf r.kind ds
  (gateC r c, c.out)

theorem partsF_gate (r : Route) (ds : Array (Decl .impure)) : (partsF r ds).1 = r.gateP ds := gateC_eq r ds

theorem partsF_out (r : Route) (ds : Array (Decl .impure)) :
    (partsF r ds).2.get = emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind := by
  rw [emitR_passes]; rfl

def gatePF (r : Route) (ds : Array (Decl .impure)) : Bool := (partsF r ds).1
@[csimp] theorem gateP_csimp : @Route.gateP = @gatePF := by funext r ds; exact (partsF_gate r ds).symm

/-- `Route.dsGate` with the output of the emitter for the program that it chooses. -/
def dsPartsF (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) × Bool × Thunk (Except CompileError Compiled) :=
  let ds' := r.pureDs ds
  let p := partsF r ds'
  if p.1 then (ds', true, p.2) else if r.spec = 0 then (ds', false, p.2) else
    let ds₀ := { r with spec := 0 }.pureDs ds
    (ds₀, partsF r ds₀)

theorem dsPartsF_eq (r : Route) (ds : Array (Decl .impure)) :
    (dsPartsF r ds).1 = (r.dsGate ds).1 ∧ (dsPartsF r ds).2.1 = (r.dsGate ds).2 ∧
      (dsPartsF r ds).2.2.get = emitR eV LcnfProof.PassB.mainName (srcDs (r.dsGate ds).1) r.kind := by
  unfold dsPartsF Route.dsGate
  dsimp only
  rw [partsF_gate]
  split
  · exact ⟨rfl, rfl, partsF_out _ _⟩
  · split
    · exact ⟨rfl, rfl, partsF_out _ _⟩
    · exact ⟨rfl, partsF_gate _ _, partsF_out _ _⟩

def dsGateF (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) × Bool :=
  let p := dsPartsF r ds
  (p.1, p.2.1)
@[csimp] theorem dsGate_csimp : @Route.dsGate = @dsGateF := by
  funext r ds; exact Prod.ext (dsPartsF_eq r ds).1.symm (dsPartsF_eq r ds).2.1.symm

def dsF : Route → Array (Decl .impure) → Array (Decl .impure) := unfolded% Route.ds []
@[csimp] theorem ds_csimp : @Route.ds = @dsF := rfl

def gateF : Route → Array (Decl .impure) → Bool := fun r ds => (dsPartsF r ds).2.1
@[csimp] theorem gate_csimp : @Route.gate = @gateF := by
  funext r ds
  rw [gateF, (dsPartsF_eq r ds).2.1, Route.dsGate_eq]

/-! ## The text -/

/-- The text from the gate and the output of the emitter. -/
def textOf (r : Route) (g : Bool) (out : Thunk (Except CompileError Compiled)) : Except String String :=
  if g then
    match out.get with
    | .ok C =>
      if noMulB C then
        let C' := modD r.direct r.natTag r.loops C
        if C'.module.funcs.length < 2 ^ 59 then Middle.RouteRR.RcM.checkedText C' else .error "too many functions"
      else .error "the module defines the linked multiplication"
    | .error e => .error s!"emitter: {e}"
  else .error "the gate rejects the program"

/-- `Route.text` with each stage computed once. -/
def textF (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  let p := dsPartsF r ds
  textOf r p.2.1 p.2.2

@[csimp] theorem text_csimp : @Route.text = @textF := by
  funext r ds
  have h := dsPartsF_eq r ds
  unfold textF textOf Route.text
  dsimp only
  rw [h.2.1, h.2.2]
  rfl

/-! ## The two programs of the inliner -/

/-- `Core` for the program with the copies for function arguments, and for the one without them. -/
structure Cores where
  one : Thunk Core
  zero : Thunk Core

def coresOf (r : Route) (ds : Array (Decl .impure)) : Cores :=
  ⟨Thunk.mk fun _ => coreOf r.kind (r.pureDs ds), Thunk.mk fun _ => coreOf r.kind ({ r with spec := 0 }.pureDs ds)⟩

/-- The same two programs, counted for the kind `K`. -/
def Cores.withKind (K : Kd) (p : Cores) : Cores := ⟨Thunk.mk fun _ => coreOf K p.one.get.ds, Thunk.mk fun _ => coreOf K p.zero.get.ds⟩

theorem coresOf_withKind (r : Route) (K : Kd) (ds : Array (Decl .impure)) : (coresOf r ds).withKind K = coresOf { r with kind := K } ds := rfl

/-- `Route.text` from the two programs. -/
def textC (r : Route) (p : Cores) : Except String String :=
  let c := p.one.get
  if gateC r c then textOf r true c.out else if r.spec = 0 then textOf r false c.out else
    let c₀ := p.zero.get
    textOf r (gateC r c₀) c₀.out

theorem textC_eq (r : Route) (ds : Array (Decl .impure)) : textC r (coresOf r ds) = r.text ds := by
  rw [congrFun (congrFun text_csimp r) ds]
  unfold textC textF dsPartsF
  dsimp only [coresOf, Thunk.get, partsF]
  split
  · rfl
  · split <;> rfl

theorem tailChecked_eq(L : Pipeline.Spec.LProg) (o : Middle.Red.BoxOpts) :
    tailRun 3 o (Middle.EtaOps.etaOps L) = RCBDriver.tailChecked L o := by
  rw [tailRun_eq, RCBDriver.tailChecked]
  generalize (Middle.ComposeK.tailK4 3 o).compile (Middle.EtaOps.etaOps L) = r
  cases r <;> rfl

/-- `tailChecked` with each program computed once. -/
def tailCheckedF (L : Pipeline.Spec.LProg) (o : Middle.Red.BoxOpts) : Option (Array (Decl .impure)) := tailRun 3 o (Middle.EtaOps.etaOps L)
@[csimp] theorem tailChecked_csimp : @RCBDriver.tailChecked = @tailCheckedF := by funext L o; exact (tailChecked_eq L o).symm

/-! ## The callers -/

def gateWhyF : Route → Array (Decl .impure) → List String := unfolded% RCBDriver.gateWhy []
@[csimp] theorem gateWhy_csimp : @RCBDriver.gateWhy = @gateWhyF := rfl

def callsOnlyCodeF : Pipeline.Spec.LProg → Bool := unfolded% RCBDriver.callsOnlyCode []
@[csimp] theorem callsOnlyCode_csimp : @RCBDriver.callsOnlyCode = @callsOnlyCodeF := rfl

def sourceOfF := unfolded% RCBDriver.sourceOf []
@[csimp] theorem sourceOf_csimp : @RCBDriver.sourceOf = @sourceOfF := rfl

def emitF : Route → Array (Decl .impure) → Option Middle.RouteRR.RcM.VBuilt := unfolded% Route.emit [emitBuildD, Middle.RouteRR.RcM.buildC]
@[csimp] theorem emit_csimp : @Route.emit = @emitF := rfl

def frontTextF := unfolded% Route.frontText []
@[csimp] theorem frontText_csimp : @Route.frontText = @frontTextF := rfl

end Middle.Inline.Hyd.Fast
