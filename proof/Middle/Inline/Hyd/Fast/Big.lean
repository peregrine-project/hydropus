import Middle.Inline.Big.Small
import Middle.Inline.Hyd.Fast.Lcnf
import Middle.Inline.Hyd.Fast.Shapes
import Middle.Inline.Hyd.Fast.Text

/-!
# The text for numbers of any size, with each stage computed once

`Route.textBig` and `Route.text` start from the same passes. `Cores` (`Fast/Text.lean`) has them once for both.

* `gateBC`: the check of the λpure and the counted program (`rcCheckB`). `gateXC`: the check of the emitted and the built module (`gateOn`).
  For a program of the class (`Big/Class.lean`) the first is the class alone, and the second is `moduleX`.
* `textBigC`: `Route.textBig` from `Cores`. `textBig_csimp`: `Route.textBig` with it. `textWholeC`: the text of the whole module.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink PureVeir.Proof.Loop
open Middle.Inline.Tag Middle.Inline.Dir Middle.Inline.Big Middle.RouteRR.RcR Middle.RouteRR.RcM
open Middle.RouteRR.Rc0 hiding srcDs

namespace Middle.Inline.Hyd.Fast

/-! ## The callers of the fast checks, compiled again -/

def buildCF : Compiled → Option VBuilt := unfolded% Middle.RouteRR.RcM.buildC []
@[csimp] theorem buildC_csimp : @Middle.RouteRR.RcM.buildC = @buildCF := rfl

def partOfF : VBuilt → Option VBuilt := unfolded% partOf []
@[csimp] theorem partOf_csimp : @partOf = @partOfF := rfl

/-- `checkedText` for a module that is built already. -/
def checkedB (C : Compiled) (b : Middle.RouteRR.RcM.Built) : Except String String :=
  let txt := C.module.print
  match PureVeirTest.VeirCheck.parseModule txt with
  | .ok (c, mop) => match Middle.RouteRR.RcM.moduleDiff c mop b.ctx b.mop with
    | none => .ok txt
    | some d => .error s!"the text and the built module differ: {d}"
  | .error e => .error s!"VeIR does not parse the text: {e}"

theorem checkedB_eq {C : Compiled} {b : Middle.RouteRR.RcM.Built} (h : Middle.RouteRR.RcM.buildModule C.module = some b) :
    Middle.RouteRR.RcM.checkedText C = checkedB C b := by
  unfold Middle.RouteRR.RcM.checkedText checkedB
  dsimp only
  rw [h]
  generalize PureVeirTest.VeirCheck.parseModule C.module.print = x
  rcases x with _ | ⟨c, mop⟩ <;> rfl

/-- `partText` without building the part again. -/
def partTextF (q : VBuilt) : Except String String :=
  match partOf q with
  | some q' => checkedB q'.C q'.b
  | none => .error "the check of the part of the module that a run can reach is false"

@[csimp] theorem partText_csimp : @partText = @partTextF := by
  funext q
  unfold partText partTextF
  cases h : partOf q with
  | none => rfl
  | some q' => exact checkedB_eq (partOf_ok h).2.1

def tableSDF := unfolded% tableSD []
@[csimp] theorem tableSD_csimp : @tableSD = @tableSDF := rfl

def rcOutLF := unfolded% rcOutL []
@[csimp] theorem rcOutL_csimp : @rcOutL = @rcOutLF := rfl

/-! ## The gates -/

/-- `rcCheckB` from `Core`. For a program of the class nothing is computed (`class_gate`). -/
def gateBC (c : Core) : Bool := c.cls.get || (c.base.get && rcOutR LcnfProof.PassB.mainName c.X)

theorem gateBC_eq (K : Kd) (ds : Array (Decl .impure)) : gateBC (coreOf K ds) = Middle.Inline.Tag.rcCheckB K ds := by
  rw [gateBC, coreOf_base, coreOf_X]
  show (clsB K ds || Middle.Inline.Tag.rcCheckB K ds) = _
  cases hc : clsB K ds with
  | false => rfl
  | true =>
    have h1 := Bool.and_eq_true _ _ ▸ hc
    rw [class_gate h1.1 h1.2]; rfl

/-- `gateOn` for the counted program `X`. -/
def gateX (r : Route) (X : Cnt) (C : Compiled) (q : VBuilt) : Bool :=
  let t := tableSD r.direct C LcnfProof.PassB.mainName X
  linkedB q && NumAlloc.ownShapesB (bare q) E2E.Tm && loopChk r.loops t && rcOutL false r.natTag r.loops t &&
    rcParsedL (bare q) E2E.Tm false r.natTag r.loops t
      (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) &&
    Free.Reu.tagsRB X.dr

theorem gateX_eq (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : gateX r (cntR r.kind ds) C q = gateOn r ds C q := rfl

/-- `moduleB` for the counted program `X`: what is left of `gateX` for a program of the class. -/
def moduleX (r : Route) (X : Cnt) (C : Compiled) (q : VBuilt) : Bool :=
  linkedB q && NumAlloc.ownShapesB (bare q) E2E.Tm &&
    rcParsedL (bare q) E2E.Tm false r.natTag r.loops (tableSD r.direct C LcnfProof.PassB.mainName X)
      (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C)))

theorem moduleX_eq (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : moduleX r (cntR r.kind ds) C q = moduleB r ds C q := rfl

/-- `gateOn` from `Core`: for a program of the class only `moduleX` is computed (`class_gateOn`). -/
def gateXC (r : Route) (c : Core) (C : Compiled) (q : VBuilt) : Bool := if c.cls.get then moduleX r c.X C q else gateX r c.X C q

theorem gateXC_eq (r : Route) (ds : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : gateXC r (coreOf r.kind ds) C q = gateOn r ds C q := by
  unfold gateXC
  rw [coreOf_X, gateX_eq, moduleX_eq]
  show (if clsB r.kind ds = true then _ else _) = _
  split
  · rename_i hc
    have h1 := Bool.and_eq_true _ _ ▸ hc
    exact (class_gateOn h1.1 (classB_on h1.2) C q).symm
  · rfl

/-- `unansweredOn` for the counted program `X`. -/
def unansweredX (r : Route) (X : Cnt) (C : Compiled) : List String :=
  unanswered (tableLT false r.natTag r.loops (tableSD r.direct C LcnfProof.PassB.mainName X))

theorem unansweredX_eq (r : Route) (ds : Array (Decl .impure)) (C : Compiled) : unansweredX r (cntR r.kind ds) C = unansweredOn r ds C := rfl

/-! ## The text -/

/-- The text by `out` from the result of the gate and the passes. -/
def textBigOf (out : VBuilt → Except String String) (r : Route) (g : Bool) (c : Core) : Except String String :=
  if g then
    match c.out.get with
    | .error e => .error s!"emitter: {e}"
    | .ok C => match unansweredX r c.X C with
      | .nil => match buildC (bigC r.direct r.natTag r.loops C) with
        | none => .error "buildModule gives no module"
        | some q =>
          if q.C.module.funcs.length < 2 ^ 59 then
            if gateXC r c C q then out q else .error "a check of the module with its own number functions is false"
          else .error "too many functions"
      | l => .error (unansweredMsg l)
  else .error "the gate for numbers of any size rejects the program"

/-- `Route.bigText` from the two programs. -/
def bigTextC (out : VBuilt → Except String String) (r : Route) (p : Cores) : Except String String :=
  let c := p.one.get
  if gateBC c then textBigOf out r true c else if r.spec = 0 then textBigOf out r false c else
    let c₀ := p.zero.get
    textBigOf out r (gateBC c₀) c₀

theorem bigTextC_eq (out : VBuilt → Except String String) (r : Route) (ds : Array (Decl .impure)) :
    bigTextC out r (coresOf r ds) = r.bigText out ds := by
  unfold bigTextC Route.bigText Route.dsGateBig
  dsimp only [coresOf, Thunk.get]
  simp only [gateBC_eq]
  have h : ∀ (g : Bool) (ds' : Array (Decl .impure)), textBigOf out r g (coreOf r.kind ds') =
      if g then
        match emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind with
        | .error e => .error s!"emitter: {e}"
        | .ok C => match unansweredOn r ds' C with
          | .nil => match buildC (bigC r.direct r.natTag r.loops C) with
            | none => .error "buildModule gives no module"
            | some q =>
              if q.C.module.funcs.length < 2 ^ 59 then
                if gateOn r ds' C q then out q else .error "a check of the module with its own number functions is false"
              else .error "too many functions"
          | l => .error (unansweredMsg l)
      else .error "the gate for numbers of any size rejects the program" := by
    intro g ds'
    unfold textBigOf
    simp only [coreOf_out, coreOf_X, gateXC_eq, unansweredX_eq]
  split
  · exact h _ _
  · split
    · exact h _ _
    · exact h _ _

/-- `Route.textBig` from the two programs. -/
def textBigC (r : Route) (p : Cores) : Except String String := bigTextC partText r p

theorem textBigC_eq (r : Route) (ds : Array (Decl .impure)) : textBigC r (coresOf r ds) = r.textBig ds := bigTextC_eq partText r ds

/-- `Route.textWhole` from the two programs. -/
def textWholeC (r : Route) (p : Cores) : Except String String := bigTextC (fun q => checkedText q.C) r p

theorem textWholeC_eq (r : Route) (ds : Array (Decl .impure)) : textWholeC r (coresOf r ds) = r.textWhole ds := bigTextC_eq _ r ds

def textBigF (r : Route) (ds : Array (Decl .impure)) : Except String String := textBigC r (coresOf r ds)
@[csimp] theorem textBig_csimp : @Route.textBig = @textBigF := by funext r ds; exact (textBigC_eq r ds).symm

def dsGateBigF (r : Route) (ds : Array (Decl .impure)) : Array (Decl .impure) × Bool :=
  let p := coresOf r ds
  if gateBC p.one.get then (p.one.get.ds, true) else if r.spec = 0 then (p.one.get.ds, false) else (p.zero.get.ds, gateBC p.zero.get)
@[csimp] theorem dsGateBig_csimp : @Route.dsGateBig = @dsGateBigF := by
  funext r ds
  unfold dsGateBigF Route.dsGateBig
  dsimp only [coresOf, Thunk.get]
  simp only [gateBC_eq]
  rfl

def dsBigF : Route → Array (Decl .impure) → Array (Decl .impure) := unfolded% Route.dsBig []
@[csimp] theorem dsBig_csimp : @Route.dsBig = @dsBigF := rfl

def emitBigF : Route → Array (Decl .impure) → Option (Compiled × VBuilt) := unfolded% Route.emitBig []
@[csimp] theorem emitBig_csimp : @Route.emitBig = @emitBigF := rfl

/-! ## The part of the module that calls Lean's number functions -/

/-- `partOrT` without building the part again. -/
def partOrTF (q : Option VBuilt) (t : String) : String :=
  match q.bind partOf with
  | some q' => match checkedB q'.C q'.b with
    | .ok t' => t'
    | .error _ => t
  | none => t

@[csimp] theorem partOrT_csimp : @partOrT = @partOrTF := by
  funext q t
  unfold partOrT partOrTF
  cases h : q.bind partOf with
  | none => rfl
  | some q' =>
    obtain ⟨p, _, hp⟩ := Option.bind_eq_some_iff.1 h
    dsimp only
    rw [checkedB_eq (partOf_ok hp).2.1]
    cases checkedB q'.C q'.b <;> rfl

/-- The module of `Route.emit` from the gate and the passes. -/
def builtOf (r : Route) (c : Core) : Option VBuilt :=
  match c.out.get with
  | .ok C => if noMulB C then buildC (modD r.direct r.natTag r.loops C) else none
  | .error _ => none

/-- `Route.partOr` from the two programs. -/
def partOrC (r : Route) (p : Cores) (t : String) : String :=
  partOrT (builtOf r (if r.spec = 0 then p.one.get else if gateC r p.one.get then p.one.get else p.zero.get)) t

theorem partOrC_eq (r : Route) (ds : Array (Decl .impure)) (t : String) : partOrC r (coresOf r ds) t = r.partOr ds t := by
  have h : ∀ ds', builtOf r (coreOf r.kind ds') = emitBuildD r.direct r.natTag r.loops r.kind ds' := by
    intro ds'
    unfold builtOf emitBuildD
    rw [coreOf_out]
    generalize emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind = x
    cases x <;> rfl
  unfold partOrC Route.partOr Route.emit Route.ds
  by_cases h0 : r.spec = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact congrArg (partOrT · t) (h _)
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hg : gateC r (coresOf r ds).one.get = r.gateP (r.pureDs ds) := gateC_eq r _
    dsimp only
    by_cases h1 : r.gateP (r.pureDs ds) = true
    · rw [ite_eq_left (hg.trans h1), ite_eq_left h1]
      exact congrArg (partOrT · t) (h _)
    · rw [ite_eq_right (fun e => h1 (hg.symm.trans e)), ite_eq_right h1]
      exact congrArg (partOrT · t) (h _)

/-- `textOf`, then `partOrT` for the same module, which is built once. -/
def smallOf (r : Route) (g : Bool) (c : Core) : Except String String :=
  if g then
    match c.out.get with
    | .ok C =>
      if noMulB C then
        let C' := modD r.direct r.natTag r.loops C
        if C'.module.funcs.length < 2 ^ 59 then
          match buildC C' with
          | some q => match checkedB q.C q.b with
            | .ok t => .ok (partOrT (some q) t)
            | .error m => .error m
          | none => Middle.RouteRR.RcM.checkedText C'
        else .error "too many functions"
      else .error "the module defines the linked multiplication"
    | .error e => .error s!"emitter: {e}"
  else .error "the gate rejects the program"

theorem smallOf_eq (r : Route) (g : Bool) (c : Core) : smallOf r g c = match textOf r g c.out with
    | .ok t => .ok (partOrT (builtOf r c) t)
    | .error m => .error m := by
  unfold smallOf textOf builtOf
  cases g with
  | false => rfl
  | true =>
    simp only [ite_true]
    generalize c.out.get = x
    rcases x with e | C
    · rfl
    · dsimp only
      by_cases h : noMulB C = true
      · simp only [h, ite_true]
        by_cases hl : (modD r.direct r.natTag r.loops C).module.funcs.length < 2 ^ 59
        · rw [ite_eq_left hl, ite_eq_left hl]
          cases hb : buildC (modD r.direct r.natTag r.loops C) with
          | none =>
            dsimp only
            generalize Middle.RouteRR.RcM.checkedText _ = y
            cases y <;> rfl
          | some q =>
            dsimp only
            rw [← checkedB_eq (Middle.RouteRR.RcM.buildC_ok hb).2, (Middle.RouteRR.RcM.buildC_ok hb).1]
        · rw [ite_eq_right hl, ite_eq_right hl]
      · rw [ite_eq_right h, ite_eq_right h]

/-- `textC`, then `partOrC`, with one gate and one build. -/
def textPartC (r : Route) (p : Cores) : Except String String :=
  let c := p.one.get
  if gateC r c then smallOf r true c else if r.spec = 0 then smallOf r false c else
    let c₀ := p.zero.get
    smallOf r (gateC r c₀) c₀

theorem textPartC_eq (r : Route) (p : Cores) : textPartC r p = match textC r p with
    | .ok t => .ok (partOrC r p t)
    | .error m => .error m := by
  unfold textPartC textC partOrC
  dsimp only
  by_cases h : gateC r p.one.get = true
  · simp only [h, ite_true, ite_self, smallOf_eq]
  · by_cases h0 : r.spec = 0
    · simp only [ite_eq_right h, ite_eq_left h0, smallOf_eq]
    · simp only [ite_eq_right h, ite_eq_right h0, smallOf_eq]

end Middle.Inline.Hyd.Fast
