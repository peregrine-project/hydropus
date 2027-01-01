import Middle.Inline.Big.Returns
import PureVeir.Proof.Gate.EmitProg
import PureVeir.Proof.Gate.ArrCode
import PureVeir.Proof.Gate.TextOk
import Middle.Inline.Hyd.Fast.TypeEnv

/-!
# The checks that follow from the class of the λpure program

`classB on ds` is a check of the λpure program `ds` alone, before the passes of the emitter: typed code, a `match` with distinct alternatives, names whose
symbols do not collide, a main function without parameters, jumps to join points in scope with their number of arguments, and bounds on sizes
(pure-veir's `classR`, `jarS`, `natS`, `tagsS`).

For a program of the class

* `class_gate`: the gate `rcCheckB` accepts;
* `class_emits`: the emitter gives a module;
* `class_gateOn`: of the checks `gateOn` of the emitted module only `moduleB` is left. It compares the built module with the emitted functions: the linked
  names have no body, and the shapes of the functions are those of the text;
* `class_dsBig`: the route takes the program with the copies, so it does not go back to the one without them.

`Route.correctPart_class`, `Route.correctBig_class`, `Route.returnsPart_class`: the end theorems with these premises only.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Big

open Middle.Inline.Hyd Middle.Inline.Dir
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR fuelR rcCheckR0)
open PureVeir.Proof.RcMain.Gate (classR jarS natS tagsS)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-- The program of which the class speaks: the front's program with its wrappers, in which a closure takes one argument at a time. The emitter gets it
with distinct names of variables (`srcDs_uq`). -/
def srcA (ds : Array (Decl .impure)) : List (Decl .impure) := Uniq.apP (wrapDs ds)

theorem srcDs_uq (ds : Array (Decl .impure)) : srcDs ds = Uniq.uqP (srcA ds) := rfl

/-- **The class of λpure programs.** `on`: the functions on `Nat` compute on tagged words. -/
def classB (on : Bool) (ds : Array (Decl .impure)) : Bool :=
  let S := srcA ds
  classR LcnfProof.PassB.mainName S && jarS LcnfProof.PassB.mainName S && natS on LcnfProof.PassB.mainName S && tagsS LcnfProof.PassB.mainName S

/-- The variable of the erased arguments is not one of the pass that makes the names distinct. -/
theorem fresh_eV : Gate.freshE eV = true := by decide +kernel

variable {on lp : Bool} {K : Kd} {ds : Array (Decl .impure)}

theorem classB_parts (h : classB on ds = true) :
    classR LcnfProof.PassB.mainName (srcA ds) = true ∧ jarS LcnfProof.PassB.mainName (srcA ds) = true ∧
      natS on LcnfProof.PassB.mainName (srcA ds) = true ∧ tagsS LcnfProof.PassB.mainName (srcA ds) = true := by
  unfold classB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The class with the condition of the tagged words is the smaller one. -/
theorem classB_on (h : classB true ds = true) : classB on ds = true := by
  cases on with
  | true => exact h
  | false =>
    obtain ⟨h1, h2, -, h4⟩ := classB_parts h
    unfold classB
    simp only [h1, h2, h4, natS, Bool.not_false, Bool.true_or, Bool.and_true]

/-- The checks of the functions without tagged words and jumps are those of `rcOutL` with both flags off. -/
theorem outR_of_outL {root : Name} {X : Cnt} (h : rcOutL false false false (tableGR root X) = true) : rcOutR root X = true := by
  have h1 : loopT false (tableGR root X) = tableGR root X := by simp [loopT, loopFnIf]
  have h2 : tableLT false false false (tableGR root X) = tableIR root X := by
    simp [tableLT, tableLA, h1, PureVeir.Proof.RcTag.tagT_off, tableIR, PureVeir.Proof.Arena.alcFn]
  unfold rcOutL at h
  rw [h1, h2] at h
  simp only [Bool.and_eq_true] at h
  unfold rcOutR
  simp only [Bool.and_eq_true]
  exact ⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩

/-- **The emitter succeeds on every program of the class.** -/
theorem class_emits (hp : K.projB = true) (h : classB on ds = true) : ∃ C, emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C :=
  Gate.classR_emits hp fresh_eV (classB_parts h).1 (classB_parts h).2.1

/-- **The gate accepts every program of the class.** -/
theorem class_gate (hp : K.projB = true) (h : classB on ds = true) : Middle.Inline.Tag.rcCheckB K ds = true := by
  obtain ⟨h1, h2, -, -⟩ := classB_parts h
  have h3 := Gate.classR_accepts (K := K) (fc := fuelR (cntR K ds)) hp fresh_eV h1 (Nat.le_refl _)
  obtain ⟨C, -⟩ := class_emits hp h
  have h4 := (Gate.classR_text (e := eV) (K := K) (on := false) (lp := false) hp fresh_eV h1 h2 rfl false C).2
  show (rcCheckR (fuelR (cntR K ds)) eV LcnfProof.PassB.mainName (srcDs ds) (cntR K ds) && rcOutR LcnfProof.PassB.mainName (cntR K ds)) = true
  rw [Bool.and_eq_true]
  exact ⟨h3, outR_of_outL h4⟩

/-- **The checks of the built module**: the linked names have no body, and the shapes of the functions are those of the emitted text. -/
def moduleB (r : Route) (ds' : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : Bool :=
  linkedB q && NumAlloc.ownShapesB (bare q) E2E.Tm &&
    rcParsedL (bare q) E2E.Tm false r.natTag r.loops (tableOn r ds' C)
      (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C)))

/-- **For a program of the class `gateOn` is `moduleB`.** -/
theorem class_gateOn {r : Route} (hp : r.kind.projB = true) (h : classB r.natTag ds = true) (C : Compiled) (q : VBuilt) :
    gateOn r ds C q = moduleB r ds C q := by
  obtain ⟨h1, h2, h3, h4⟩ := classB_parts h
  have h5 := Gate.classR_text (e := eV) (K := r.kind) (on := r.natTag) (lp := r.loops) hp fresh_eV h1 h2 h3 r.direct C
  have h6 : Free.Reu.tagsRB (cntR r.kind ds).dr = true := Gate.classR_tags (e := eV) (K := r.kind) hp fresh_eV h1 h4
  have h7 : loopChk r.loops (tableOn r ds C) = true := h5.1
  have h8 : rcOutL false r.natTag r.loops (tableOn r ds C) = true := h5.2
  unfold gateOn moduleB
  simp only [h6, h7, h8, Bool.and_true]

/-- **The route takes the program with the copies if it is of the class.** -/
theorem class_dsBig {r : Route} (hp : r.kind.projB = true) (h : classB on (r.pureDs ds) = true) : r.dsBig ds = r.pureDs ds := by
  unfold Route.dsBig Route.dsGateBig
  simp only [class_gate hp h, ite_true]

/-! ## The end theorems -/

variable {r : Route} {C : Compiled} {q q' : VBuilt} {n : Nat}

/-- **`Route.correctBig` for a program of the class**: no check of the counted program or of the text is left. -/
theorem _root_.Middle.Inline.Hyd.Route.correctBig_class (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hp : r.kind.projB = true)
    (h : classB r.natTag (r.pureDs ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : moduleB r (r.pureDs ds) C q = true) :
    r.CorrectBig ds C q n := by
  have e := class_dsBig (ds := ds) hp h
  refine Route.correctBig hm hw (by rw [e]; exact class_gate hp h) hq hl ?_
  unfold gateM
  rw [e, class_gateOn hp h]
  exact hg

/-- **`Route.correctPart` for a program of the class.** What is left: the checks `moduleB` of the built module, and `partOf`, the check of the linker. -/
theorem _root_.Middle.Inline.Hyd.Route.correctPart_class (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hp : r.kind.projB = true)
    (h : classB r.natTag (r.pureDs ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : moduleB r (r.pureDs ds) C q = true)
    (hu : partOf q = some q') : r.CorrectPart ds C q q' n := by
  have e := class_dsBig (ds := ds) hp h
  refine Route.correctPart hm hw (by rw [e]; exact class_gate hp h) hq hl ?_ hu
  unfold gateM
  rw [e, class_gateOn hp h]
  exact hg

/-- **`Route.returnsPart` for a program of the class.** -/
theorem _root_.Middle.Inline.Hyd.Route.returnsPart_class (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hp : r.kind.projB = true) (h : classB r.natTag (r.pureDs ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : moduleB r (r.pureDs ds) C q = true) (hu : partOf q = some q') : r.ReturnsPart ds q q' n := by
  have e := class_dsBig (ds := ds) hp h
  refine Route.returnsPart hd hm hw (by rw [e]; exact class_gate hp h) hq hl ?_ hu
  unfold gateM
  rw [e, class_gateOn hp h]
  exact hg

/-- **For a program of the class the compiler refuses only for the built module**: `buildModule` gives none, a name is not answered by the model, the
module has `2^59` functions, or `moduleB` or `out` fails. -/
theorem _root_.Middle.Inline.Hyd.Route.bigText_class (out : VBuilt → Except String String) (hp : r.kind.projB = true)
    (h : classB r.natTag (r.pureDs ds) = true) : ∃ C, emitR eV LcnfProof.PassB.mainName (srcDs (r.pureDs ds)) r.kind = .ok C ∧
      r.bigText out ds = match unansweredOn r (r.pureDs ds) C with
        | .nil => match buildC (bigC r.direct r.natTag r.loops C) with
          | none => .error "buildModule gives no module"
          | some q =>
            if q.C.module.funcs.length < 2 ^ 59 then
              if moduleB r (r.pureDs ds) C q then out q else .error "a check of the module with its own number functions is false"
            else .error "too many functions"
        | l => .error (unansweredMsg l) := by
  obtain ⟨C, hC⟩ := class_emits (K := r.kind) hp h
  refine ⟨C, hC, ?_⟩
  have e : r.dsGateBig ds = (r.pureDs ds, true) := by
    unfold Route.dsGateBig
    simp only [class_gate hp h, ite_true]
  unfold Route.bigText
  simp only [e, hC, ite_true, class_gateOn hp h]
  rfl

end Middle.Inline.Big
