import Middle.Inline.Accept.Few
import Middle.Inline.Accept.Scoped

/-!
# When the text is that of the module with its own number functions

`emit` takes this module (`o.big = true`) if the program has the class and these hold of the module: `buildModule` gives a module (`Builds`) with fewer than `2^59`
functions, the model of the conclusion answers every name that is called (`unanswered`), the text has the shapes of `gateT`, no function has the name of an own one
(`ownFreeB`), and both readers take the printed text back (`printableB`, `ReadBack`).

`Route.textBig` also asks that the part agrees with the whole (`partOf`), which is a theorem here (`Checks.part_same`).

* `Builds`, `ReadBack`: the two halves of `checkedText`. `Builds` speaks about a total function of Lean. **`ReadBack` is the only half about VeIR's parser**, which has no
  equations in Lean.
* `BigOK`: what is asked of the built module, for the program after the passes, with `unanswered`. `Printed`: what is asked of the module that is printed.
* **`emit_big`**: `emit` gives a text with `o.big = true`, from the class, `BigOK` and `Printed`. `BigFront.lean` proves `BigOK` and that the part is built.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.Loop
open Middle.Inline.Hyd Middle.Inline.Big Middle.Inline.Dir
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildModule checkedText moduleDiff)

namespace Middle.Inline.Accept

/-! ## The two halves of `checkedText` -/

/-- `buildModule` gives a module. -/
def Builds (C : Compiled) : Prop := ∃ b, buildModule C.module = some b

/-- **VeIR's parser reads the printed text of the module `C`, and what it reads is the built module.** The parser is made of `partial` functions, so this is no theorem but
a check that the compiler runs. -/
def ReadBack (C : Compiled) : Prop := ∀ b, buildModule C.module = some b →
  ∃ c mop, PureVeirTest.VeirCheck.parseModule C.module.print = .ok (c, mop) ∧ moduleDiff c mop b.ctx b.mop = none

/-- **`checkedText` accepts exactly if both hold.** -/
theorem checkedText_iff {C : Compiled} : (∃ t, checkedText C = .ok t) ↔ Builds C ∧ ReadBack C := by
  constructor
  · rintro ⟨t, h⟩
    unfold checkedText at h
    dsimp only at h
    split at h
    · rename_i c mop b hp hb
      split at h
      · rename_i hd
        refine ⟨⟨b, hb⟩, fun b' hb' => ⟨c, mop, hp, ?_⟩⟩
        rw [hb] at hb'
        cases hb'
        exact hd
      · cases h
    · cases h
    · cases h
  · rintro ⟨⟨b, hb⟩, hr⟩
    obtain ⟨c, mop, hp, hd⟩ := hr b hb
    refine ⟨C.module.print, ?_⟩
    unfold checkedText
    dsimp only
    rw [hp, hb]
    dsimp only
    rw [hd]

theorem checkedText_of {C : Compiled} (hb : Builds C) (hr : ReadBack C) : ∃ t, checkedText C = .ok t := checkedText_iff.2 ⟨hb, hr⟩

/-! ## The module for numbers of any size -/

/-- **What holds of the whole module**, for the program `ds'` that the emitter gets and its output `C`: `q` is the built module. -/
structure BigOK (r : Route) (ds' : Array (Decl .impure)) (C : Compiled) (q : VBuilt) : Prop where
  answered : unansweredOn r ds' C = List.nil
  built : buildC (bigC r.direct r.natTag r.loops C) = some q
  few : q.C.module.funcs.length < 2 ^ 59
  shapes : moduleB r ds' C q = true
  /-- No emitted function with a body has the name of an own function (`gateT` asks for it). -/
  free : Checks.ownFreeB (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) = true

variable {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt}

/-- What the route writes for a program of the class. -/
theorem bigText_of (hp : r.kind.projB = true) (h : classB r.natTag (r.pureDs ds) = true)
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs (r.pureDs ds)) r.kind = .ok C) (hB : BigOK r (r.pureDs ds) C q) (out : VBuilt → Except String String) :
    r.bigText out ds = out q := by
  obtain ⟨C', hC', e⟩ := Route.bigText_class (ds := ds) out hp h
  rw [hC] at hC'
  cases hC'
  rw [e, hB.answered]
  dsimp only
  rw [hB.built]
  dsimp only
  simp only [hB.few, hB.shapes, ite_true]

/-- What is asked of the module that is printed: without the option `io` that is the part of `q` that a run can reach, with it the whole module `q`. The total
reader takes its text back (`printableB`, computed; `emit` asks for it, `big_printable`), and VeIR's parser does (`ReadBack`). -/
def Printed (c : Hydropus.Config) (q : VBuilt) : Prop :=
  if c.io = .none then ∃ q', buildC (partC q.C) = some q' ∧ Hydropus.Print.printableB q'.C.module = true ∧ ReadBack q'.C
  else Hydropus.Print.printableB q.C.module = true ∧ ReadBack q.C

/-- **What `whole` says, for every output with `o.big = true`**: the text is the whole module exactly if a driver calls it (option `io`), and else the part that a run of
the entry can reach. So `whole` depends on the options alone, and no theorem with the conclusion `o.big = true` has to name it. The two cases have different theorems on
the text (`Output.Correct`: `CorrectBig`, `CorrectPart`). -/
theorem whole_iff {c : Hydropus.Config} {o : Hydropus.Output} (h : Hydropus.emit c ds = .ok o) (hb : o.big = true) : o.whole = true ↔ c.io ≠ .none := by
  refine ⟨fun hw hio => ?_, fun hio => Hydropus.emit_whole hio h hb⟩
  unfold Hydropus.emit at h
  dsimp only at h
  split at h
  · rename_i o' h'
    cases h
    unfold Hydropus.emitWith at h'
    rw [ite_eq_left hio] at h'
    split at h'
    · split at h'
      · cases h'; cases hw
      · rw [(Hydropus.emitSmall_ok h').2.2.1] at hb; cases hb
      · rw [(Hydropus.emitSmall_ok h').2.2.1] at hb; cases hb
    · rw [(Hydropus.emitSmall_ok h').2.2.1] at hb; cases hb
  · cases h

/-- **A text with `o.big = true` is that of a printable module**: so the premise `printableB` of `Printed` cannot be left out. -/
theorem big_printable {c : Hydropus.Config} {o : Hydropus.Output} (h : Hydropus.emit c ds = .ok o) (hb : o.big = true) :
    ∃ C q, c.route.emitBig ds = some (C, q) ∧ if o.whole then Hydropus.Print.printableB q.C.module = true else
      ∃ q', buildC (partC q.C) = some q' ∧ Hydropus.Print.printableB q'.C.module = true := by
  have hp : ∀ {q : VBuilt} {t : String}, Checks.printT q = .ok t → Hydropus.Print.printableB q.C.module = true := by
    intro q t ht
    unfold Checks.printT at ht
    split at ht
    · assumption
    · cases ht
  obtain ⟨-, ⟨-, hw, -, ht⟩ | ⟨-, hw, -, ht⟩ | ⟨-, hs, -⟩⟩ := Hydropus.emit_ok h
  · obtain ⟨-, C, q, hq, -, -, ht⟩ := Checks.bigTextT_ok ht
    refine ⟨C, q, hq, ?_⟩
    rw [hw]
    split at ht
    · cases ht
    · rename_i q' hq'
      exact ⟨q', hq', hp ht⟩
  · obtain ⟨-, C, q, hq, -, -, ht⟩ := Checks.bigTextT_ok ht
    refine ⟨C, q, hq, ?_⟩
    rw [hw]
    exact hp ht
  · rw [hs] at hb; cases hb

/-- What `printTC` answers for a built module that both readers take back. -/
theorem printTC_of {q : VBuilt} (hb : buildModule q.C.module = some q.b) (hp : Hydropus.Print.printableB q.C.module = true) (hR : ReadBack q.C) :
    Checks.printTC q = .ok (q.C.module.print, true) := by
  obtain ⟨t, ht⟩ := checkedText_of ⟨_, hb⟩ hR
  refine (Checks.printTC_ok hb).2 ⟨?_, ((Checks.checkedText_iff _ _).1 ht).2.symm⟩
  unfold Checks.printT
  rw [ite_eq_left hp]

/-- **The code generator writes the module for numbers of any size.** -/
theorem emit_big {c : Hydropus.Config} (hn : c.numbers = .any) (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs (c.route.pureDs ds)) c.route.kind = .ok C) (hB : BigOK c.route (c.route.pureDs ds) C q)
    (hR : Printed c q) :∃ o, Hydropus.emit c ds = .ok o ∧ o.big = true := by
  have hp := route_projB c
  have hds : c.route.dsBig ds = c.route.pureDs ds := class_dsBig hp h
  have hk : Middle.Inline.Tag.rcCheckB c.route.kind (c.route.dsBig ds) = true := by rw [hds]; exact class_gate hp h
  have hq : c.route.emitBig ds = some (C, q) := by
    unfold Route.emitBig
    rw [hds, hC]
    dsimp only
    rw [hB.built]
    rfl
  have hM : gateM c.route ds C q = true := by
    unfold gateM
    rw [hds, class_gateOn hp h]
    exact hB.shapes
  have hg := Checks.gateT_of_gateM hq hM hB.free
  have hu : unansweredOn c.route (c.route.dsBig ds) C = List.nil := by rw [hds]; exact hB.answered
  have hw : ∃ o, Hydropus.emitWith c ds (Fast.coresOf c.route ds) = .ok o ∧ o.big = true := by
    unfold Hydropus.emitWith
    rw [ite_eq_left hn]
    by_cases hio : c.io = .none
    · unfold Printed at hR
      rw [ite_eq_left hio] at hR
      obtain ⟨q', hq', hP, hR⟩ := hR
      have h1 : Checks.textTC c.route (Fast.coresOf c.route ds) = .ok (q'.C.module.print, true) :=
        Checks.bigOutC_ok.2 ⟨hk, C, q, hq, hu, hB.few, hg, by rw [hq']; exact printTC_of (Middle.RouteRR.RcM.buildC_ok hq').2 hP hR⟩
      rw [ite_eq_left hio, h1]
      exact ⟨_, rfl, rfl⟩
    · unfold Printed at hR
      rw [ite_eq_right hio] at hR
      have h1 : Checks.textWholeTC c.route (Fast.coresOf c.route ds) = .ok (q.C.module.print, true) :=
        Checks.bigOutC_ok.2 ⟨hk, C, q, hq, hu, hB.few, hg, printTC_of (Middle.RouteRR.RcM.buildC_ok hB.built).2 hR.1 hR.2⟩
      rw [ite_eq_right hio, h1]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨o, h1, h2⟩ := hw
  refine ⟨o, ?_, h2⟩
  unfold Hydropus.emit
  dsimp only
  rw [h1]

end Middle.Inline.Accept
