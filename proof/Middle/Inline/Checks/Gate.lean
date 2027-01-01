import Middle.Inline.Checks.Part
import Middle.Inline.Checks.ShapedBig
import Middle.Inline.Checks.ShapedFront
import Middle.Inline.Checks.Text

/-!
# The end theorems without a check on a built module

`gateT` is the gate that remains: it reads the list of the emitted functions, no built module and no text. The shapes and the part are theorems.

* `correctBig_shaped`, `correctPart_shaped`: `Route.correctBig` and `Route.correctPart` with `gateT` for `gateM`; the part only has to build.
* `textT`, `textT_correct`: the text of the part, and the conclusion of `Route.textBig_correct`. The total reader with the builder gives from the text the
  module that the theorem is about.
* `textWholeT`, `textWholeT_correct`: the same for the text of the whole module, for a driver that calls more of its functions.
* `gateT_of_gateM`: the new gate accepts what `gateM` accepts, if the names of the own functions are free. `textT_of_textBig` and `textWholeT_of_textWhole`:
  under this condition and `printableB`, every text of the route is a text here.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM
open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Impure PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.NumAlloc PureVeir.Proof.Arena PureVeir.Proof.RcTag
open PureVeir.Proof.Mpn (KernelRuns kernelNames)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open Middle.Inline.Big

namespace Middle.Inline.Checks

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

open Middle.Inline.Hyd
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC buildC_ok)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.RouteRR.RcR (cntR)
open PureVeir.Proof.Used (keptO)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

/-! ## The gate -/

/-- **The gate that remains.** It reads the list of the emitted functions only, no built module and no text. -/
def gateT (r : Route) (ds : Array (Decl .impure)) (C : Compiled) : Bool :=
  let t := tableB r ds C
  linkedL (bigC r.direct r.natTag r.loops C) && loopChk r.loops t && rcOutL false r.natTag r.loops t &&
    tagsRB (cntR r.kind (r.dsBig ds)).dr &&
    ownFreeB (arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C)))

theorem emitBig_built {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) :
    q.C = bigC r.direct r.natTag r.loops C ∧ buildModule q.C.module = some q.b := by
  unfold Route.emitBig at hq
  split at hq
  · obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1 hq
    cases e
    exact buildC_ok hq'
  · cases hq

theorem gateT_linked {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q))
    (hg : gateT r ds C = true) : linkedB q = true := by
  obtain ⟨h1, h2⟩ := emitBig_built hq
  simp only [gateT, Bool.and_eq_true] at hg
  exact linkedB_of h2 (by rw [h1]; exact hg.1.1.1.1)

/-- The shapes of the whole module, with any linked side. -/
theorem shapes_of_gate {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt}
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hg : gateT r ds C = true)
    {M : ModuleEnv q.b.ctx} (hM : M.functions = q.b.functions) :
    OwnShapedT M Tm ∧ ∀ fuel, RcBlink.RcShapedN M Tm (fueled fuel (tableLT false r.natTag r.loops (tableB r ds C))) := by
  obtain ⟨h1, h2⟩ := emitBig_built hq
  have h2' := h2
  rw [h1] at h2'
  simp only [gateT, Bool.and_eq_true] at hg
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  simp only [rcCheckR, Bool.and_eq_true] at h0
  exact ⟨own_shaped h2' hM, shaped_big h2' hM rfl h0.1.2 (emitBig_emitR hq) hg.2 hg.1.1.1.2 hg.1.1.2⟩

/-! ## The whole module -/

/-- **`Route.correctBig` without the shape checks.** -/
theorem correctBig_shaped {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : gateT r ds C = true) : r.CorrectBig ds C q n := by
  intro L μ hμ
  obtain ⟨k, hr⟩ := source_run hm hw hk
  obtain ⟨s1, s2⟩ := shapes_of_gate hk hq hg (M := q.M L.rt) rfl
  have P := facts hq hl (gateT_linked hq hg) 0 L
  obtain ⟨m1, m2, m3⟩ := start_facts hq hl L hμ
  simp only [gateT, Bool.and_eq_true] at hg
  exact rcFrontP_shaped (d := r.direct) (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩ P.handlers P.numHandlers s1 P.kernels rfl
    (Middle.RouteRR.RcR.rcCheckR0_parts hk).1 P.emitted hg.1.1.1.2 hg.1.1.2 s2 hg.1.2 hr m1 m2 m3

/-! ## The part -/

/-- The contracts of the kernels that the part keeps: `PartLink.keptK` from `UsedP`. -/
theorem keptK' {K : List ByteArray} (L : PartLink K) {q q' : VBuilt} (h : UsedP K (bare q) (bare q')) (hg : linkedB q = true) :
    KernelRuns (keptO K (interpretSym (L.M q'))) := by
  have hm : KernelRuns PureVeir.Proof.Mpn.kernelOracle := PureVeir.Proof.Mpn.kernelOracle_models.runs
  have hk : ∀ n ∈ kernelNames, keptO K (interpretSym (L.M q')) (sym n) = L.kernels (sym n) ∨
      keptO K (interpretSym (L.M q')) (sym n) = PureVeir.Proof.Mpn.kernelOracle (sym n) := fun n hn => by
    unfold keptO
    split
    · rename_i hs
      refine .inl (funext fun a => funext fun m => interpretSym_eq_external _ ?_ (L.linked n hn hs) a m)
      exact (fun_iffP h hs).1 (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn])))
    · exact .inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hk PureVeir.Proof.Mpn.addName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.add, hm.add]
  · rcases hk PureVeir.Proof.Mpn.subName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.sub, hm.sub]
  · rcases hk PureVeir.Proof.Mpn.mulName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.mul, hm.mul]
  · rcases hk PureVeir.Proof.Mpn.andName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.and, hm.and]
  · rcases hk PureVeir.Proof.Mpn.iorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.ior, hm.ior]
  · rcases hk PureVeir.Proof.Mpn.xorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.xor, hm.xor]
  · rcases hk PureVeir.Proof.Mpn.shiftName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.shift, hm.shift]

/-- The linked functions of `linkedB` contain those of `extsB`. -/
theorem extsB_of_linked {q : VBuilt} (h : linkedB q = true) : Used.extsB (bare q) = true := by
  have h' : (("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: PureVeir.Proof.Mpn.kernelNames) ++
      PureVeir.Proof.Mpn.Cnt.arrKernels).all (fun n => (q.b.functions[sym n]?).isNone) = true := h
  rw [List.all_append, Bool.and_eq_true] at h'
  exact h'.1

/-- **`Route.correctPart` without the shape checks and without `partB`**: the part only has to build. -/
theorem correctPart_shaped {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : gateT r ds C = true) (hq' : buildC (partC q.C) = some q') :
    r.CorrectPart ds C q q' n := by
  intro L μ hμ
  obtain ⟨k, hr⟩ := source_run hm hw hk
  obtain ⟨s1, s2⟩ := shapes_of_gate hk hq hg (M := Used.wholeP (partNames q.C) (bare q) (L.M q')) rfl
  obtain ⟨hC', hb'⟩ := buildC_ok hq'
  have hlk := gateT_linked hq hg
  have hb'' : buildModule (pruneMod partRoots q.C.module) = some q'.b := by rw [hC'] at hb'; exact hb'
  have hU : UsedP (partNames q.C) (bare q) (L.M q') := part_same (emitBig_built hq).2 hb''
  have hU' : UsedP (partNames q.C) (bare q) (bare q') := part_same (emitBig_built hq).2 hb''
  have hO : Used.onlyB (partNames q.C) (L.M q') = true := part_onlyB hb''
  have hroot : E2E.rootSym ∈ partNames q.C :=
    List.mem_map.2 ⟨mangle (nameStr LcnfProof.PassB.mainName), usedNames_roots partRoots _ _ (by simp [partRoots]), rfl⟩
  have hbase : ∀ l, (L.m₀ q' l).nextBase < 2 ^ 64 := by
    intro l
    have h1 := Middle.RouteRR.RcM.build_nextBase hb' (M := L.M q') rfl rfl l
    have h2 : q'.C.module.funcs.length ≤ q.C.module.funcs.length := by rw [hC']; exact List.length_filter_le _ _
    unfold FewFuncs at hl
    show (MemoryState.ofModule (L.M q') l).nextBase < 2 ^ 64
    omega
  obtain ⟨m1, m2, m3, m4⟩ := hμ.facts hbase hO
  simp only [gateT, Bool.and_eq_true] at hg
  have hx : Used.extsB (bare q) = true := extsB_of_linked hlk
  have w1 := Used.whole_rc (K := partNames q.C) (M := bare q) (M' := L.M q') hx (L.keptP q').alloc (L.keptP q').free
  have w2 := Used.whole_num (al := pgAlloc) (fr := pgFreeModel) (K := partNames q.C) (M := bare q) (M' := L.M q') hx (L.keptN q').alloc
    (L.keptN q').free
  have w3 := whole_runsP (al := pgAlloc) (fr := pgFreeModel) hU hx (keptK' L hU' hlk)
  have key := rcFrontP_shaped (d := r.direct) (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩ w1 w2 s1 w3 rfl
    (Middle.RouteRR.RcR.rcCheckR0_parts hk).1 (emitBig_emitR hq) hg.1.1.1.2 hg.1.1.2 s2 hg.1.2 hr m1 m2 m3
  exact key.imp_left (part_runP hU hroot m4)

/-! ## The text -/

/-- What `out` gives for the module with its own number functions, only after the gate, and only if the model of the conclusion answers each name that the
program can call (`unansweredOn`), as `Route.bigText` asks. -/
def bigTextT (out : VBuilt → Except String String) (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  if Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) then
    match r.emitBig ds with
    | none => .error "no module"
    | some (C, q) => match unansweredOn r (r.dsBig ds) C with
      | .nil => if q.C.module.funcs.length < 2 ^ 59 ∧ gateT r ds C = true then out q else .error "gate"
      | l => .error (unansweredMsg l)
  else .error "gate"

/-- The text of a module that the total reader reads. -/
def printT (q : VBuilt) : Except String String :=
  if Hydropus.Print.printableB q.C.module then .ok q.C.module.print else .error "not printable"

/-- **The text of the part, without VeIR's parser and without a computation on the built modules.** -/
def textT (r : Route) (ds : Array (Decl .impure)) : Except String String :=
  bigTextT (fun q => match buildC (partC q.C) with
    | none => .error "the part does not build"
    | some q' => printT q') r ds

/-- **The text of the whole module**, in the same way. -/
def textWholeT (r : Route) (ds : Array (Decl .impure)) : Except String String := bigTextT printT r ds

theorem bigTextT_ok {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : bigTextT out r ds = .ok txt) :
    Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true ∧
      ∃ C q, r.emitBig ds = some (C, q) ∧ FewFuncs q ∧ gateT r ds C = true ∧ out q = .ok txt := by
  unfold bigTextT at h
  split at h
  · rename_i hk
    split at h
    · cases h
    · rename_i C q hq
      split at h
      · split at h
        · rename_i hg
          exact ⟨hk, C, q, hq, hg.1, hg.2, h⟩
        · cases h
      · cases h
  · cases h

/-- **No name that a written text can call is unknown to the model of its theorem.** -/
theorem bigTextT_answered {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : bigTextT out r ds = .ok txt) {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) : unansweredOn r (r.dsBig ds) C = List.nil := by
  unfold bigTextT at h
  rw [hq] at h
  split at h
  · dsimp only at h
    split at h
    · assumption
    · cases h
  · cases h

/-- **The model of the conclusion answers each name that the functions of a written text can call** (`Route.bigText_answers`): so its failure is one of the
allocator, of a kernel, or of a count, and never that it lacks the function. -/
theorem bigTextT_answers {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : bigTextT out r ds = .ok txt) {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) {s : String}
    (hs : s ∈ calledNames (tableLT false r.natTag r.loops (tableB r ds C))) : Answers (tableLT false r.natTag r.loops (tableB r ds C)) s :=
  answers_of_nil (bigTextT_answered h hq) hs

/-- What `Route.bigText` has passed holds the check too. -/
theorem answered_of_bigText {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String}
    (h : r.bigText out ds = .ok txt) {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) : unansweredOn r (r.dsBig ds) C = List.nil := by
  have hC := emitBig_emitR hq
  unfold Route.bigText at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i C' hC'
      split at h
      · rename_i hu
        obtain rfl : C' = C := Except.ok.inj (hC'.symm.trans hC)
        exact hu
      · cases h
  · cases h

/-- **A printed text determines the module**: the total reader, then the builder, gives it back. -/
theorem printT_ok {q : VBuilt} {txt : String} (hb : buildModule q.C.module = some q.b) (h : printT q = .ok txt) :
    txt = q.C.module.print ∧ (Hydropus.Print.readMlir txt).bind buildModule = some q.b := by
  unfold printT at h
  split at h
  · rename_i hp
    cases h
    exact ⟨rfl, (text_reads _ hp).trans hb⟩
  · cases h

/-- **The theorem of a written text**: the conclusion of `Route.textBig_correct`, and the total reader with the builder gives from the text the
module `q'` that the theorem is about. That VeIR's own parser gives this module is `veirReads q'.C`, a check apart. -/
theorem textT_correct {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (h : textT r ds = .ok txt) : ∃ C q q', r.emitBig ds = some (C, q) ∧ buildC (partC q.C) = some q' ∧ txt = q'.C.module.print ∧
      (Hydropus.Print.readMlir txt).bind buildModule = some q'.b ∧ r.CorrectPart ds C q q' n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := bigTextT_ok h
  split at ht
  · cases ht
  · rename_i q' hq'
    obtain ⟨h1, h2⟩ := printT_ok (buildC_ok hq').2 ht
    exact ⟨C, q, q', hq, hq', h1, h2, correctPart_shaped hm hw hk hq hl hg hq'⟩

/-- **The theorem of a written text of the whole module**: the conclusion of `Route.textWhole_correct`, and the total reader with the builder gives from the
text the module `q` that the theorem is about. -/
theorem textWholeT_correct {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (h : textWholeT r ds = .ok txt) : ∃ C q, r.emitBig ds = some (C, q) ∧ txt = q.C.module.print ∧
      (Hydropus.Print.readMlir txt).bind buildModule = some q.b ∧ r.CorrectBig ds C q n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := bigTextT_ok h
  obtain ⟨h1, h2⟩ := printT_ok (emitBig_built hq).2 ht
  exact ⟨C, q, hq, h1, h2, correctBig_shaped hm hw hk hq hl hg⟩

/-! ## No program is lost -/

/-- **The new gate accepts what the old one accepts**, if the own names are free. -/
theorem gateT_of_gateM {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q))
    (hg : gateM r ds C q = true)
    (hn : ownFreeB (arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) = true) : gateT r ds C = true := by
  obtain ⟨h1, h2⟩ := emitBig_built hq
  simp only [gateM, gateOn, Bool.and_eq_true] at hg
  simp only [gateT, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hg.1.1.1.2⟩, hg.1.1.2⟩, hg.2⟩, hn⟩
  rw [← h1]
  refine List.all_eq_true.2 fun n hn => List.all_eq_true.2 fun f hf => ?_
  have h3 := (built_none_iff h2 n).1 (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg.1.1.1.1.1 n hn)) f hf
  by_cases he : f.name = n
  · simp [h3 he]
  · simp [he]

/-- The own names are free in what the emitter gives for `ds`. -/
def OwnFree (r : Route) (ds : Array (Decl .impure)) : Prop := ∀ C q, r.emitBig ds = some (C, q) →
  ownFreeB (arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) = true

/-- **Every text of the whole module is a text here**, if the own names are free and the module is printable. -/
theorem textWholeT_of_textWhole {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : r.textWhole ds = .ok txt) (hn : OwnFree r ds)
    (hp : ∀ C q, r.emitBig ds = some (C, q) → Hydropus.Print.printableB q.C.module = true) : textWholeT r ds = .ok txt := by
  have ha := @answered_of_bigText _ _ _ _ h
  obtain ⟨hk, C, q, hq, hl, hg, rfl⟩ := Route.textWhole_ok h
  have hl' : q.C.module.funcs.length < 2 ^ 59 := hl
  simpa [textWholeT, bigTextT, printT, hk, hq, ha hq, gateT_of_gateM hq hg (hn C q hq), hp C q hq] using hl'

/-- **Every text of the part is a text here**, if the own names are free and the part is printable. -/
theorem textT_of_textBig {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : r.textBig ds = .ok txt) (hn : OwnFree r ds)
    (hp : ∀ C q, r.emitBig ds = some (C, q) → Hydropus.Print.printableB (partC q.C).module = true) : textT r ds = .ok txt := by
  have ha := @answered_of_bigText _ _ _ _ h
  obtain ⟨hk, C, q, q', hq, hl, hg, hu, rfl⟩ := Route.textBig_ok h
  have hl' : q.C.module.funcs.length < 2 ^ 59 := hl
  have hb : buildC (partC q.C) = some q' := by
    unfold partOf at hu
    split at hu
    · rename_i q₁ h1
      split at hu
      · cases hu; exact h1
      · cases hu
    · cases hu
  have hp' : Hydropus.Print.printableB q'.C.module = true := by rw [(buildC_ok hb).1]; exact hp C q hq
  simpa [textT, bigTextT, printT, hk, hq, ha hq, gateT_of_gateM hq hg (hn C q hq), hb, hp'] using hl'

/-- The part of a printable module is printable. -/
theorem prune_printable {m : MModule} (h : Hydropus.Print.printableB m = true) (roots : List String) :
    Hydropus.Print.printableB (pruneMod roots m) = true :=
  List.all_eq_true.2 fun f hf => List.all_eq_true.1 h f (List.mem_filter.1 hf).1

end Middle.Inline.Checks
