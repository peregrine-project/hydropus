import Middle.Inline.Big.Used
import PureVeir.Proof.RcNumR.Returns

/-!
# A run with numbers of any size returns, or it has a named cause

`Route.CorrectBig` allows that the model fails, and it names no cause. This file has the stronger conclusion for a part of the programs:

* the option `direct` is off (the default);
* the kernels return on all numbers whose words lie below the address `B` (`EvalKernels`). `KernelRuns`, in `NumLink`, says only that a kernel that
  returns has the right result, so kernels that always fail satisfy it.

Then the run returns the number and leaves only its objects, or one of the causes of pure-veir's `Cause` holds: the memory is too small, the run
counts `2^64` bytes, an exponent or the distance of a shift is `2^64` or more, the bound on the counts reaches `2^32`, or **the run makes or applies a
closure**. The last is no failure: it is only outside the theorem. A run with a named cause may still return.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt PureVeir.Proof.RcNumR PureVeir.Proof.RcEval
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Big

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

open Middle.Inline.Hyd Middle.Inline.Dir
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs)

/-- The run from the memory `μ` returns the number `n`, of any size, and leaves only its objects: the first case of `Route.CorrectBig`. -/
def Returns (q : VBuilt) (L : NumLink) (μ : MemoryState) (n : Nat) : Prop :=
  ∃ res, interpretSym (q.M L.rt) E2E.rootSym #[] μ = .ok res ∧
    PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth

/-- A named cause for a run from the memory `μ` that need not return. The kernels return below the address `B`. Of `μ` it reads only the first free address and the heap limit
(`cause_same`). -/
def CauseOf (r : Route) (ds : Array (Decl .impure)) (B : Nat) (μ : MemoryState) : Prop :=
  Cause (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) (progC (srcD eV LcnfProof.PassB.mainName (srcDs (r.dsBig ds)))) LcnfProof.PassB.mainName B μ

/-- Two memories with the same first free address and the same heap limit have the same named causes. -/
theorem cause_same {r : Route} {ds : Array (Decl .impure)} {B : Nat} {μ μ' : MemoryState} (h1 : μ'.nextBase = μ.nextBase) (h2 : μ'.heapLimit = μ.heapLimit)
    (h : CauseOf r ds B μ) : CauseOf r ds B μ' := by
  cases h with
  | memory a ha hm => exact .memory a ha (by rw [h1, h2]; exact hm)
  | bytes h h' => exact .bytes h h'
  | big n f vs h h' => exact .big n f vs h h'
  | pow n a e h h' h'' => exact .pow n a e h h' h''
  | shift n a s h h' h'' => exact .shift n a s h h' h''
  | closure n h => exact .closure n h
  | count h => exact .count h

/-- **The run returns `n` and leaves only its objects, or it has a named cause.** The premises are those of `Route.correctBig`, and `hd` and `hK`. -/
theorem _root_.Middle.Inline.Hyd.Route.returnsBig {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : gateM r ds C q = true) (L : NumLink) {μ : MemoryState} (hμ : FromStart (q.M L.rt) μ) {B : Nat}
    (hK : EvalKernels (q.M L.rt) B) :
    Returns q L μ n ∨ CauseOf r ds B μ := by
  obtain ⟨k, hr⟩ := source_run hm hw hk
  simp only [gateM, gateOn, tableOn, hd, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  have P := facts hq hl g1 0 L
  obtain ⟨m1, m2, m3⟩ := start_facts hq hl L hμ
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  exact rcFrontP_returns_or (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩ P.handlers P.numHandlers g2 hK rfl h0 P.emitted
    (applyFnRC_eq (progFull (srcDs (r.dsBig ds)))) g3 g4 g5 g6 hr m1 m2 m3

/-- For every start memory `μ` (`FromStart`), and every linked side of the whole module `q` whose kernels return below an address `B`: the run returns `n`, or it has a named
cause. `Route.ReturnsPart` is the same for the smaller module. -/
def _root_.Middle.Inline.Hyd.Route.ReturnsBig (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (n : Nat) : Prop :=
  ∀ (L : NumLink) (μ : MemoryState), FromStart (q.M L.rt) μ → ∀ B : Nat, EvalKernels (q.M L.rt) B → Returns q L μ n ∨ CauseOf r ds B μ

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem _root_.Middle.Inline.Hyd.Route.ReturnsBig.own {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} {n : Nat} (h : r.ReturnsBig ds q n) (l : Nat) (L : NumLink) (B : Nat)
    (hK : EvalKernels (q.M L.rt) B) : Returns q L (q.m₀ L.rt l) n ∨ CauseOf r ds B (q.m₀ L.rt l) := h L _ (.own _ l) B hK

/-- **A written text of the whole module returns, or it has a named cause.** -/
theorem _root_.Middle.Inline.Hyd.Route.textWhole_returns {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true) (h : r.textWhole ds = .ok txt) :
    ∃ C q, r.emitBig ds = some (C, q) ∧ txt = q.C.module.print ∧ r.ReturnsBig ds q n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := Route.textWhole_ok h
  exact ⟨C, q, hq, ht, fun L _ hμ _ hK => Route.returnsBig hd hm hw hk hq hl hg L hμ hK⟩

/-! ## The part of the module that a run can reach -/

/-- The run of the smaller module `q'` returns the number `n`, of any size, and leaves only its objects: the first case of `Route.CorrectPart`. -/
def ReturnsIn {K : List ByteArray} (q' : VBuilt) (L : PartLink K) (μ : MemoryState) (n : Nat) : Prop :=
  ∃ res, interpretSym (L.M q') E2E.rootSym #[] μ = .ok res ∧
    PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth

/-- For every start memory `μ` (`FromStartIn`), and every linked side of the smaller module `q'` of `q` whose kernels return below an address `B`: the run returns `n`, or it
has a named cause. Only the kernels that `q'` names are asked for (`keptO`). -/
def _root_.Middle.Inline.Hyd.Route.ReturnsPart (r : Route) (ds : Array (Decl .impure)) (q q' : VBuilt) (n : Nat) : Prop :=
  ∀ (L : PartLink (partNames q.C)) (μ : MemoryState), FromStartIn (partNames q.C) (L.M q') μ → ∀ B : Nat,
    PureVeir.Proof.Used.KernelsRet (PureVeir.Proof.Used.keptO (partNames q.C) (interpretSym (L.M q'))) B → ReturnsIn q' L μ n ∨ CauseOf r ds B μ

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem _root_.Middle.Inline.Hyd.Route.ReturnsPart.own {r : Route} {ds : Array (Decl .impure)} {q q' : VBuilt} {n : Nat} (h : r.ReturnsPart ds q q' n) (l : Nat)
    (L : PartLink (partNames q.C)) (B : Nat) (hK : PureVeir.Proof.Used.KernelsRet (PureVeir.Proof.Used.keptO (partNames q.C) (interpretSym (L.M q'))) B) :
    ReturnsIn q' L (L.m₀ q' l) n ∨ CauseOf r ds B (L.m₀ q' l) := h L _ (.own _ _ l) B hK

/-- `Route.returnsBig` for the smaller module. -/
theorem _root_.Middle.Inline.Hyd.Route.returnsPart {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : gateM r ds C q = true) (hu : partOf q = some q') : r.ReturnsPart ds q q' n := by
  intro L μ hμ B hK
  obtain ⟨k, hr⟩ := source_run hm hw hk
  simp only [gateM, gateOn, tableOn, hd, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨-, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  obtain ⟨-, -, hU⟩ := partOf_ok hu
  have hW := PureVeir.Proof.Used.partB_sound (M' := L.M q') hU
  obtain ⟨m1, m2, m3, m4⟩ := hμ.facts (part_heap hu hl L) hW.2.2.1
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  exact (rcFrontP_returns_or (M := PureVeir.Proof.Used.wholeP (partNames q.C) (bare q) (L.M q')) (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩
    (PureVeir.Proof.Used.whole_rc hW.2.1 (L.keptP q').alloc (L.keptP q').free)
    (PureVeir.Proof.Used.whole_num hW.2.1 (L.keptN q').alloc (L.keptN q').free) g2
    (PureVeir.Proof.Used.whole_eval hW.1 hW.2.1 hK) rfl h0 (emitBig_emitR hq)
    (applyFnRC_eq (progFull (srcDs (r.dsBig ds)))) g3 g4 g5 g6 hr m1 m2 m3).imp_left
      (PureVeir.Proof.Used.part_run (M' := L.M q') hU m4)

/-- **A written text returns, or it has a named cause.** -/
theorem _root_.Middle.Inline.Hyd.Route.textBig_returns {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true) (h : r.textBig ds = .ok txt) :
    ∃ C q q', r.emitBig ds = some (C, q) ∧ partOf q = some q' ∧ txt = q'.C.module.print ∧ r.ReturnsPart ds q q' n := by
  obtain ⟨hk, C, q, q', hq, hl, hg, hu, ht⟩ := Route.textBig_ok h
  exact ⟨C, q, q', hq, hu, ht, Route.returnsPart hd hm hw hk hq hl hg hu⟩

end Middle.Inline.Big
