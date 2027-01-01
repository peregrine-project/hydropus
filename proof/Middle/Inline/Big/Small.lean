import Middle.Inline.Big.Used

/-!
# The part that a run can reach, for the module that calls Lean's number functions

`Big/Used.lean` for the module `q` of `Route.emit`. The smaller module is again `partOf q`.

* `Route.CorrectSmall`: the conclusion of `Route.Correct` for the run of the smaller module `q'`, from its own start memory. The model that may fail is that of
  the whole module over the externals of the part (`wholeP`).
* `Route.correctSmall`: it holds, under the premises of `Route.correct`, if the smaller module passed `partB`.
* `Route.partOr`: the text of the smaller module, or the whole text if there is no smaller one. So no program is refused because of this step.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcTag (tagT tagOKT)
open PureVeir.Proof.Used (KeptP partB partB_sound wholeP GIn part_run gin_ofModule whole_rc)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Big

open Middle.Inline.Hyd Middle.Inline.Tag Middle.Inline.Dir
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC buildModule heap_of_few interp_of_levels handlers_of_decls)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs cntR callDecl_srcB decls_reuse)

/-! ## The conclusion -/

/-- The whole module `q` over the externals of its part `q'`. -/
noncomputable abbrev wholeS (q q' : VBuilt) (rt : RcRt) : ModuleEnv q.b.ctx := wholeP (partNames q.C) (bare q) (q'.M rt)

/-- The run of `q'` returns the box of `n` and frees every object that it allocated, or the model with the functions `t` and the multiplication `R` fails at
every fuel and level: `VeirNumK`. -/
abbrev VeirNumS (R : OvfRt) (t : List (ByteArray × MFunc)) (rt : RcRt) (μ : MemoryState) (q' : VBuilt) (n : Nat) : Prop := VeirNumK R t rt μ q' n

/-- **The conclusion for the smaller module `q'` of `q`**, for every linked side and every start memory of `q'` (`FromStartIn`): `Route.Correct` for the run of `q'`. The linked
multiplication of the model is that of the whole module over the externals of the part. The second half is for one that does not read the numbers of the stack
frames. -/
def _root_.Middle.Inline.Hyd.Route.CorrectSmall (r : Route) (ds : Array (Decl .impure)) (q q' : VBuilt) (n : Nat) : Prop :=
  ∀ (rt : RcRt) (μ : MemoryState), FromStartIn (partNames q.C) (q'.M rt) μ → VeirNumS (mulOf (wholeS q q' rt)) (r.table ds) rt μ q' n ∧
    ((r.loops = true → FrameFree (interpretSym (wholeS q q' rt) (sym mulName))) → VeirNumS (ovfOf (wholeS q q' rt)) (r.table ds) rt μ q' n)

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem _root_.Middle.Inline.Hyd.Route.CorrectSmall.own {r : Route} {ds : Array (Decl .impure)} {q q' : VBuilt} {n : Nat} (h : r.CorrectSmall ds q q' n)
    (l : Nat) (rt : RcRt) : VeirNumS (mulOf (wholeS q q' rt)) (r.table ds) rt (q'.m₀ rt l) q' n ∧
    ((r.loops = true → FrameFree (interpretSym (wholeS q q' rt) (sym mulName))) → VeirNumS (ovfOf (wholeS q q' rt)) (r.table ds) rt (q'.m₀ rt l) q' n) :=
  h rt _ (.own _ _ l)

/-! ## From λpure to VeIR -/

/-- The run of the whole module over the externals of the part gives that of the part. `H` is one level of the knot of the whole module. -/
theorem small_of_level {q q' : VBuilt} (hu : partOf q = some q') (hl : FewFuncs q) (rt : RcRt) {t : List (ByteArray × MFunc)} {n : Nat} {lp : Bool}
    {μ : MemoryState} (hμ : FromStartIn (partNames q.C) (q'.M rt) μ)
    (H : ∀ {f₁ f₂ : MemFn}, RcHandlers (wholeS q q' rt) →
      (∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf (wholeS q q' rt)) a m)) → Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂) →
      ∀ {m : MemoryState}, HeapInv m → GlobalsOK m → NLA m → ∀ fi fuel lv,
        OkOrFail (@knotRCN ⟨f₁⟩ E2E.Tm fi (fueled (fuel + 4) t) lv E2E.rootSym #[] m)
          fun r => interpretSym (wholeS q q' rt) E2E.rootSym #[] m = .ok r ∧ RunFreed n m r) :
    VeirNumS (mulOf (wholeS q q' rt)) t rt μ q' n ∧
      ((lp = true → FrameFree (interpretSym (wholeS q q' rt) (sym mulName))) → VeirNumS (ovfOf (wholeS q q' rt)) t rt μ q' n) := by
  obtain ⟨-, hb, hU⟩ := partOf_ok hu
  have hU' : partB (partNames q.C) (partFuel q.C) (bare q) (q'.M rt) E2E.rootSym = true := hU
  have hP := partB_sound hU'
  have hM : RcHandlers (wholeS q q' rt) := whole_rc hP.2.1 (fun _ => rt.alloc) (fun _ => rt.free)
  obtain ⟨m1, m2, m3, hG⟩ := hμ.facts (heap_of_few hb (partOf_few hu hl) rt) hP.2.2.1
  have key : ∀ {f₁ f₂ : MemFn}, (∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf (wholeS q q' rt)) a m)) →
      Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂) → VeirNumS ⟨f₁⟩ t rt μ q' n := fun h₁ h₂ =>
    (interp_of_levels fun fi fuel lv => H hM h₁ h₂ m1 m2 m3 fi fuel lv).imp_left (part_run hU' hG)
  refine ⟨key (pureMul_ref _) (.inl (pureMul_resp _)), fun hmul => ?_⟩
  cases lp with
  | true => exact key (fun _ _ => RefR.refl _) (.inl (hmul rfl))
  | false => exact key (fun _ _ => RefR.refl _) (.inr ⟨rfl, rfl⟩)

/-- **From the λpure program to VeIR, for the part of the module.** The premises are those of `Route.correct`, and `hu`: the smaller module passed `partB`. -/
theorem _root_.Middle.Inline.Hyd.Route.correctSmall {r : Route} {ds : Array (Decl .impure)} {q q' : VBuilt} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (hk : r.gate ds = true) (hq : r.emit ds = some q) (hl : FewFuncs q) (hu : partOf q = some q') :
    r.CorrectSmall ds q q' n := by
  intro rt μ hμ
  obtain ⟨k, hk'⟩ := r.ds_num hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num (r.ds_wcheck hw) hk'
  cases hd : r.direct with
  | false =>
    have ht : r.table ds = tableT r.natTag r.loops (cntR r.kind (r.ds ds)) := by simp [Route.table, hd]
    simp only [Route.gate, Route.gateP, hd] at hk
    simp only [Route.emit, hd, emitBuildD_off] at hq
    obtain ⟨h0, hL⟩ := Bool.and_eq_true_iff.1 (show rcCheckTag r.natTag r.loops r.kind (r.ds ds) = true by simpa using hk)
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
    have h4 := h1
    simp only [rcCheckR, Bool.and_eq_true] at h4
    obtain ⟨N, hN⟩ := callDecl_srcB h4.1.1 hr
    have hL' : tagOutB r.natTag r.loops (cntR r.kind (r.ds ds)) = true := by
      rcases Bool.or_eq_true_iff.1 hL with hL | hL
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
        obtain ⟨e1, e2⟩ := hL
        have h5 := h2
        simp only [rcOutR, Bool.and_eq_true] at h5
        rw [e1, e2]
        simp only [tagOutB, tableT, tableL, loopT_false, PureVeir.Proof.RcTag.tagT_off, Bool.and_eq_true]
        exact ⟨⟨⟨rfl, rfl⟩, h5.1.2⟩, h5.2⟩
      · exact hL
    simp only [tagOutB, Bool.and_eq_true] at hL'
    obtain ⟨C, hC, -, -, hb⟩ := emitBuildT_ok hq
    rw [ht]
    exact small_of_level hu hl rt hμ fun hM h₁ h₂ _ hinv hgl hnla fi fuel lv =>
      tag_levelS hb rfl hM h₁ h₂ rfl h1 hC h2 hL'.1.1.1 hL'.1.1.2 hL'.1.2 hL'.2 hN hinv hgl hnla fi fuel lv
  | true =>
    simp only [Route.gate, Route.gateP, hd, ite_true] at hk
    simp only [Route.emit, hd] at hq
    obtain ⟨C, hC, -, -, hb⟩ := emitBuildD_ok hq
    have ht : r.table ds = tableTD true r.natTag r.loops C (cntR r.kind (r.ds ds)) := by simp only [Route.table, hd, ite_true, hC]
    obtain ⟨h0, hL⟩ := Bool.and_eq_true_iff.1 hk
    obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.1 h0
    have h4 := h1
    simp only [rcCheckR, Bool.and_eq_true] at h4
    obtain ⟨N, hN⟩ := callDecl_srcB h4.1.1 hr
    rw [hC] at hL
    simp only [dirOutB, Bool.and_eq_true] at hL
    rw [ht]
    exact small_of_level hu hl rt hμ fun hM h₁ h₂ _ hinv hgl hnla fi fuel lv =>
      dir_levelS hb rfl hM h₁ h₂ rfl h1 hC hL.1.1.2 hL.1.1.1.1 hL.1.1.1.2 hL.1.2 hL.2 hN hinv hgl hnla fi fuel lv

/-! ## The text -/

/-- The text of the part of `q`, if there is one and VeIR reads it from the text, or else `t`. -/
def partOrT (q : Option VBuilt) (t : String) : String :=
  match q.bind partOf with
  | some q' => match Middle.RouteRR.RcM.checkedText q'.C with
    | .ok t' => t'
    | .error _ => t
  | none => t

/-- **The text of the part of the module of `Route.emit` that a run can reach**, or the whole text `t`. -/
def _root_.Middle.Inline.Hyd.Route.partOr (r : Route) (ds : Array (Decl .impure)) (t : String) : String := partOrT (r.emit ds) t

/-- **The theorem of a written text.** The whole module is correct as before, and the text is its own, or that of its part, which is correct too. -/
theorem _root_.Middle.Inline.Hyd.Route.partOr_correct {r : Route} {ds : Array (Decl .impure)} {t : String} {n : Nat} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (h : r.text ds = .ok t) :
    ∃ q, r.emit ds = some q ∧ r.Correct ds q n ∧ (r.partOr ds t = q.C.module.print ∨
      ∃ q', partOf q = some q' ∧ r.partOr ds t = q'.C.module.print ∧ r.CorrectSmall ds q q' n) := by
  obtain ⟨hk, q, hq, hl, ht⟩ := Route.text_ok h
  refine ⟨q, hq, r.correct hm hw hk hq hl, ?_⟩
  unfold Route.partOr partOrT
  rw [hq, Option.bind_some]
  split
  · rename_i q' hu
    split
    · rename_i t' ht'
      exact .inr ⟨q', hu, (Middle.RouteRR.RcR.checkedText_ok ht').1, r.correctSmall hm hw hk hq hl hu⟩
    · exact .inl ht
  · exact .inl ht

end Middle.Inline.Big
