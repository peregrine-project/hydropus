import Middle.Uncurry.WfSpecTab

/-!
# Facts about the specialization table of P3 (fixpoint lifting, `uncurryDsP PB true`)

An entry `(g₂, i, h)` of the table specializes the declaration `g₂` at its parameter `i` to the
closure of `h`.

* `tab_bad`: `h` is no excluded operation (`bad h = false`) when the source passes `wcheck`.
* `noStore_trS`, `noStoreD_wrapDs_spec`: the translation creates no store.
* `specLoopB ds`: the decidable condition that each entry's `g₂` binds the results of its self
  calls at its result representation.

Counterpart: CertiRocq's lambda lifting and uncurrying (its `LambdaANF/uncurry.v`) preserve
CertiRocq's `unique_bindings` and `closed_fundefs`; `WfPure` is the code generator's fragment check,
which has no counterpart there.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (decl?_wrapDs mem_wrapDs_left mem_wrapDs_right rn_of_not_op wcheck_not_op
  noStoreC noStoreDs noStoreD inFragment_width WfPureAt wfPure_iff_at wrapDecl_wrapper)
open Middle.Uncurry.Wf (PU decl?_PU inFragment_mem hrn_unc trAs_eq_map getCode_trA)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-! ## Invariants of the candidates -/

theorem close_inv (P : LcnfProof.Impure.IProg) (Q : Name × Nat × Name → Prop)
    (hp : ∀ e e', Q e → propOf P e = some e' → Q e') :
    ∀ (n : Nat) (l : List (Name × Nat × Name)), (∀ e ∈ l, Q e) → ∀ e ∈ closeCands P n l, Q e := by
  intro n
  induction n with
  | zero => intro l hl; exact hl
  | succ n ih =>
    intro l hl
    unfold closeCands
    simp only
    split
    · exact hl
    · apply ih
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hl e he
      · simp only [List.mem_filter, List.mem_filterMap] at he
        obtain ⟨⟨e0, he0, hpe⟩, -⟩ := he
        exact hp e0 _ (hl e0 he0) hpe

theorem propOf_h {P : LcnfProof.Impure.IProg} {e e' : Name × Nat × Name}
    (h : propOf P e = some e') : e'.2.2 = e.2.2 := by
  obtain ⟨g, i, hh⟩ := e
  unfold propOf at h
  simp only at h
  split at h
  · split at h
    · split at h
      · obtain ⟨i', -, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · cases h
    · cases h
  · cases h

/-- **The table's closures are no excluded operation**: the source's `wcheck` reads the W2
bodies `let F := pap h []; …` of the candidates. -/
theorem tab_bad {ds : Array (Decl .impure)} (hw : wcheck ds = true) {e : Name × Nat × Name}
    (he : e ∈ stabOfP Middle.M4.PB true ds) : bad e.2.2 = false := by
  simp only [stabOfP, ↓reduceIte, List.mem_filter] at he
  refine close_inv _ (fun e => bad e.2.2 = false) (fun e e' h1 h2 => by
    rw [propOf_h h2]; exact h1) _ _ ?_ e he.1
  intro e he'
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp he'
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
  have hok := hw.1 d hd
  unfold candOf at hc
  split at hc
  · rename_i d₁ d₂ r hb
    split at hc
    · rename_i h hs hh' g₂ zs hh hv1 hv2
      split at hc
      · split at hc
        · cases hc
          rw [hb] at hok
          simp only [codeOK, letOK, hv1, Bool.and_eq_true, Bool.not_eq_true'] at hok
          exact hok.1
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-! ## No store after the translation with a table -/

theorem noStore_trS (P : LcnfProof.Impure.IProg) (S : STab) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, noStoreC c = true →
      noStoreC (wrapC (trC P S K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC, noStoreC] at h ⊢
    exact ih k hk _ h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, trC, noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv _ h.1, ih k hk _ h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, trC, noStoreC] at h ⊢
    rw [trAs_eq_map, Middle.Known.Wf.wrapAs_eq_map, Array.map_map]
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, Middle.Known.Wf.noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, Middle.Known.Wf.noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [Middle.Known.Wf.noStoreA_eq, Function.comp, Middle.Known.Wf.getCode_wrapA,
          getCode_trA]
        rw [Middle.Known.Wf.noStoreA_eq] at h
        have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) K h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [noStoreC] at h
  | uset => simp [noStoreC] at h
  | _ => exact h


/-- The bodies of `uncurryDsP PB true ds` have no store when the source's have none. -/
theorem noStoreD_wrapDs_spec {ds : Array (Decl .impure)} (hn : noStoreDs ds = true) :
    ∀ d ∈ wrapDs (uncurryDsP Middle.M4.PB true ds), noStoreD d = true := by
  have hsrc : ∀ d ∈ ds.toList, ∀ b, d.value = .code b → noStoreC b = true := by
    intro d hd b hb
    have h1 := List.all_eq_true.mp hn d hd
    simpa [hb] using h1
  intro x hx
  simp only [wrapDs, uncurryDsP, Array.toList_append, Array.toList_map,
    List.map_append, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨y, ⟨d, hd, rfl⟩, rfl⟩ | ⟨y, ⟨d, hd, rfl⟩, rfl⟩) | ⟨g, -, rfl⟩
  · cases hv : d.value with
    | extern e => simp [noStoreD, wrapDecl, trDecl, hv]
    | code b =>
      simp only [noStoreD, wrapDecl, trDecl, hv]
      exact noStore_trS _ _ _ b (Nat.lt_succ_self _) List.nil (hsrc d hd b hv)
  · simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
    obtain ⟨e, -, d0, hd0, rfl⟩ := hd
    have hm : d0 ∈ ds.toList := by
      rw [decl?_PU] at hd0
      exact List.mem_of_find?_eq_some hd0
    cases hv : d0.value with
    | extern e => simp [noStoreD, wrapDecl, trDecl, specDecl0, hv]
    | code b =>
      simp only [noStoreD, wrapDecl, trDecl, specDecl0, hv, specBody]
      exact noStore_trS _ _ _ _ (Nat.lt_succ_self _) List.nil
        (by simp only [noStoreC]; exact hsrc d0 hm b hv)
  · unfold wrapper; split <;> rfl

/-! ## The specialized declarations -/

/-- The condition of `declB_specC` on the table: for each entry, the declaration of `g₂` binds
the results of its self calls at its result representation (`loopOKD`). Decidable. -/
def specLoopB (ds : Array (Decl .impure)) : Bool :=
  (stabOfP Middle.M4.PB true ds).all fun e =>
    match ds.toList.find? (fun d => d.name == e.1) with
    | some d => loopOKD (wrapDecl d)
    | none => true

theorem rn_tab {ds : Array (Decl .impure)} (hw : wcheck ds = true) {e : Name × Nat × Name}
    (he : e ∈ stabOfP Middle.M4.PB true ds) : rn e.1 = e.1 := by
  obtain ⟨d, hd, hdn⟩ := WfS.stab_decl he
  have hd' : ds.toList.find? (fun x => x.name == e.1) = some d := (decl?_PU ds e.1).symm.trans hd
  have hop := wcheck_not_op hw (List.mem_of_find?_eq_some hd')
  rw [hdn] at hop
  exact rn_of_not_op hop

/-- **`declB` of the translated specialized declarations** (the hypothesis `hspD` of
`inFragment_spec`), from the source's `InFragment`. -/
theorem hspD_spec {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hnm : WfS.specNamesB ds = true)
    (hsp : (specDecls (PU ds) (stabOfP Middle.M4.PB true ds)).all
      (selfOKS (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hl : specLoopB ds = true)
    (R : RtCtx) (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ x ∈ specDecls (PU ds) (stabOfP Middle.M4.PB true ds),
      declB R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds)))
        (wrapDecl (trDecl (PU ds) (stabOfP Middle.M4.PB true ds) x)) = true := by
  have hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd := by
    intro e he
    have := (tab_sig h he).1
    rwa [rn_tab hw he] at this
  intro x hx
  have hxs := List.all_eq_true.mp hsp x hx
  simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, d, hd, rfl⟩ := hx
  obtain ⟨d', hd', hdn⟩ := WfS.stab_decl he
  rw [hd] at hd'
  cases hd'
  have hfd : ds.toList.find? (fun x => x.name == e.1) = some d := (decl?_PU ds e.1).symm.trans hd
  have hdm := List.mem_of_find?_eq_some hfd
  -- the conditions of `declB_specC`
  have hdecl : (IProg.ofDeclsP (wrapDs ds)).decl? d.name = some (wrapDecl d) := by
    rw [decl?_wrapDs, hdn, hfd]; rfl
  have hobj : ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) d.name = some dd := by
    rw [hdn]; exact hsrc e he
  have hi : e.2.1 < d.params.size := by
    have hv := (List.mem_filter.mp (by simpa [stabOfP] using he)).2
    obtain ⟨g₂, i, hh⟩ := e
    simp only [validEntry] at hv
    rw [hd] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1.2
  have hfresh : fsigB (IProg.ofDeclsP (wrapDs ds)) (specName d.name) = none := by
    obtain ⟨h1, h2⟩ := specName_fresh hnm he
    rw [hdn]
    have hnone : (IProg.ofDeclsP (wrapDs ds)).decl? (specName e.1) = none := by
      show (wrapDs ds).find? _ = none
      rw [List.find?_eq_none]
      intro y hy
      simpa using h1 y hy
    have h2' : specName e.1 ∉ specPrims := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at h2; cases h2
    unfold fsigB sigB
    rw [hnone]
    simp [h2']
  have hloop : loopOKD (wrapDecl d) = true := by
    have := List.all_eq_true.mp hl e he
    simp only [hfd] at this
    exact this
  exact declB_specC (PU ds) (stabOfP Middle.M4.PB true ds) (pgSub_spec hnm) (hrn_unc hw)
    (hW1S h) (hW2S h) (hS_spec hnm hsrc) d e.2.1 e.2.2 hdecl hobj hi (tab_sig h he).2 hfresh hloop
    hxs (inFragment_mem h (mem_wrapDs_left hdm))

/-- **P3, corrected statement** (the pinned `P3_statement` is false,
`Middle.M4.WfCex.not_P3_statement`, also under P2's conditions, `not_P3_of_conds`, and with a
name condition, `not_P3_of_conds_names`): fixpoint lifting keeps `WfPure` on programs whose
specialized names are fresh (`specNamesB`), whose translation with the table creates no refused
call in the source and in the specialized declarations (`selfOKS`), whose table entries bind
their self calls at the result representation (`specLoopB`), and without stores. -/
theorem P3_corrected (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hnm : WfS.specNamesB ds = true)
    (hs : ds.toList.all (selfOKS (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (PU ds) (stabOfP Middle.M4.PB true ds)).all
      (selfOKS (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hl : specLoopB ds = true) (hst : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (uncurryDsP Middle.M4.PB true ds) := by
  have h' := (wfPure_iff_at ds).mp h
  have hw := h'.wcheck
  have hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd := by
    intro e he
    have := (tab_sig h'.frag he).1
    rwa [rn_tab hw he] at this
  have hfr := inFragment_spec hw hnm hs hsrc _ h'.frag (hspD_spec hw hnm hsp hl _ h'.frag)
  exact (wfPure_iff_at _).mpr
    ⟨wcheck_spec hw hs hsp (fun e he => tab_bad hw he),
     inFragment_width (noStoreD_wrapDs_spec hst) hfr,
     srcProgB_spec h'.src hs hsp,
     (WfS.namesP2_spec_iff ds).mpr hnm,
     arB_spec h'.ar,
     sigBP_spec hnm h'.sig⟩

end Middle.Uncurry.WfC
