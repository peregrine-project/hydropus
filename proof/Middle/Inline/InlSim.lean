import Middle.Inline.InlRel

/-!
# Inlining: simulation of terminating runs

For the programs `progP pr ds` with builtins on first-order values, a terminating run of the
source gives a terminating run of `progP pr (inlDs S ds)` with a related value (`VI S ds`), at
some fuel: an inlined call evaluates the body and then the continuation in sequence, where the
source nests them, so the target's fuel is not a fixed function of the source's.

`IStmt pr S ds n` is the simulation at source fuel `n`. Its last clause is the inlined body
(`retToJmp j c`), in continuation-passing form: the source body runs in the parameters alone, the
target body in the caller's environment extended with the parameters (`VIG vsF`: related on the
body's variables `vsF`, the others are ghosts); when the source body returns `w`, the target jumps
to `j`, whose join point runs the caller's continuation; every property `P` of the result of the
continuation at the values related to `w` holds of the target's result.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4 (Prims progP ofOption_eq_ok NumPrims)
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

variable {pr : Prims} {ds : Array (Decl .impure)}

abbrev PI (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev QI (pr : Prims) (S : InlSel) (ds : Array (Decl .impure)) : IProg := progP pr (inlDs S ds)

/-! ## Alternatives -/

theorem findSome?_ctorSel_inl (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) (t : Nat) :
    ∀ l : List (Alt .impure),
      (inlAl S ds B l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (inlC S ds B)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [inlAl, inlA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_inl S ds B t l
    | default c =>
      simp only [inlAl, inlA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_inl S ds B t l

theorem findSome?_defSel_inl (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) :
    ∀ l : List (Alt .impure),
      (inlAl S ds B l).findSome? defSel = (l.findSome? defSel).map (inlC S ds B)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [inlAl, inlA, List.findSome?_cons, defSel]
      exact findSome?_defSel_inl S ds B l
    | default c => simp only [inlAl, inlA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_inl (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId)
    (l : List (Alt .impure)) (t : Nat) :
    altForTag (inlAl S ds B l) t = (altForTag l t).map (inlC S ds B) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_inl, findSome?_defSel_inl]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## Arguments -/

theorem mapM_argVal_bound {ρ : IEnv} : ∀ {l : List (Arg .impure)} {vs : List IVal},
    l.mapM (argVal ρ) = .ok vs → ∀ x, x ∈ l.filterMap (fun a => match a with
      | .fvar x => some x
      | _ => none) → ∃ v, ρ.find? x = some v
  | [], _, _, _, hx => by simp at hx
  | a :: l, vs, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases a with
    | fvar y =>
      simp only [List.filterMap_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [argVal] at h1; exact ⟨v, ofOption_eq_ok h1⟩
      · exact mapM_argVal_bound h3 x hx
    | erased => exact mapM_argVal_bound h3 x (by simpa using hx)
    | type _ _ => exact mapM_argVal_bound h3 x (by simpa using hx)

/-- The variables of arguments that evaluate are bound. -/
theorem argVals_bound {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) {x : FVarId} (hx : x ∈ argVars args) : ∃ v, ρ.find? x = some v :=
  mapM_argVal_bound h x hx

/-- The call of an inlinable declaration: the parts of `inlineable`. -/
theorem inlineable_spec {S : InlSel} {B : List FVarId} {f : Name} {args : Array (Arg .impure)}
    {ps : Array (Param .impure)} {body : Code .impure} {j : FVarId}
    (h : inlineable S ds B f args = some (ps, body, j)) :
    ∃ d vs, ds.find? (·.name == f) = some d ∧ d.value = .code body ∧ d.params = ps ∧
      flatVars body = some vs ∧ args.size = ps.size ∧
      (∀ x ∈ ps.toList.map (·.fvarId) ++ vs, x ∉ B) ∧ j ∉ B ∧
      j ∉ ps.toList.map (·.fvarId) ++ vs := by
  unfold inlineable at h
  split at h
  · rename_i d hd
    split at h
    · rename_i body' hb
      split at h
      · rename_i vs hvs
        simp only at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨h1, -⟩, h2⟩, h3⟩, h4⟩ := hc
          refine ⟨d, vs, hd, hb, rfl, hvs, h1, fun x hx => ?_, by simpa using h3, by simpa using h4⟩
          have := h2 x hx
          simpa using this
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The simulation -/

/-- The simulation at source fuel `n`. -/
def IStmt (pr : Prims) (S : InlSel) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' B c w, VIE S ds ρ ρ' → DomB ρ' B → evalCode (PI pr ds) n ρ c = .ok w →
      ∃ m w', evalCode (QI pr S ds) m ρ' (inlC S ds B c) = .ok w' ∧ VI S ds w w') ∧
  (∀ (G : FVarId → Prop) ρ ρ' e w, LPure.EnvV LPure.eqP (JI S ds) G ρ ρ' →
      (∀ x, G x → x ∉ lvVars e) → evalLet (PI pr ds) n ρ e = .ok w →
      ∃ m w', evalLet (QI pr S ds) m ρ' e = .ok w' ∧ VI S ds w w') ∧
  (∀ f vs vs' w, VIL S ds vs vs' → callDecl (PI pr ds) n f vs = .ok w →
      ∃ m w', callDecl (QI pr S ds) m f vs' = .ok w' ∧ VI S ds w w') ∧
  (∀ v v' vs vs' w, VI S ds v v' → VIL S ds vs vs' → applyVal (PI pr ds) n v vs = .ok w →
      ∃ m w', applyVal (QI pr S ds) m v' vs' = .ok w' ∧ VI S ds w w') ∧
  (∀ (vsF vs : List FVarId) σ τ c w (j : FVarId) ρc (z : FVarId) k', VIG S ds vsF σ τ →
      flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) → j ∉ vsF → τ.find? j = some (.jp ρc [z] k') →
      evalCode (PI pr ds) n σ c = .ok w → ∀ P : IVal → Prop,
      (∀ w', VI S ds w w' → ∃ m r, evalCode (QI pr S ds) m (bindParams ρc [z] [w']) k' = .ok r ∧
        P r) →
      ∃ m r, evalCode (QI pr S ds) m τ (retToJmp j c) = .ok r ∧ P r)

theorem istmt_zero (pr : Prims) (S : InlSel) (ds : Array (Decl .impure)) : IStmt pr S ds 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h,
    fun _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h,
    fun _ _ _ _ _ _ _ h => by simp [applyVal] at h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [evalCode] at h⟩

section Succ

variable {S : InlSel}
  (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
  (ds : Array (Decl .impure)) (n : Nat)
  (ih : ∀ m, m ≤ n → IStmt pr S ds m)
include hpr ih

theorem icall_succ : ∀ f vs vs' w, VIL S ds vs vs' → callDecl (PI pr ds) (n + 1) f vs = .ok w →
    ∃ m w', callDecl (QI pr S ds) m f vs' = .ok w' ∧ VI S ds w w' := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h
  cases hd : (PI pr ds).decl? f with
  | none =>
    rw [hd] at h
    simp only [progP] at h
    cases hp : pr f with
    | none => rw [hp] at h; cases h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      rw [hp] at h
      simp only at h
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨hfo, hwo⟩ := hpr f a g hp _ w hg
        have e := LPure.VL.fo_eq hfo hvs
        subst e
        refine ⟨1, _, ?_, LPure.V.fo_refl hwo⟩
        simp only [callDecl]
        rw [decl?_inlDs, hd]
        simp only [Option.map_none, progP, hp]
        rw [if_pos hl, hg]
        rfl
      · cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hl
        obtain ⟨m, w', e, hw⟩ := (ih n (Nat.le_refl _)).1 _ _ (d.params.toList.map (·.fvarId))
          body w (LPure.EnvV.bindParams LPure.EnvV.nil hvs)
          (by simpa [declParams] using (DomB.nil []).bindParams (d.params.toList.map (·.fvarId)) vs') h
        refine ⟨m + 1, w', ?_, hw⟩
        simp only [callDecl]
        rw [decl?_inlDs, hd]
        simp only [Option.map_some]
        have hv' : (inlDecl S ds d).value =
            .code (inlC S ds (d.params.toList.map (·.fvarId)) body) := by simp [inlDecl, hv]
        rw [hv', inlDecl_params, ← LPure.VL.length hvs]
        simp only
        rw [if_pos hl]
        exact e
      · cases h

theorem iapply_succ : ∀ v v' vs vs' w, VI S ds v v' → VIL S ds vs vs' →
    applyVal (PI pr ds) (n + 1) v vs = .ok w →
    ∃ m w', applyVal (QI pr S ds) m v' vs' = .ok w' ∧ VI S ds w w' := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', rfl, hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h
      cases har : (PI pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h
        have hall := LPure.VL.append hus (.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · rename_i hlt
          cases h
          refine ⟨1, _, ?_, .pap hall rfl⟩
          simp only [applyVal]
          rw [arity?_inlDs, har]
          simp only
          rw [if_pos (hl ▸ hlt)]
        · rename_i hlt
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨m1, r', e1, hr⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ (hall.take a0) h1
          obtain ⟨m2, w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2.1 _ _ _ _ _ hr (hall.drop a0) h2
          refine ⟨max m1 m2 + 1, w', ?_, hw⟩
          simp only [applyVal]
          rw [arity?_inlDs, har]
          simp only
          rw [if_neg (hl ▸ hlt)]
          exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _),
            applyVal_mono e2 (Nat.le_max_right _ _)⟩
    | _ => simp [applyVal] at h

theorem ilet_succ : ∀ (G : FVarId → Prop) ρ ρ' e w, LPure.EnvV LPure.eqP (JI S ds) G ρ ρ' →
    (∀ x, G x → x ∉ lvVars e) → evalLet (PI pr ds) (n + 1) ρ e = .ok w →
    ∃ m w', evalLet (QI pr S ds) m ρ' e = .ok w' ∧ VI S ds w w' := by
  intro G ρ ρ' e w hρ hG h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (hG x hx)) h1
    refine ⟨1, .ctor i vs' [], ?_, ?_⟩
    · simp only [evalLet]
      refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
      rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    have hx : ¬ G x := fun hx => hG x hx (by simp [lvVars])
    simp only [evalLet] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find_some hx ex
      cases hv with
      | @ctor ci objs objs' sc hobjs =>
        simp only at h
        cases eg : objs[i]? with
        | none => rw [eg] at h; cases h
        | some u =>
          rw [eg] at h
          cases h
          obtain ⟨u', eg', hu⟩ := LPure.VL.get hobjs eg
          refine ⟨1, u', ?_, hu⟩
          simp only [evalLet, ex', eg']
          rfl
      | _ => cases h
  | uproj i x hp =>
    have hx : ¬ G x := fun hx => hG x hx (by simp [lvVars])
    simp only [evalLet] at h
    obtain ⟨w', e, hw⟩ := LPure.scalarAt_rel hρ hx h
    exact ⟨1, w', by simp only [evalLet]; exact e, hw⟩
  | sproj m off x hp =>
    have hx : ¬ G x := fun hx => hG x hx (by simp [lvVars])
    simp only [evalLet] at h
    obtain ⟨w', e, hw⟩ := LPure.scalarAt_rel hρ hx h
    exact ⟨1, w', by simp only [evalLet]; exact e, hw⟩
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (hG x hx)) h1
    obtain ⟨m, w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ hvs h2
    exact ⟨m + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (hG x hx)) h1
    cases har : (PI pr ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      simp only at h2
      by_cases hlt : vs.length < a0
      · rw [if_pos hlt] at h2
        cases h2
        refine ⟨1, .pap f vs', ?_, .pap hvs rfl⟩
        simp only [evalLet]
        refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
        show (match (QI pr S ds).arity? f with
          | some ar => if vs'.length < ar then LcnfProof.Res.ok (IVal.pap f vs')
            else LcnfProof.Res.stuck
          | none => LcnfProof.Res.stuck) = _
        rw [arity?_inlDs, har]
        simp only
        rw [if_pos (by rwa [← LPure.VL.length hvs])]
      · rw [if_neg hlt] at h2; cases h2
  | fvar y args =>
    have hy : ¬ G y := fun hx => hG y hx (by simp [lvVars])
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel hρ
      (fun x hx => argsMention_of_notin (fun hm => hG x hx (by simp [lvVars, hm]))) h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some hy ey
      obtain ⟨m, w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2.1 _ _ _ _ _ hv0 hvs h2
      exact ⟨m + 1, w', by
        simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem iregion_succ : ∀ (vsF vs : List FVarId) σ τ c w (j : FVarId) ρc (z : FVarId) k',
    VIG S ds vsF σ τ → flatVars c = some vs → (∀ x ∈ vs, x ∈ vsF) → j ∉ vsF →
    τ.find? j = some (.jp ρc [z] k') → evalCode (PI pr ds) (n + 1) σ c = .ok w →
    ∀ P : IVal → Prop,
    (∀ w', VI S ds w w' → ∃ m r, evalCode (QI pr S ds) m (bindParams ρc [z] [w']) k' = .ok r ∧
      P r) →
    ∃ m r, evalCode (QI pr S ds) m τ (retToJmp j c) = .ok r ∧ P r := by
  intro vsF vs σ τ c w j ρc z k' hρ hv hvs hj hτ h P hP
  have IR := (ih n (Nat.le_refl _)).2.2.2.2
  cases c with
  | «let» d k =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_let hv
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m1, a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 (fun x => x ∉ vsF) _ _ _ _ hρ
      (fun x hx hm => hx (hvs x (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))) h1
    have hx : d.fvarId ∈ vsF := hvs _ List.mem_cons_self
    have hjx : d.fvarId ≠ j := fun e => hj (e ▸ hx)
    obtain ⟨m2, r, e2, hr⟩ := IR vsF vk _ _ k w j ρc z k' (hρ.cons ha) hk
      (fun x hx' => hvs x (List.mem_cons_of_mem _ (List.mem_append_right _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2 P hP
    refine ⟨max m1 m2 + 1, r, ?_, hr⟩
    simp only [retToJmp, evalCode]
    exact bind_eq_ok.mpr ⟨a', evalLet_mono e1 (Nat.le_max_left _ _),
      evalCode_mono e2 (Nat.le_max_right _ _)⟩
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [flatVars, flatVarsAs] at hv
    cases hal : flatVarsAl l with
    | none => rw [hal] at hv; cases hv
    | some va =>
      rw [hal] at hv
      cases hv
      have hd : dsc ∈ vsF := hvs _ List.mem_cons_self
      simp only [evalCode] at h
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [d1, e'] at h
      cases et : (σ.find? dsc).bind tagOf with
      | none => rw [et] at h; cases h
      | some t =>
        rw [et] at h
        simp only at h
        cases hc : altForTag l t with
        | none => rw [hc] at h; cases h
        | some code =>
          rw [hc] at h
          simp only at h
          obtain ⟨vc, hvc, hsub⟩ := flatVarsAl_alt hal hc
          obtain ⟨m, r, e, hr⟩ := IR vsF vc _ _ code w j ρc z k' hρ hvc
            (fun x hx => hvs x (List.mem_cons_of_mem _ (hsub x hx))) hj hτ h P hP
          refine ⟨m + 1, r, ?_, hr⟩
          simp only [retToJmp, retToJmpAs, evalCode]
          have d2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).discr = dsc :=
            rfl
          have e2 : (Cases.mk tn rt dsc ({ toList := retToJmpAl j l } : Array _)).alts.toList =
            retToJmpAl j l := rfl
          rw [d2, e2, LPure.find_bind_tagOf hρ (fun h' => h' hd), et]
          simp only
          rw [altForTag_rtj, hc]
          exact e
  | «return» y =>
    simp only [flatVars] at hv
    cases hv
    have hy : y ∈ vsF := hvs _ List.mem_cons_self
    simp only [evalCode] at h
    have ey := ofOption_eq_ok h
    obtain ⟨w', ey', hw⟩ := hρ.find_some (fun h' => h' hy) ey
    obtain ⟨m, r, e, hr⟩ := hP w' hw
    refine ⟨m + 1, r, ?_, hr⟩
    simp only [retToJmp, evalCode]
    show (do let vs ← argVals τ #[.fvar y]; match τ.find? j with
      | some (.jp ρ' ps body) =>
        if ps.length == vs.length then evalCode (QI pr S ds) m (bindParams ρ' ps vs) body
        else .stuck
      | _ => .stuck) = _
    have ea : argVals τ #[.fvar y] = .ok [w'] := by
      unfold argVals
      simp only [List.mapM_cons, List.mapM_nil, argVal, ey']
      rfl
    rw [ea, hτ]
    exact e
  | uset x i y k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_uset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    obtain ⟨m, r, e2, hr⟩ := IR vsF vk _ _ k w j ρc z k' (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2 P hP
    refine ⟨m + 1, r, ?_, hr⟩
    simp only [retToJmp, evalCode]
    exact bind_eq_ok.mpr ⟨_, e1, e2⟩
  | sset x i off y ty k hp =>
    obtain ⟨vk, hk, rfl⟩ := flatVars_sset hv
    have hx : x ∈ vsF := hvs _ List.mem_cons_self
    have hy : y ∈ vsF := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ :=
      LPure.setScalar_rel hρ (fun h' => h' hx) (fun h' => h' hy) h1
    obtain ⟨m, r, e2, hr⟩ := IR vsF vk _ _ k w j ρc z k' (hρ.cons hu) hk
      (fun x' hx' => hvs x' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))) hj
      (by rw [find?_cons_ne hjx]; exact hτ) h2 P hP
    refine ⟨m + 1, r, ?_, hr⟩
    simp only [retToJmp, evalCode]
    exact bind_eq_ok.mpr ⟨_, e1, e2⟩
  | unreach => simp [evalCode] at h
  | jp _ _ => simp [flatVars] at hv
  | jmp _ _ => simp [flatVars] at hv
  | «fun» _ _ hp => cases hp
  | oset => simp [flatVars] at hv
  | setTag => simp [flatVars] at hv
  | inc => simp [flatVars] at hv
  | dec => simp [flatVars] at hv
  | del => simp [flatVars] at hv

theorem icode_succ : ∀ ρ ρ' B c w, VIE S ds ρ ρ' → DomB ρ' B →
    evalCode (PI pr ds) (n + 1) ρ c = .ok w →
    ∃ m w', evalCode (QI pr S ds) m ρ' (inlC S ds B c) = .ok w' ∧ VI S ds w w' := by
  intro ρ ρ' B c w hρ hB h
  have IC := (ih n (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    obtain ⟨z, bn, ty, e⟩ := d
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    -- the continuation with the value of the `let`
    have hK : ∀ a', VI S ds a a' → ∃ m w', evalCode (QI pr S ds) m ((z, a') :: ρ')
        (inlC S ds (z :: B) k) = .ok w' ∧ VI S ds w w' := fun a' ha =>
      IC _ _ _ k w (hρ.cons ha) (hB.cons z a') h2
    -- the `let` kept
    have hkeep : ∃ m w', evalCode (QI pr S ds) m ρ'
        (.let ⟨z, bn, ty, e⟩ (inlC S ds (z :: B) k)) = .ok w' ∧ VI S ds w w' := by
      obtain ⟨m1, a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 LPure.noG _ _ _ _ hρ
        (fun _ h => h.elim) h1
      obtain ⟨m2, w', e2, hw⟩ := hK a' ha
      refine ⟨max m1 m2 + 1, w', ?_, hw⟩
      simp only [evalCode]
      exact bind_eq_ok.mpr ⟨a', evalLet_mono e1 (Nat.le_max_left _ _),
        evalCode_mono e2 (Nat.le_max_right _ _)⟩
    cases e with
    | fap f args hp =>
      simp only [inlC]
      cases hi : inlineable S ds B f args with
      | none => exact hkeep
      | some t =>
        obtain ⟨ps, body, j⟩ := t
        simp only
        obtain ⟨df, vs0, hdf, hbody, hps, hfv, hsz, hfresh, hjB, hjF⟩ := inlineable_spec hi
        subst hps
        -- the source call
        cases n with
        | zero => simp [evalLet] at h1
        | succ n1 =>
        simp only [evalLet] at h1
        obtain ⟨vs, ha1, ha2⟩ := bind_eq_ok.mp h1
        cases n1 with
        | zero => simp [callDecl] at ha2
        | succ n2 =>
        simp only [callDecl] at ha2
        have hdP : (PI pr ds).decl? f = some df := hdf
        rw [hdP] at ha2
        simp only at ha2
        rw [hbody] at ha2
        simp only at ha2
        split at ha2
        · rename_i hlen
          obtain ⟨vs', ea, hvs⟩ := LPure.argVals_rel₀ hρ ha1
          let vsF := df.params.toList.map (·.fvarId) ++ vs0
          let K' := inlC S ds (z :: B) k
          let τ0 : IEnv := (j, .jp ρ' [z] K') :: ρ'
          -- the arguments are bound in the caller, so they avoid `j` and the parameters
          have hargB : ∀ x ∈ argVars args, x ∈ B := fun x hx => by
            obtain ⟨v, hv⟩ := argVals_bound ea hx
            exact hB x v hv
          have hjm : argsMention j args = false :=
            argsMention_of_notin (fun hx => hjB (hargB j hx))
          have ea0 : argVals τ0 args = .ok vs' := by
            show argVals ((j, .jp ρ' [z] K') :: ρ') args = _
            rw [argVals_cons_ne hjm]; exact ea
          have hlenA : df.params.toList.length = args.toList.length := by simp [hsz]
          have hxp : ∀ p ∈ df.params.toList, ∀ x ∈ argVars ⟨args.toList⟩, x ≠ p.fvarId := by
            intro p hp x hx e
            have hxB := hargB x (by simpa using hx)
            exact hfresh p.fvarId (List.mem_append_left _ (List.mem_map_of_mem hp)) (e ▸ hxB)
          -- the inlined body in the caller's environment
          let τ := bindParams τ0 (df.params.toList.map (·.fvarId)) vs'
          have hστ : VIG S ds vsF (bindParams [] (declParams df) vs) τ := by
            apply LPure.EnvV.bindParams _ hvs
            intro x hx
            have hx' : x ∈ vsF := Classical.byContradiction hx
            have hxj : j ≠ x := fun e => hjF (e ▸ hx')
            show LPure.OptV _ _ (IEnv.find? [] x) (IEnv.find? τ0 x)
            have : IEnv.find? τ0 x = none := by
              show IEnv.find? ((j, _) :: ρ') x = none
              rw [find?_cons_ne hxj]
              cases e : ρ'.find? x with
              | none => rfl
              | some v => exact absurd (hB x v e) (hfresh x hx')
            rw [this]
            exact .none
          have hτj : τ.find? j = some (.jp ρ' [z] K') := by
            show IEnv.find? (bindParams τ0 _ vs') j = _
            unfold bindParams
            rw [Middle.Known.find?_append_notin (fun q hq e => hjF (List.mem_append_left _ (by
              have := (List.of_mem_zip (List.mem_reverse.mp hq)).1
              exact e ▸ this)))]
            exact find?_cons_eq
          obtain ⟨m, r, er, hr⟩ := (ih n2 (by omega)).2.2.2.2 vsF vs0
            _ τ body a j ρ' z K' hστ hfv (fun x hx => List.mem_append_right _ hx) hjF hτj ha2
            (fun r => VI S ds w r) (fun w' hw' => by
              obtain ⟨m, r, e, hr⟩ := hK w' hw'
              exact ⟨m, r, by simpa [bindParams] using e, hr⟩)
          refine ⟨m + 2 + df.params.toList.length + 1, r, ?_, hr⟩
          simp only [evalCode]
          show evalCode (QI pr S ds) (m + 2 + df.params.toList.length) τ0
            (copies df.params.toList args.toList (retToJmp j body)) = _
          rw [copies_eval df.params.toList args.toList τ0 vs' _ m ea0 hlenA hxp]
          exact evalCode_mono er (by omega)
        · cases ha2
    | _ => exact hkeep
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    obtain ⟨m, w', e, hw⟩ := IC _ _ (x :: B) _ _ (hρ.cons (VI.jp hρ hB))
      (hB.cons _ _) h
    exact ⟨m + 1, w', by simp only [inlC, evalCode]; exact e, hw⟩
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some id ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, B0, hB0, rfl⟩ := hJ
        have hE : VIE S ds env env' := fun x _ => hE x (hG1 x)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨m, w', e2, hw⟩ := IC _ _ _ _ _ (LPure.EnvV.bindParams hE hvs)
            (hB0.bindParams ps vs') h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [inlC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
    rw [d1, e'] at h
    cases et : (ρ.find? dsc).bind tagOf with
    | none => rw [et] at h; cases h
    | some t =>
      rw [et] at h
      simp only at h
      cases hc : altForTag l t with
      | none => rw [hc] at h; cases h
      | some code =>
        rw [hc] at h
        simp only at h
        obtain ⟨m, w', e, hw⟩ := IC _ _ _ _ _ hρ hB h
        refine ⟨m + 1, w', ?_, hw⟩
        simp only [inlC, inlAs, evalCode]
        have d2 : (Cases.mk tn rt dsc ({ toList := inlAl S ds B l } : Array _)).discr = dsc := rfl
        have e2 : (Cases.mk tn rt dsc ({ toList := inlAl S ds B l } : Array _)).alts.toList =
          inlAl S ds B l := rfl
        rw [d2, e2, LPure.find_bind_tagOf hρ id, et]
        simp only
        rw [altForTag_inl, hc]
        exact e
  | «return» x =>
    simp only [evalCode] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some id ex
      exact ⟨1, v', by simp only [inlC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := IC _ _ (x :: B) _ _ (hρ.cons hu) (hB.cons _ _) h2
    exact ⟨m + 1, w', by simp only [inlC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := IC _ _ (x :: B) _ _ (hρ.cons hu) (hB.cons _ _) h2
    exact ⟨m + 1, w', by simp only [inlC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem istmt_allF {S : InlSel}
    (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
    (ds : Array (Decl .impure)) : ∀ n, IStmt pr S ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact istmt_zero pr S ds
    | succ n =>
      have ih' : ∀ m, m ≤ n → IStmt pr S ds m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨icode_succ hpr ds n ih', ilet_succ hpr ds n ih', icall_succ hpr ds n ih',
        iapply_succ hpr ds n ih', iregion_succ hpr ds n ih'⟩

/-- **Inlining preserves the result of the entry**: if the entry `c` of the source program returns
`w` at fuel `n`, the entry of the translated program returns a related value at some fuel. -/
theorem inlDs_evalDeclF {S : InlSel}
    (hpr : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr)
    {ds : Array (Decl .impure)} {n : Nat} {c : Name} {w : IVal}
    (h : evalDecl (PI pr ds) n c = .ok w) :
    ∃ m w', evalDecl (QI pr S ds) m c = .ok w' ∧ VI S ds w w' := by
  unfold evalDecl at h
  cases hd : (PI pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      simp only at h
      have hv' : (inlDecl S ds d).value =
          .code (inlC S ds (d.params.toList.map (·.fvarId)) body) := by simp [inlDecl, hv]
      split at h
      · rename_i he
        obtain ⟨m, w', e, hw⟩ := (istmt_allF (S := S) hpr ds n).1 [] [] _ body w LPure.EnvV.nil
          (DomB.nil _) h
        refine ⟨m, w', ?_, hw⟩
        unfold evalDecl
        rw [decl?_inlDs, hd]
        simp only [Option.map_some]
        rw [hv', inlDecl_params]
        simp only
        rw [if_pos he]
        exact e
      · rename_i he
        cases h
        refine ⟨0, _, ?_, .pap .nil rfl⟩
        unfold evalDecl
        rw [decl?_inlDs, hd]
        simp only [Option.map_some]
        rw [hv', inlDecl_params]
        simp only
        rw [if_neg he]

theorem inlDs_evalDecl {S : InlSel} (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} {w : IVal} (h : evalDecl (PI pr ds) n c = .ok w) :
    ∃ m w', evalDecl (QI pr S ds) m c = .ok w' ∧ VI S ds w w' :=
  inlDs_evalDeclF (Middle.MachineFrag.NumPrims.fo hpr _) h

end Middle.Inline
