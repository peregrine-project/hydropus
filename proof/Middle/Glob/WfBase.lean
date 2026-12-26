import Middle.Known.Wf
import Middle.M4.GlobP

/-!
# Preservation of `WfPure` by the pass of constants as shared values (P5): programs

The pass `globDsP PB` gives the declarations of `E` the leading object parameters `gOf c`
(`c ∈ K`), so the program of the translated declarations has the signatures of the source except
that the parameter representations of a declaration of `E` are preceded by one object per
constant (`PgRelG`, `sigB_relG`).

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (mapM_length)

namespace Middle.Glob.Wf

open Middle.Glob

/-- The leading parameter representations: one object per constant. -/
def gTys (K : List Name) : List RTy := K.map fun _ => RTy.obj

/-- The parameter representations after the pass. -/
def tysG (K E : List Name) (f : Name) (ps : List RTy) : List RTy :=
  if extE K E f then gTys K ++ ps else ps

/-- Two programs whose declarations agree on name, type and the kind of their value, with the
leading parameters `gParams K` added to the declarations of `E`. -/
structure PgRelG (K E : List Name) (Pg Pg' : IProg) : Prop where
  none_iff : ∀ f, Pg.decl? f = none ↔ Pg'.decl? f = none
  dsome : ∀ f d, Pg.decl? f = some d → ∃ d', Pg'.decl? f = some d' ∧ d'.type = d.type ∧
    ((∃ b, d.value = .code b) ↔ (∃ b, d'.value = .code b)) ∧
    d'.params = (if extE K E f then gParams K ++ d.params else d.params)
  ext_decl : ∀ f, extE K E f = true → Pg.decl? f ≠ none

theorem mapM_gParams (K : List Name) :
    (gParams K).toList.mapM (fun p => rtyOf p.type) = .ok (gTys K) := by
  unfold gParams gTys
  rw [List.toList_toArray]
  induction K with
  | nil => rfl
  | cons c K ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem mapM_append_ok {α β ε : Type} (f : α → Except ε β) {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : l₁.mapM f = .ok r₁) (h₂ : l₂.mapM f = .ok r₂) : (l₁ ++ l₂).mapM f = .ok (r₁ ++ r₂) := by
  rw [List.mapM_append, h₁, h₂]
  rfl

theorem mapM_append_err {α β ε : Type} (f : α → Except ε β) {l₁ l₂ : List α} {r₁ : List β}
    (h₁ : l₁.mapM f = .ok r₁) {e : ε} (h₂ : l₂.mapM f = .error e) :
    (l₁ ++ l₂).mapM f = .error e := by
  rw [List.mapM_append, h₁, h₂]
  rfl

theorem mapM_params_G (K E : List Name) (f : Name) {ps : Array (Param .impure)}
    {tys : List RTy} (h : ps.toList.mapM (fun p => rtyOf p.type) = .ok tys) :
    (if extE K E f then gParams K ++ ps else ps).toList.mapM (fun p => rtyOf p.type) =
      .ok (tysG K E f tys) := by
  unfold tysG
  split
  · rw [Array.toList_append]; exact mapM_append_ok _ (mapM_gParams K) h
  · exact h

theorem mapM_params_G_err (K E : List Name) (f : Name) {ps : Array (Param .impure)}
    {e : CompileError} (h : ps.toList.mapM (fun p => rtyOf p.type) = .error e) :
    (if extE K E f then gParams K ++ ps else ps).toList.mapM (fun p => rtyOf p.type) =
      .error e := by
  split
  · rw [Array.toList_append]; exact mapM_append_err _ (mapM_gParams K) h
  · exact h

/-- `sigB` of related programs. -/
theorem sigB_relG {K E : List Name} {Pg Pg' : IProg} (h : PgRelG K E Pg Pg') {f : Name}
    {dd : Decl .impure} {ps : List RTy} {rt : RTy} (hs : sigB Pg f = some (dd, ps, rt)) :
    ∃ dd', sigB Pg' f = some (dd', tysG K E f ps, rt) ∧
      dd'.params = (if extE K E f then gParams K ++ dd.params else dd.params) := by
  unfold sigB at hs ⊢
  cases e : Pg.decl? f with
  | none => rw [e] at hs; cases hs
  | some d =>
    rw [e] at hs
    obtain ⟨d', e', ht, hv, hp⟩ := h.dsome f d e
    rw [e']
    simp only at hs ⊢
    split at hs
    · rename_i b hb
      obtain ⟨b', hb'⟩ := hv.mp ⟨b, hb⟩
      rw [hb']
      simp only
      split at hs
      · rename_i ps0 rt0 hps hrt
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        rw [hp, mapM_params_G K E f hps, ht, hrt]
        exact ⟨d', rfl, hp⟩
      · cases hs
    · cases hs

theorem sigB_relG_none {K E : List Name} {Pg Pg' : IProg} (h : PgRelG K E Pg Pg') {f : Name}
    (hs : sigB Pg f = none) : sigB Pg' f = none := by
  unfold sigB at hs ⊢
  cases e : Pg.decl? f with
  | none => rw [(h.none_iff f).mp e]
  | some d =>
    rw [e] at hs
    obtain ⟨d', e', ht, hv, hp⟩ := h.dsome f d e
    rw [e']
    simp only at hs ⊢
    cases hdv : d.value with
    | extern x =>
      have hd'v : ∀ b, d'.value ≠ .code b := fun b hb => by
        obtain ⟨b0, hb0⟩ := hv.mpr ⟨b, hb⟩; rw [hdv] at hb0; cases hb0
      cases hd2 : d'.value with
      | code b => exact absurd hd2 (hd'v b)
      | extern x' => rfl
    | code b =>
      rw [hdv] at hs
      obtain ⟨b', hb'⟩ := hv.mp ⟨b, hdv⟩
      rw [hb']
      simp only at hs ⊢
      rw [hp, ht]
      match hm : d.params.toList.mapM (fun p => rtyOf p.type), hr : rtyOf d.type with
      | .ok tys, .ok rt => rw [hm, hr] at hs; cases hs
      | .error e0, _ => rw [mapM_params_G_err K E f hm]
      | .ok tys, .error e1 => rw [mapM_params_G K E f hm]

/-! ## Monotonicity in the typing -/

/-- The typing `Γ'` extends `Γ`. -/
def Sub (Γ Γ' : Ctx) : Prop := ∀ x t, Γ x = some t → Γ' x = some t

theorem argObjB_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {a : Arg .impure} (h : argObjB Γ a = true) :
    argObjB Γ' a = true := by
  cases a with
  | fvar x => simp only [argObjB, decide_eq_true_eq] at h ⊢; exact hs _ _ h
  | _ => rfl

theorem argTyB_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {a : Arg .impure} {t : RTy}
    (h : argTyB Γ a t = true) : argTyB Γ' a t = true := by
  cases a with
  | fvar x => simp only [argTyB, decide_eq_true_eq] at h ⊢; exact hs _ _ h
  | _ => exact h

theorem argsObj_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {as : Array (Arg .impure)}
    (h : as.toList.all (argObjB Γ) = true) : as.toList.all (argObjB Γ') = true := by
  simp only [List.all_eq_true] at h ⊢
  exact fun a ha => argObjB_mono hs (h a ha)

theorem argsTyB_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {as : Array (Arg .impure)} {ps : List RTy}
    (h : argsTyB Γ as ps = true) : argsTyB Γ' as ps = true := by
  simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun p hp => argTyB_mono hs (h.2 p hp)⟩

theorem objBinderB_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {d : LetDecl .impure}
    (h : objBinderB Γ d = true) : objBinderB Γ' d = true := by
  simp only [objBinderB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, hs _ _ h.2⟩

theorem paramsB_mono {Γ Γ' : Ctx} (hs : Sub Γ Γ') {params : Array (Param .impure)}
    {ps : List RTy} (h : paramsB Γ params ps = true) : paramsB Γ' params ps = true := by
  simp only [paramsB, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun p hp => hs _ _ (h p hp)

/-- The leading arguments are objects. -/
def GOK (K : List Name) (Γ : Ctx) : Prop := ∀ c ∈ K, Γ (gOf c) = some .obj

theorem gArgs_obj {K : List Name} {Γ : Ctx} (h : GOK K Γ) :
    ∀ a ∈ (gArgs K).toList, argObjB Γ a = true := by
  intro a ha
  simp only [gArgs, List.toList_toArray, List.mem_map] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  simp [argObjB, h c hc]

theorem argsTyB_append_g {K : List Name} {Γ : Ctx} (hg : GOK K Γ) {as : Array (Arg .impure)}
    {ps : List RTy} (h : argsTyB Γ as ps = true) :
    argsTyB Γ (gArgs K ++ as) (gTys K ++ ps) = true := by
  simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  refine ⟨by simp [gArgs, gTys, h.1], ?_⟩
  intro p hp
  rw [Array.toList_append, List.zip_append (by simp [gArgs, gTys])] at hp
  rcases List.mem_append.mp hp with hp | hp
  · have h1 := gArgs_obj hg _ (List.of_mem_zip hp).1
    have h2 : p.2 = .obj := by
      have := (List.of_mem_zip hp).2
      simp only [gTys, List.mem_map] at this
      obtain ⟨_, _, e⟩ := this; exact e.symm
    rw [h2]
    cases e : p.1 with
    | fvar x => rw [e] at h1; simpa [argObjB, argTyB] using h1
    | _ => simp [argTyB]
  · exact h.2 p hp

/-- `fapB` of related programs, for a callee without leading parameters. -/
theorem fapB_relG {K E : List Name} {Pg Pg' : IProg} (h : PgRelG K E Pg Pg') {Γ Γ' : Ctx}
    (hs : Sub Γ Γ') {d : LetDecl .impure} {f : Name} {as : Array (Arg .impure)}
    (hf : extE K E f = false) (hb : fapB Pg Γ d f as = true) : fapB Pg' Γ' d f as = true := by
  unfold fapB fsigB at hb ⊢
  cases e : sigB Pg f with
  | some x =>
    obtain ⟨dd, ps, rt⟩ := x
    obtain ⟨dd', e', -⟩ := sigB_relG h e
    rw [e] at hb; rw [e']
    simp only [tysG, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hb ⊢
    exact ⟨⟨argsTyB_mono hs hb.1.1, hb.1.2⟩, hs _ _ hb.2⟩
  | none =>
    rw [e] at hb; rw [sigB_relG_none h e]
    have hn : (Pg'.decl? f).isNone = (Pg.decl? f).isNone := by
      cases e1 : Pg.decl? f with
      | none => rw [(h.none_iff f).mp e1]
      | some d1 =>
        obtain ⟨d', e', -⟩ := h.dsome f d1 e1
        rw [e']; rfl
    rw [hn]
    simp only at hb ⊢
    split at hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      exact ⟨⟨argsTyB_mono hs hb.1.1, hb.1.2⟩, hs _ _ hb.2⟩
    · cases hb

/-- `fapB` of related programs, for a callee with leading parameters. -/
theorem fapB_relG_ext {K E : List Name} {Pg Pg' : IProg} (h : PgRelG K E Pg Pg') {Γ Γ' : Ctx}
    (hs : Sub Γ Γ') (hg : GOK K Γ') {d : LetDecl .impure} {f : Name} {as : Array (Arg .impure)}
    (hf : extE K E f = true) (hb : fapB Pg Γ d f as = true) :
    fapB Pg' Γ' d f (gArgs K ++ as) = true := by
  unfold fapB fsigB at hb ⊢
  cases e : sigB Pg f with
  | some x =>
    obtain ⟨dd, ps, rt⟩ := x
    obtain ⟨dd', e', -⟩ := sigB_relG h e
    rw [e] at hb; rw [e']
    simp only [tysG, hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    exact ⟨⟨argsTyB_append_g hg (argsTyB_mono hs hb.1.1), hb.1.2⟩, hs _ _ hb.2⟩
  | none =>
    exfalso
    have hd := h.ext_decl f hf
    cases e1 : Pg.decl? f with
    | none => exact hd e1
    | some d1 =>
      rw [e] at hb
      simp only [e1, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hb

theorem objSigB_relG {K E : List Name} {Pg Pg' : IProg} (h : PgRelG K E Pg Pg') {f : Name}
    {dd : Decl .impure} (hs : objSigB Pg f = some dd) :
    ∃ dd', objSigB Pg' f = some dd' ∧
      dd'.params.size = (if extE K E f then K.length + dd.params.size else dd.params.size) := by
  unfold objSigB at hs ⊢
  cases e : sigB Pg f with
  | none => rw [e] at hs; cases hs
  | some x =>
    obtain ⟨dd0, ps, rt⟩ := x
    rw [e] at hs
    obtain ⟨dd', e', hp⟩ := sigB_relG h e
    rw [e']
    simp only at hs ⊢
    split at hs
    · rename_i hc
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      have hc' : ((tysG K E f ps).all fun t => decide (t = RTy.obj)) && decide (rt = RTy.obj) := by
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun t ht => ?_, hc.2⟩
        unfold tysG at ht
        split at ht
        · rcases List.mem_append.mp ht with ht | ht
          · simp only [gTys, List.mem_map] at ht; obtain ⟨_, _, e⟩ := ht; exact e.symm
          · exact hc.1 t ht
        · exact hc.1 t ht
      simp only [hc', ↓reduceIte, Option.some.injEq, exists_eq_left']
      rw [hp]
      split <;> simp [gParams]
    · cases hs

end Middle.Glob.Wf
