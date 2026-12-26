import LcnfProof.PassBN.SimCaseCon

/-!
# Simulation lemmas of pass B: closure values and applications

A `λ` compiles to `pap f us` of the lifted global `f`, with the captured variables `us`, or to a
number literal when it is a limb spine (`sim_lambda`). Two rules of `ApplyV`: `□` applied
(`app_box`, a call of the global `boxName`), and a partial constructor applied (`app_con`, by the
wrapper of the constructor).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-! ## Applications -/

theorem app_box (H : CodeHyp lenv P) {va : EVal} : AppOut lenv P O .box va .box := by
  intro wf wa hf _
  rw [W_box_inv hf]
  exact ⟨4, _, H.applyVal_box wa, W.box⟩

theorem app_con (H : CodeHyp lenv P) {ind : InductiveId} {c : Nat} {vs : List EVal} {va : EVal}
    {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody}
    (hl : lookupCtor lenv ind c = some (mib, oib, cb)) (hlt : vs.length < mib.npars + cb.nargs) :
    AppOut lenv P O (.con ind c vs) va (.con ind c (vs ++ [va])) := by
  intro wf wa hf ha
  obtain ⟨ws, rfl, hfs⟩ := W_con_part hf hl hlt
  have hwl : ws.length = vs.length := (forall2_length hfs).symm
  have har := H.wrap_arity hl (by omega)
  by_cases hp : (ws ++ [wa]).length < mib.npars + cb.nargs
  · refine ⟨4, _, ?_, W.conPart hl (by simp at hp ⊢; omega) (forall2_append hfs ha)⟩
    have hp' : ws.length + 1 < mib.npars + cb.nargs := by simpa using hp
    simp [Impure.applyVal, har, hp']
  · have heq : (ws ++ [wa]).length = mib.npars + cb.nargs := by simp at hp ⊢; omega
    have hcall := H.callDecl_wrap hl (by omega) heq
    have hlen : (vs ++ [va]).length = mib.npars + cb.nargs := by simp at heq ⊢; omega
    refine ⟨4, .ctor (ctorInfo ind c (mib.npars + cb.nargs)) (ws ++ [wa]) [], ?_, ?_⟩
    · simp only [Impure.applyVal, har]
      rw [if_neg hp, ← heq, List.take_length, List.drop_length]
      simp only [hcall, bind, Res.bind, Impure.applyVal]
      rw [heq]
    · have := W.con (O := O) hl hlen (forall2_append hfs ha)
      rwa [hlen] at this

theorem app_clos {ρ : List EVal} {na : BinderName} {b : LBTerm} {va v : EVal}
    (HC : ∀ f o, O f = some o → CalleeSim lenv P O f o) (hd : decV (.clos ρ na b) = none)
    (hb : EvalEnv lenv (va :: ρ) b v) :
    AppOut lenv P O (.clos ρ na b) va v := by
  intro wf wa hf ha
  cases hf with
  | clos _ hO hus => exact HC _ _ hO ρ _ va v rfl hus hb wa ha
  | num h => rw [hd] at h; cases h

theorem app_cfix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} {va v : EVal}
    (HC : ∀ f o, O f = some o → CalleeSim lenv P O f o)
    (hap : ApplyV lenv (.cfix ρ mfix idx) va v) :
    AppOut lenv P O (.cfix ρ mfix idx) va v := by
  intro wf wa hf ha
  cases hf with
  | cfix hO hus => exact HC _ _ hO ρ _ va v rfl hus hap wa ha
  | num h => simp [decV] at h

/-! ## Captured variables -/

theorem runM_lookupAll {Γ : List FVarId} : ∀ {is : List Nat} {st st' : St} {us : List FVarId},
    runM (lookupAll Γ is) lenv st = .ok (us, st') → st' = st ∧ is.mapM (fun i => Γ[i]?) = some us
  | [], st, st', us, h => by
    simp only [lookupAll, List.mapM_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | i :: is, st, st', us, h => by
    simp only [lookupAll, List.mapM_cons] at h
    obtain ⟨u, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨us', st2, h3, h4⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    have hi : Γ[i]? = some u ∧ st1 = st := by
      split at h1
      · rename_i x hx
        simp only [runM_pure_ok] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨hx, rfl⟩
      · cases h1
    obtain ⟨hu, rfl⟩ := hi
    obtain ⟨rfl, hus⟩ := runM_lookupAll (is := is) h3
    refine ⟨rfl, ?_⟩
    simp [List.mapM_cons, hu, hus]

theorem captured_rel {ρ : List EVal} {Γ : List FVarId} {σ : IEnv} (hρ : EnvRel lenv O ρ Γ σ) :
    ∀ {is : List Nat} {us : List FVarId},
    (∀ i ∈ is, ∃ x, Γ[i]? = some x ∧ x ≠ deadVar) → is.mapM (fun i => Γ[i]?) = some us →
    ∃ ws, us.mapM (IEnv.find? σ) = some ws ∧ List.Forall₂ (W lenv O) (is.map (envAt ρ)) ws
  | [], us, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | i :: is, us, hs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, us', hus', rfl⟩ := h
    obtain ⟨x, hx, hxd⟩ := hs i (List.mem_cons_self ..)
    rw [hu] at hx; cases hx
    obtain ⟨v, w, hv, hw, hW⟩ := hρ.2 i u hu hxd
    obtain ⟨ws, hws, hf⟩ := captured_rel hρ (fun j hj => hs j (List.mem_cons_of_mem _ hj)) hus'
    refine ⟨w :: ws, by simp [List.mapM_cons, hw, hws], ?_⟩
    have : envAt ρ i = v := by simp [envAt, List.getD_eq_getElem?_getD, hv]
    simp only [List.map_cons, this]
    exact .cons hW hf

/-! ## Creation of a closure -/

theorem sim_lambda0 {R : List Kername} {ρ : List EVal} {na : BinderName} {b : LBTerm}
    (hne : encLit? (.lambda na b) = none) :
    TermSim lenv P O R ρ (.lambda na b) (.clos ρ na b) := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hc hst
  simp only [compileTerm, hne] at hc
  obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨rfl, hus⟩ := runM_lookupAll h1
  obtain ⟨f, st2, h3, h4⟩ := runM_bind_ok.mp h2
  cases h3
  obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
  cases h5
  obtain ⟨ps, st4, h7, h8⟩ := runM_bind_ok.mp h6
  obtain ⟨rfl, rfl⟩ := runM_freshVars _ h7
  obtain ⟨x, st5, h9, h10⟩ := runM_bind_ok.mp h8
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
  obtain ⟨cb0, st6, h11, h12⟩ := runM_bind_ok.mp h10
  obtain ⟨⟨cb, r⟩, st7, h13, h14⟩ := runM_bind_ok.mp h12
  obtain ⟨u2, st8, h15, h16⟩ := runM_bind_ok.mp h14
  cases h15
  simp only [bindV] at h16
  obtain ⟨⟨c, y⟩, st9, h17, h18⟩ := runM_bind_ok.mp h16
  obtain ⟨y', st10, h19, h20⟩ := runM_bind_ok.mp h17
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h19
  simp only [runM_pure_ok, Prod.mk.injEq] at h20 h18
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h20
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h18
  have le56 := (compileTerm_mono _ b).le _ _ _ _ h11
  have le67 := (Mono.mat _).le _ _ _ _ h13
  have hn17 : st1.nextVar ≤ st7.nextVar := by
    have := (le56.trans le67).nextVar; simp at this; omega
  obtain ⟨os, hos⟩ := (le56.trans le67).origins
  have hO : O (Name.num `passB.lam st1.nextFun) = some (.lam Γ.length b) :=
    hst.2 _ _ (by simp only; rw [hos]; simp)
  have hdecl : P.decl? (Name.num `passB.lam st1.nextFun) =
      some (mkDecl (Name.num `passB.lam st1.nextFun) _ _) := hst.1 _ (by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
  have har : P.arity? (Name.num `passB.lam st1.nextFun) = some ((freeAbove Γ.length 1 b).length + 1) := by
    simp [IProg.arity?, hdecl, mkDecl_params_size]
  obtain ⟨ws, hws, hf⟩ := captured_rel hρ (fun i hi => hsc i (by
    simp only [freeAbove, List.mem_filter] at hi
    simpa [occ] using hi.2)) hus
  have hwl : ws.length = (freeAbove Γ.length 1 b).length := by
    rw [← forall2_length hf]; simp
  intro k Q hk
  obtain ⟨m, R0, hm, hQ⟩ := hk [(pbVar st7.nextVar, .pap (Name.num `passB.lam st1.nextFun) ws)]
    (DomIn.cons hn17 (by simp) DomIn.nil)
    ⟨_, IEnv.find?_cons_self, W.clos hne (by rw [← hρ.1]; exact hO) (by rw [← hρ.1]; exact hf)⟩
  have hlet : Impure.evalLet P 1 σ (.pap (Name.num `passB.lam st1.nextFun) (args us)) =
      .ok (.pap (Name.num `passB.lam st1.nextFun) ws) := by
    simp [Impure.evalLet, argVals_args hws, har, hwl, bind, Res.bind]
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R0, hm1, hQ⟩

/-- **Creation of a closure, or a literal**: a `λ` that is a limb spine is the literal
of its number. -/
theorem sim_lambda {R : List Kername} {ρ : List EVal} {na : BinderName} {b : LBTerm} :
    TermSim lenv P O R ρ (.lambda na b) (.clos ρ na b) := by
  cases hn : encLit? (.lambda na b) with
  | none => exact sim_lambda0 hn
  | some n => exact sim_lit hn (fun Γ => by simp only [compileTerm, hn])

end LcnfProof.PassB.N
