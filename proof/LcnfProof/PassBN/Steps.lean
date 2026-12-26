import LcnfProof.PassBN.Hyp

/-!
# Steps of the simulation of pass B: the fixed globals, `W` inversions, `mat`

The semantics of the global `boxName` and of the constructor wrappers under `CodeHyp` (`applyVal_box`,
`callDecl_wrap`), inversions of `W` at `□` and at constructor values, and the allocation of a
pending constructor by `mat` (`sim_mat`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

theorem mkDecl_params_size {f : Name} {ps : List FVarId} {body : Code .impure} :
    (mkDecl f ps body).params.size = ps.length := by simp [mkDecl]

theorem declParams_mkDecl {f : Name} {ps : List FVarId} {body : Code .impure} :
    Impure.declParams (mkDecl f ps body) = ps := by
  simp [Impure.declParams, mkDecl, mkParam, Function.comp_def]

/-! ## Parameters -/

theorem find?_zip_reverse : ∀ {ps : List FVarId} {ws : List IVal}, ps.Nodup →
    ps.length = ws.length → ∀ i (h : i < ps.length),
      IEnv.find? (ps.zip ws).reverse ps[i] = ws[i]?
  | [], _, _, _, i, h => by simp at h
  | p :: ps, [], _, hl, _, _ => by simp at hl
  | p :: ps, w :: ws, hnd, hl, i, h => by
    simp only [List.zip_cons_cons, List.reverse_cons]
    rw [IEnv.find?_append]
    have hnd' := (List.nodup_cons.mp hnd)
    cases i with
    | zero =>
      have : IEnv.find? (ps.zip ws).reverse p = none := by
        apply IEnv.find?_eq_none
        intro q hq e
        have := List.of_mem_zip (List.mem_reverse.mp hq)
        exact hnd'.1 (e ▸ this.1)
      simp only [List.getElem_cons_zero, this, Option.none_or, List.getElem?_cons_zero]
      exact IEnv.find?_cons_self
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
      have hj : j < ps.length := by simp at h; omega
      rw [find?_zip_reverse hnd'.2 (by simpa using hl) j hj]
      have : j < ws.length := by simp at hl; omega
      simp [List.getElem?_eq_getElem this]

theorem mapM_find?_of_getElem {L : IEnv} : ∀ {ps : List FVarId} {ws : List IVal},
    ps.length = ws.length → (∀ i (h : i < ps.length), IEnv.find? L ps[i] = ws[i]?) →
    ps.mapM (IEnv.find? L) = some ws
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, w :: ws, hl, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    rw [h0]
    simp only [Option.bind_some]
    rw [mapM_find?_of_getElem (by simpa using hl) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa using this)]
    rfl

theorem mapM_find?_bindParams {ps : List FVarId} {ws : List IVal} (hnd : ps.Nodup)
    (hl : ps.length = ws.length) : ps.mapM (IEnv.find? (Impure.bindParams [] ps ws)) = some ws := by
  apply mapM_find?_of_getElem hl
  intro i h
  simp only [Impure.bindParams, List.append_nil]
  exact find?_zip_reverse hnd hl i h

/-! ## The global `boxName` and the wrappers -/

theorem CodeHyp.box_arity (H : CodeHyp lenv P) : P.arity? boxName = some 1 := by
  obtain ⟨x, y, h⟩ := H.box
  simp [IProg.arity?, h, mkDecl_params_size]

theorem CodeHyp.applyVal_box (H : CodeHyp lenv P) (wa : IVal) :
    Impure.applyVal P 4 (.pap boxName []) [wa] = .ok (.pap boxName []) := by
  obtain ⟨x, y, h⟩ := H.box
  have ha := H.box_arity
  simp [Impure.applyVal, ha, Impure.callDecl, h, mkDecl, Impure.evalCode, letV, Impure.evalLet,
    Impure.argVals, bindParams, IEnv.find?, Res.ofOption, bind, Res.bind, pure]

/-- A declaration of the shape that `wrapDecl` emits is a wrapper. -/
theorem wrapSem_of_decl {n : Name} {info : CtorInfo} {ps : List FVarId} {y : FVarId}
    (hnd : ps.Nodup) (hlen : ps.length = info.size)
    (h : P.decl? n = some (mkDecl n ps (letV y (.ctor info (args ps)) (.return y)))) :
    WrapSem P n info := by
  refine ⟨by simp [IProg.arity?, h, mkDecl_params_size, hlen], fun ws hws => ?_⟩
  have hargs := argVals_args (mapM_find?_bindParams hnd (hlen.trans hws.symm))
  simp only [Impure.callDecl, h]
  rw [declParams_mkDecl]
  simp only [mkDecl, List.size_toArray, List.length_map, hlen, hws, beq_self_eq_true, if_true]
  simp only [letV, Impure.evalCode, Impure.evalLet, hargs]
  simp [bind, Res.bind, hws, IEnv.find?_cons_self, Res.ofOption]

theorem CodeHyp.wrap_arity (H : CodeHyp lenv P) {ind : InductiveId} {c : Nat} {mib oib cb}
    (hl : lookupCtor lenv ind c = some (mib, oib, cb)) (hpos : 0 < mib.npars + cb.nargs) :
    P.arity? (ctorWrapName lenv ind c) = some (mib.npars + cb.nargs) :=
  (H.wrap ind c mib oib cb hl hpos).1

theorem CodeHyp.callDecl_wrap (H : CodeHyp lenv P) {ind : InductiveId} {c : Nat} {mib oib cb}
    (hl : lookupCtor lenv ind c = some (mib, oib, cb)) (hpos : 0 < mib.npars + cb.nargs)
    {ws : List IVal} (hws : ws.length = mib.npars + cb.nargs) :
    Impure.callDecl P 3 (ctorWrapName lenv ind c) ws =
      .ok (.ctor (ctorInfo ind c (mib.npars + cb.nargs)) ws []) :=
  (H.wrap ind c mib oib cb hl hpos).2 ws hws

/-! ## Lists -/

theorem forall2_length {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.length = l2.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall2_length h]

theorem forall2_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} {a : α} {b : β}, List.Forall₂ R l1 l2 → R a b →
      List.Forall₂ R (l1 ++ [a]) (l2 ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h1 h2, h => .cons h1 (forall2_append h2 h)

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} {i : Nat} {a : α}, List.Forall₂ R l1 l2 → l1[i]? = some a →
      ∃ b, l2[i]? = some b ∧ R a b
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons h1 _, h => by simp at h; subst h; exact ⟨_, rfl, h1⟩
  | _, _, i + 1, _, .cons _ h2, h => by simpa using forall2_getElem? h2 (by simpa using h)

/-! ## Inversions of `W` -/

theorem W_box_inv {w : IVal} (h : W lenv O .box w) : w = .pap boxName [] := by
  cases h with
  | box => rfl
  | num h => simp [decV] at h

theorem W_con_sat {ind : InductiveId} {c : Nat} {vs : List EVal} {w : IVal} {mib oib cb}
    (h : W lenv O (.con ind c vs) w) (hl : lookupCtor lenv ind c = some (mib, oib, cb))
    (hn : vs.length = mib.npars + cb.nargs) :
    ∃ ws, w = .ctor (ctorInfo ind c vs.length) ws [] ∧ List.Forall₂ (W lenv O) vs ws := by
  cases h with
  | con _ _ hf => exact ⟨_, rfl, hf⟩
  | conPart hl' hlt _ =>
    rw [hl] at hl'; cases hl'; omega
  | num h => simp [decV] at h

theorem W_con_part {ind : InductiveId} {c : Nat} {vs : List EVal} {w : IVal} {mib oib cb}
    (h : W lenv O (.con ind c vs) w) (hl : lookupCtor lenv ind c = some (mib, oib, cb))
    (hn : vs.length < mib.npars + cb.nargs) :
    ∃ ws, w = .pap (ctorWrapName lenv ind c) ws ∧ List.Forall₂ (W lenv O) vs ws := by
  cases h with
  | con hl' heq _ => rw [hl] at hl'; cases hl'; omega
  | conPart _ _ hf => exact ⟨_, rfl, hf⟩
  | num h => simp [decV] at h

/-! ## `mat` -/

theorem runM_mat_inv {ctx : Ctx} {a : Atom} {st st' : St} {ctx' : Ctx} {x : FVarId}
    (h : runM (mat (ctx, a)) lenv st = .ok ((ctx', x), st')) :
    (∃ x0, a = .var x0 ∧ ctx' = ctx ∘ id ∧ x = x0 ∧ st' = st) ∨
    (∃ ind c xs, a = .pctor ind c 0 xs ∧ x = pbVar st.nextVar ∧
      ctx' = ctx ∘ letV x (.ctor (ctorInfo ind c 0) #[]) ∧ st'.nextVar = st.nextVar + 1) ∨
    (∃ ind c ar xs, a = .pctor ind c ar xs ∧ ar ≠ 0 ∧ x = pbVar st.nextVar ∧
      ctx' = ctx ∘ letV x (.pap (ctorWrapName lenv ind c) (args xs)) ∧
      st'.nextVar = st.nextVar + 1) := by
  simp only [mat, materialize] at h
  obtain ⟨⟨c1, x1⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
  simp only [runM_pure_ok, Prod.mk.injEq] at h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  cases a with
  | var x0 =>
    simp only [runM_pure_ok, Prod.mk.injEq] at h1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
    exact Or.inl ⟨x0, rfl, rfl, rfl, rfl⟩
  | pctor ind c ar xs =>
    by_cases har : ar = 0
    · subst har
      simp only [beq_self_eq_true, if_true, bindV] at h1
      obtain ⟨y, st2, h3, h4⟩ := runM_bind_ok.mp h1
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
      simp only [runM_pure_ok, Prod.mk.injEq] at h4
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
      exact Or.inr (Or.inl ⟨ind, c, xs, rfl, rfl, rfl, rfl⟩)
    · have : (ar == 0) = false := by simpa using har
      simp only [this, Bool.false_eq_true, if_false, bindV] at h1
      obtain ⟨lenv', st2, h3, h4⟩ := runM_bind_ok.mp h1
      cases h3
      obtain ⟨y, st3, h5, h6⟩ := runM_bind_ok.mp h4
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h5
      simp only [runM_pure_ok, Prod.mk.injEq] at h6
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
      exact Or.inr (Or.inr ⟨ind, c, ar, xs, rfl, har, rfl, rfl, rfl⟩)

/-- Allocation of the atom of a compiled term. -/
theorem sim_mat (H : CodeHyp lenv P) {v : EVal} {σ : IEnv} {n : Nat} {ctx : Ctx} {a : Atom}
    {st st' : St} {ctx' : Ctx} {x : FVarId} (hn : n ≤ st.nextVar)
    (h : TermOut lenv P O v σ n st.nextVar ctx a)
    (hr : runM (mat (ctx, a)) lenv st = .ok ((ctx', x), st')) :
    VarOut lenv P O v σ n st'.nextVar ctx' x := by
  intro k Q hk
  rcases runM_mat_inv hr with ⟨x0, rfl, rfl, rfl, rfl⟩ | ⟨ind, c, xs, rfl, rfl, rfl, hst⟩ |
    ⟨ind, c, ar, xs, rfl, har, rfl, rfl, hst⟩
  · exact h k Q hk
  · refine h _ Q fun δ hd ha => ?_
    obtain ⟨vs, ws, mib, oib, cb, rfl, hxs, hf, hl, har, hlt⟩ := ha
    have hvs : vs = [] := by
      rcases hlt with h | ⟨h, _⟩
      · omega
      · exact h
    subst hvs
    cases hf
    have hxs' : xs = [] := by
      have := mapM_find?_length hxs; simpa using this.symm
    subst hxs'
    let val := IVal.ctor (ctorInfo ind c 0) [] []
    obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st.nextVar, val) :: δ) (by
      rw [hst]; exact DomIn.cons hn (by omega) (hd.mono (Nat.le_refl _) (by omega)))
      ⟨val, IEnv.find?_cons_self, W.con hl (by simp; omega) List.Forall₂.nil⟩
    have hlet : Impure.evalLet P 1 (δ ++ σ) (.ctor (ctorInfo ind c 0) (args [])) = .ok val := by
      simp [Impure.evalLet, Impure.argVals, args, ctorInfo, val, bind, Res.bind, pure]
    obtain ⟨m1, hm1⟩ := evalCode_letV (x := pbVar st.nextVar) hlet hm
    exact ⟨m1, R, hm1, hQ⟩
  · refine h _ Q fun δ hd ha => ?_
    obtain ⟨vs, ws, mib, oib, cb, rfl, hxs, hf, hl, har', hlt⟩ := ha
    have hlt' : vs.length < ar := by
      rcases hlt with h | ⟨_, h⟩
      · exact h
      · exact absurd h har
    subst har'
    let val := IVal.pap (ctorWrapName lenv ind c) ws
    obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st.nextVar, val) :: δ) (by
      rw [hst]; exact DomIn.cons hn (by omega) (hd.mono (Nat.le_refl _) (by omega)))
      ⟨val, IEnv.find?_cons_self, W.conPart hl hlt' hf⟩
    have hlen : ws.length = vs.length := (forall2_length hf).symm
    have hlet : Impure.evalLet P 1 (δ ++ σ) (.pap (ctorWrapName lenv ind c) (args xs)) =
        .ok val := by
      simp only [Impure.evalLet, argVals_args hxs, H.wrap_arity hl (by omega)]
      simp [bind, Res.bind, val, hlen, hlt']
    obtain ⟨m1, hm1⟩ := evalCode_letV (x := pbVar st.nextVar) hlet hm
    exact ⟨m1, R, hm1, hQ⟩

end LcnfProof.PassB.N
