import LcnfProof.PassBN.Prog

/-!
#The prelude of a fixpoint global: `fixVals`

`CtxRuns P σ δ c`: the context `c` run from `σ` continues as its continuation runs from `δ ++ σ`.
`runM_fixVals`: a run of `fixVals fs qs` from the counter `n` binds the variables
`_pb.n, …, _pb.(n + |fs| - 1)`; variable `n + i` holds `pap fs[|fs| - 1 - i] ws` when `qs` hold
`ws` (`fixBinds`), the order of the fixpoint values in `fixEnv`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-- The context `c` from `σ` runs every continuation as it runs from `δ ++ σ`. -/
def CtxRuns (P : IProg) (σ δ : IEnv) (c : Ctx) : Prop :=
  ∀ (k : Code .impure) (m : Nat) (R : IVal), Impure.evalCode P m (δ ++ σ) k = .ok R →
    ∃ m', Impure.evalCode P m' σ (c k) = .ok R

theorem CtxRuns.id {σ : IEnv} : CtxRuns P σ [] id := fun _ m _ h => ⟨m, h⟩

theorem CtxRuns.comp {σ δ1 δ2 : IEnv} {c1 c2 : Ctx} (h1 : CtxRuns P σ δ1 c1)
    (h2 : CtxRuns P (δ1 ++ σ) δ2 c2) : CtxRuns P σ (δ2 ++ δ1) (c1 ∘ c2) := by
  intro k m R h
  rw [List.append_assoc] at h
  obtain ⟨m', h'⟩ := h2 k m R h
  exact h1 _ m' R h'

theorem CtxRuns.letV {σ : IEnv} {x : FVarId} {e : LetValue .impure} {n : Nat} {w : IVal}
    (h : Impure.evalLet P n σ e = .ok w) : CtxRuns P σ [(x, w)] (letV x e) :=
  fun _ _ _ hk => evalCode_letV h hk

/-- The bindings of the fixpoint values `a, …, a + k - 1` to the variables `base, …`
(the newest first). -/
def fixBinds (fs : List Name) (ws : List IVal) : Nat → Nat → Nat → IEnv
  | _, _, 0 => []
  | base, a, k + 1 => fixBinds fs ws (base + 1) (a + 1) k ++
      [(pbVar base, .pap (fs.getD (fs.length - 1 - a) .anonymous) ws)]

theorem fixBinds_domIn (fs : List Name) (ws : List IVal) :
    ∀ (base a k : Nat), DomIn base (base + k) (fixBinds fs ws base a k)
  | _, _, 0 => DomIn.nil
  | base, a, k + 1 => by
    simp only [fixBinds]
    refine DomIn.append ((fixBinds_domIn fs ws (base + 1) (a + 1) k).mono (by omega) (by omega)) ?_
    exact DomIn.cons (by omega) (by omega) DomIn.nil

theorem fixBinds_find? (fs : List Name) (ws : List IVal) :
    ∀ (base a k j : Nat), j < k →
      IEnv.find? (fixBinds fs ws base a k) (pbVar (base + j)) =
        some (.pap (fs.getD (fs.length - 1 - (a + j)) .anonymous) ws)
  | _, _, 0, j, h => by omega
  | base, a, k + 1, j, h => by
    simp only [fixBinds]
    rw [IEnv.find?_append]
    cases j with
    | zero =>
      have : IEnv.find? (fixBinds fs ws (base + 1) (a + 1) k) (pbVar (base + 0)) = none :=
        (fixBinds_domIn fs ws (base + 1) (a + 1) k).find?_none fun m hm e => by
          have := pbVar_inj.mp e; omega
      rw [this]
      simp [IEnv.find?]
    | succ j =>
      have := fixBinds_find? fs ws (base + 1) (a + 1) k j (by omega)
      rw [show base + (j + 1) = base + 1 + j by omega, this]
      simp only [Option.some_or]
      congr 3; omega

/-- The loop of `fixVals`, over `a, …, a + k - 1`. -/
theorem runM_fixVals_loop (fs : List Name) (qs : List FVarId) :
    ∀ (k a : Nat) (c0 : Ctx) (ys0 : List FVarId) (st st' : St) (r : Ctx × List FVarId),
    runM (ForIn.forIn (List.range' a k) (c0, ys0) fun i (s : Ctx × List FVarId) =>
      (do
        let __x ← bindV (LetValue.pap (fs.getD (fs.length - 1 - i) Name.anonymous) (args qs))
        match __x with
        | (c', y) => pure (ForInStep.yield (s.1 ∘ c', s.2 ++ [y])) : M (ForInStep (Ctx × List FVarId))))
      lenv st = .ok (r, st') →
    st' = { st with nextVar := st.nextVar + k } ∧
      r.2 = ys0 ++ (List.range k).map (fun j => pbVar (st.nextVar + j)) ∧
      ∃ cl : Ctx, r.1 = c0 ∘ cl ∧
        ∀ (σ : IEnv) (ws : List IVal), qs.mapM (IEnv.find? σ) = some ws →
          FreshFrom st.nextVar σ →
          (∀ j < k, P.arity? (fs.getD (fs.length - 1 - (a + j)) .anonymous) = some (qs.length + 1)) →
          CtxRuns P σ (fixBinds fs ws st.nextVar a k) cl
  | 0, a, c0, ys0, st, st', r, h => by
    simp only [List.range'_zero, List.forIn_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, by simp, id, rfl, ?_⟩
    intro σ ws _ _ _
    exact CtxRuns.id
  | k + 1, a, c0, ys0, st, st', r, h => by
    rw [List.range'_succ, List.forIn_cons] at h
    obtain ⟨st1r, st1, h1, h2⟩ := runM_bind_ok.mp h
    simp only [bindV] at h1
    obtain ⟨⟨c', y⟩, st2, h3, h4⟩ := runM_bind_ok.mp h1
    obtain ⟨y', st3, h5, h6⟩ := runM_bind_ok.mp h3
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h5
    simp only [runM_pure_ok, Prod.mk.injEq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only at h2
    obtain ⟨hst', hr2, cl, hr1, hcl⟩ := runM_fixVals_loop fs qs k (a + 1) _ _ _ _ _ h2
    refine ⟨by rw [hst']; simp; omega, ?_, letV (pbVar st.nextVar)
      (.pap (fs.getD (fs.length - 1 - a) Name.anonymous) (args qs)) ∘ cl, by rw [hr1]; rfl, ?_⟩
    · rw [hr2, List.range_succ_eq_map]
      simp only [List.append_assoc, List.map_cons, List.map_map]
      simp only [List.cons_append, List.nil_append, Nat.add_zero]
      congr 2
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply]; congr 1; omega
    · intro σ ws hws hfr har
      have har0 := har 0 (by omega)
      simp only [Nat.add_zero] at har0
      have hwl : ws.length = qs.length := mapM_find?_length hws
      have hlet : Impure.evalLet P 1 σ (.pap (fs.getD (fs.length - 1 - a) .anonymous) (args qs)) =
          .ok (.pap (fs.getD (fs.length - 1 - a) .anonymous) ws) := by
        simp only [Impure.evalLet, argVals_args hws, har0]
        simp [bind, Res.bind, hwl]
      have h1 := CtxRuns.letV (x := pbVar st.nextVar) hlet
      have hd : DomIn st.nextVar (st.nextVar + 1)
          [(pbVar st.nextVar, IVal.pap (fs.getD (fs.length - 1 - a) .anonymous) ws)] :=
        DomIn.cons (Nat.le_refl _) (by omega) DomIn.nil
      have h2 := hcl ([(pbVar st.nextVar, IVal.pap (fs.getD (fs.length - 1 - a) .anonymous) ws)] ++ σ)
        ws (mapM_find?_append hd hfr hws) (hfr.append hd (Nat.le_succ _))
        (fun j hj => by have := har (j + 1) (by omega); rw [← this]; congr 3; omega)
      have := CtxRuns.comp h1 h2
      simpa [fixBinds] using this

theorem runM_fixVals {fs : List Name} {qs : List FVarId} {st st' : St} {cv : Ctx}
    {ys : List FVarId} (h : runM (fixVals fs qs) lenv st = .ok ((cv, ys), st')) :
    st' = { st with nextVar := st.nextVar + fs.length } ∧
      ys = (List.range fs.length).map (fun j => pbVar (st.nextVar + j)) ∧
      ∀ (σ : IEnv) (ws : List IVal), qs.mapM (IEnv.find? σ) = some ws →
        FreshFrom st.nextVar σ →
        (∀ j < fs.length, P.arity? (fs.getD (fs.length - 1 - j) .anonymous) = some (qs.length + 1)) →
        CtxRuns P σ (fixBinds fs ws st.nextVar 0 fs.length) cv := by
  simp only [fixVals] at h
  obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
  simp only [runM_pure_ok, Prod.mk.injEq] at h2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
  rw [List.range_eq_range'] at h1
  obtain ⟨hst, hr2, cl, hr1, hcl⟩ := runM_fixVals_loop (P := P) fs qs _ 0 id [] st _ r h1
  refine ⟨hst, by simpa using hr2, fun σ ws hws hfr har => ?_⟩
  rw [hr1]
  exact hcl σ ws hws hfr (fun j hj => by simpa using har j hj)

theorem runM_fixPrelude {n : Nat} {fvs : List Nat} {fs : List Name} {st st' : St}
    {qs : List FVarId} {x : FVarId} {cv : Ctx} {Γ' : List FVarId}
    (h : runM (fixPrelude n fvs fs) lenv st = .ok ((qs, x, cv, Γ'), st')) :
    qs = (List.range fvs.length).map (fun j => pbVar (st.nextVar + j)) ∧
      x = pbVar (st.nextVar + fvs.length) ∧
      st' = { st with nextVar := st.nextVar + fvs.length + 1 + fs.length } ∧
      Γ' = (List.range fs.length).map (fun j => pbVar (st.nextVar + fvs.length + 1 + j)) ++
        liftEnv n fvs qs ∧
      ∀ (σ : IEnv) (ws : List IVal), qs.mapM (IEnv.find? σ) = some ws →
        FreshFrom (st.nextVar + fvs.length + 1) σ →
        (∀ j < fs.length, P.arity? (fs.getD (fs.length - 1 - j) .anonymous) = some (qs.length + 1)) →
        CtxRuns P σ (fixBinds fs ws (st.nextVar + fvs.length + 1) 0 fs.length) cv := by
  simp only [fixPrelude] at h
  obtain ⟨qs', st1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := runM_freshVars _ h1
  obtain ⟨x', st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
  obtain ⟨⟨cv', ys⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
  simp only [runM_pure_ok, Prod.mk.injEq] at h6
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h6
  obtain ⟨hst, hys, hcv⟩ := runM_fixVals (P := P) h5
  refine ⟨rfl, rfl, by rw [hst], by rw [hys], hcv⟩

end LcnfProof.PassB.N
