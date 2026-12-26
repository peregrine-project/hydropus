import LcnfProof.PassBN.SimClos

/-!
# Simulation lemma of pass B: creation of a fixpoint closure

`fix mfix idx` compiles to a partial application of the global of its definition `idx` to the
captured variables. The global of each definition `i` of the block gets its origin
(`Origin.fix |Γ| mfix i`) from the loop of `compileTerm`, and `compileFix` emits for each a
declaration with the captured variables and the argument as parameters (`compileFix_decls`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

theorem runM_freshFuns {hint : Name} : ∀ {α : Type} (l : List α) {st st' : St} {fs : List Name},
    runM (l.mapM fun _ => freshFun hint) lenv st = .ok (fs, st') →
    fs.length = l.length ∧ st'.nextVar = st.nextVar
  | _, [], st, st', fs, h => by
    simp only [List.mapM_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _, a :: l, st, st', fs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, st1, h1, h2⟩ := runM_bind_ok.mp h
    cases h1
    obtain ⟨ys', st2, h3, h4⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, rfl⟩ := h4
    obtain ⟨h5, h6⟩ := runM_freshFuns l h3
    exact ⟨by simp [h5], h6⟩

/-- A loop whose body records `g a` for each element `a` records all of them. -/
theorem forIn_origins {α : Type} {g : α → Name × Origin}
    {body : α → PUnit → M (ForInStep PUnit)} (hm : ∀ a u, Mono (body a u))
    (hb : ∀ a u st st' r, runM (body a u) lenv st = .ok (r, st') → r = .yield () ∧
      g a ∈ st'.origins) :
    ∀ (l : List α) {st st' : St} {u : PUnit}, runM (ForIn.forIn l PUnit.unit body) lenv st = .ok (u, st') →
      ∀ a ∈ l, g a ∈ st'.origins
  | [], st, st', u, h, a, ha => by simp at ha
  | b :: l, st, st', u, h, a, ha => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, hg⟩ := hb b _ _ _ _ h1
    simp only at h2
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨os, hos⟩ := ((Mono.forIn hm l _).le _ _ _ _ h2).origins
      rw [hos]; exact List.mem_append_right _ hg
    · exact forIn_origins hm hb l h2 a ha

theorem runM_fixPrelude_qs {n : Nat} {fvs : List Nat} {fs : List Name} {st st' : St}
    {r : List FVarId × FVarId × Ctx × List FVarId}
    (h : runM (fixPrelude n fvs fs) lenv st = .ok (r, st')) : r.1.length = fvs.length := by
  simp only [fixPrelude] at h
  obtain ⟨qs, st1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := runM_freshVars _ h1
  obtain ⟨x, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨cy, st3, h5, h6⟩ := runM_bind_ok.mp h4
  simp only [runM_pure_ok] at h6
  obtain ⟨rfl, rfl⟩ := h6
  simp

/-- `compileFix` emits, for each definition `k` of the block, a declaration of the global
`fs[i + k]` with `|fvs| + 1` parameters. -/
theorem compileFix_decls {n : Nat} {fvs : List Nat} {fs : List Name} :
    ∀ (defs : List (@FixDef LBTerm)) (i : Nat) {st st' : St} {u : Unit},
    runM (compileFix n fvs fs i defs) lenv st = .ok (u, st') →
    ∀ k < defs.length, ∃ d ∈ st'.decls.toList, d.name = fs.getD (i + k) .anonymous ∧
      d.params.size = fvs.length + 1
  | [], i, st, st', u, h, k, hk => by simp at hk
  | ⟨na, b, ra⟩ :: ds, i, st, st', u, h, k, hk => by
    have key : ∀ (qs : List FVarId) (x : FVarId) (body : Code .impure) (st1 st2 : St),
        qs.length = fvs.length →
        runM (emitDecl (mkDecl (fs.getD i .anonymous) (qs ++ [x]) body)) lenv st1 = .ok ((), st2) →
        runM (compileFix n fvs fs (i + 1) ds) lenv st2 = .ok (u, st') →
        ∃ d ∈ st'.decls.toList, d.name = fs.getD (i + k) .anonymous ∧
          d.params.size = fvs.length + 1 := by
      intro qs x body st1 st2 hq he hr
      cases he
      cases k with
      | zero =>
        obtain ⟨ds', hds⟩ := ((compileFix_mono _ _ _ _ _).le _ _ _ _ hr).decls
        refine ⟨mkDecl (fs.getD i .anonymous) (qs ++ [x]) body, ?_, by simp [mkDecl], ?_⟩
        · rw [hds]; simp
        · simp [mkDecl_params_size, hq]
      | succ k =>
        obtain ⟨d, hd, h1, h2⟩ := compileFix_decls ds (i + 1) hr k (by simp at hk; omega)
        exact ⟨d, hd, by rw [h1]; congr 1; omega, h2⟩
    cases b
    case lambda nb bb =>
      simp only [compileFix] at h
      obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
      have hq := runM_fixPrelude_qs h1
      obtain ⟨cb0, st2, h3, h4⟩ := runM_bind_ok.mp h2
      obtain ⟨⟨cb, r⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
      obtain ⟨u1, st4, h7, h8⟩ := runM_bind_ok.mp h6
      exact key qs x _ st3 st4 hq h7 h8
    all_goals
      simp only [compileFix] at h
      obtain ⟨⟨qs, x, cv, Γ'⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
      have hq := runM_fixPrelude_qs h1
      obtain ⟨cb0, st2, h3, h4⟩ := runM_bind_ok.mp h2
      obtain ⟨⟨cb, v⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
      obtain ⟨⟨ca, r⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
      obtain ⟨u1, st5, h9, h10⟩ := runM_bind_ok.mp h8
      exact key qs x _ st4 st5 hq h9 h10

theorem sim_fix {R : List Kername} {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    TermSim lenv P O R ρ (.fix mfix idx) (.cfix ρ mfix idx) := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hc hst
  simp only [compileTerm] at hc
  obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨rfl, hus⟩ := runM_lookupAll h1
  obtain ⟨fs, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨hfsl, hst2⟩ := runM_freshFuns _ h3
  obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
  obtain ⟨u2, st4, h7, h8⟩ := runM_bind_ok.mp h6
  have hmono3 := (Mono.forIn (fun _ _ => by repeat nmono_step) _ _).le _ _ _ _ h5
  have horig := forIn_origins (g := fun p => (p.1, Origin.fix Γ.length mfix p.2))
    (fun _ _ => by repeat nmono_step) (fun p _ st st' r h => by
      obtain ⟨f, i⟩ := p
      simp only at h
      obtain ⟨u, st1, h1, h2⟩ := runM_bind_ok.mp h
      cases h1
      simp only [runM_pure_ok] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, List.mem_cons_self ..⟩) _ h5
  have hdecls := compileFix_decls mfix 0 h7
  have le34 := (compileFix_mono _ _ _ _ _).le _ _ _ _ h7
  split at h8
  · rename_i f hf
    simp only [bindV] at h8
    obtain ⟨⟨c, y⟩, st5, h9, h10⟩ := runM_bind_ok.mp h8
    obtain ⟨y', st6, h11, h12⟩ := runM_bind_ok.mp h9
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h11
    simp only [runM_pure_ok, Prod.mk.injEq] at h12 h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h12
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    have hidx : idx < fs.length := (List.getElem?_eq_some_iff.mp hf).1
    have hfidx : fs[idx] = f := (List.getElem?_eq_some_iff.mp hf).2
    -- the origin of `f`
    have hmem : (f, idx) ∈ fs.zip (List.range fs.length) := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidx], by simp [hfidx]⟩
    have hO : O f = some (.fix Γ.length mfix idx) := by
      have := horig _ hmem
      obtain ⟨os, hos⟩ := le34.origins
      exact hst.2 _ _ (by simp only; rw [hos]; exact List.mem_append_right _ this)
    -- the declaration of `f`
    obtain ⟨d, hd, hdn, hdp⟩ := hdecls idx (by omega)
    have hdP : P.decl? f = some d := by
      have := hst.1 d (by simp only [Array.toList_push] at hd ⊢; exact hd)
      rw [hdn, Nat.zero_add, List.getD_eq_getElem?_getD, hf] at this
      simpa using this
    have har : P.arity? f = some ((freeAboveD Γ.length mfix.length mfix).length + 1) := by
      simp [IProg.arity?, hdP, hdp]
    obtain ⟨ws, hws, hfw⟩ := captured_rel hρ (fun i hi => hsc i (by
      simp only [freeAboveD, List.mem_filter] at hi
      simpa [occ] using hi.2)) hus
    have hwl : ws.length = (freeAboveD Γ.length mfix.length mfix).length := by
      rw [← forall2_length hfw]; simp
    have hn : st1.nextVar ≤ st4.nextVar := by
      have := (hmono3.trans le34).nextVar; omega
    intro k Q hk
    obtain ⟨m, R0, hm, hQ⟩ := hk [(pbVar st4.nextVar, .pap f ws)]
      (DomIn.cons hn (by simp) DomIn.nil)
      ⟨_, IEnv.find?_cons_self, W.cfix (by rw [← hρ.1]; exact hO) (by rw [← hρ.1]; exact hfw)⟩
    have hlet : Impure.evalLet P 1 σ (.pap f (args us)) = .ok (.pap f ws) := by
      simp [Impure.evalLet, argVals_args hws, har, hwl, bind, Res.bind]
    obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
    exact ⟨m1, R0, hm1, hQ⟩
  · cases h8

end LcnfProof.PassB.N
