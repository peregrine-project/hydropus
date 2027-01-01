import LcnfProof.PassBN.Names

/-!
#Unique names of the lifted globals, by induction on the term

`compileTerm_fresh`/`compileAlts_fresh`/`compileFix_names`: the compilation adds declarations and
origins with distinct lifted names numbered in the range of the counter. `compileFix` emits, in
addition, the globals `fs` of its block, which the caller numbered before.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations}

/-- The names of the globals of definitions `i, …, i + k - 1` of a block. -/
def fixNames (fs : List Name) (i k : Nat) : List Name :=
  (List.range k).map fun j => fs.getD (i + j) .anonymous

theorem fixNames_succ (fs : List Name) (i k : Nat) :
    fixNames fs i (k + 1) = fs.getD i .anonymous :: fixNames fs (i + 1) k := by
  simp only [fixNames, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _; simp only [Function.comp_apply]; congr 1; omega

set_option maxHeartbeats 2000000 in
mutual
theorem compileTerm_fresh (Γ : List FVarId) : ∀ t, Fresh lenv (compileTerm Γ t)
  | .box | .bvar _ | .fvar _ | .prim _ | .const _ | .construct _ _ [] | .construct _ _ (_ :: _) => by
    simp only [compileTerm]; repeat nfresh_step'
  | .lambda na b => by
    cases hne : encLit? (.lambda na b) with
    | some n => simp only [compileTerm, hne]; repeat nfresh_step'
    | none =>
      refine ⟨fun st r st' h => ?_⟩
      simp only [compileTerm, hne] at h
      obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨rfl, -⟩ := runM_lookupAll h1
      obtain ⟨f, st2, h3, h4⟩ := runM_bind_ok.mp h2
      cases h3
      obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
      cases h5
      obtain ⟨ps, st4, h7, h8⟩ := runM_bind_ok.mp h6
      obtain ⟨x, st5, h9, h10⟩ := runM_bind_ok.mp h8
      obtain ⟨⟨c0, a0⟩, st6, h11, h12⟩ := runM_bind_ok.mp h10
      obtain ⟨⟨cb, r⟩, st7, h13, h14⟩ := runM_bind_ok.mp h12
      obtain ⟨u2, st8, h15, h16⟩ := runM_bind_ok.mp h14
      cases h15
      have hA : NamesOK [] st1 (St.mk st1.nextVar (st1.nextFun + 1) st1.decls
          ((Name.num `passB.lam st1.nextFun, Origin.lam Γ.length b) :: st1.origins)) :=
        ⟨Nat.le_succ _, [], [(Name.num `passB.lam st1.nextFun, Origin.lam Γ.length b)], by simp,
          by simp, by simp, by simp, by simp, by simp [LiftedIn]⟩
      have hB := (((Fresh.mapM (fun _ => Fresh.freshVar) _).run _ _ _ h7).trans
        (Fresh.freshVar.run _ _ _ h9)).trans
        (((compileTerm_fresh _ b).run _ _ _ h11).trans ((Fresh.mat _).run _ _ _ h13))
      have hC := NamesOK.emit st7 (mkDecl (Name.num `passB.lam st1.nextFun)
        (ps ++ [x]) (cb (.return r)))
      have hD := (Fresh.bind (Fresh.bindV (lenv := lenv) _) fun _ => Fresh.pure _).run _ _ _ h16
      have hBC := NamesOK.trans_E hB hC (by simp) (fun m hm y hl => by
        simp [mkDecl] at hm; subst hm
        obtain ⟨k, hk, -, e⟩ := hl
        simp at e hk; omega) (by simp)
      exact (NamesOK.trans_rec hA rfl hBC (fun m hm => by
        simp [mkDecl] at hm; subst hm; exact ⟨_, Nat.le_refl _, Nat.lt_succ_self _, Or.inl rfl⟩)).trans hD
  | .letIn _ b0 b1 => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_fresh _ b0 | exact compileTerm_fresh _ b1 | nfresh_step')
  | .app f a => by
    rw [compileTerm_app]
    exact Fresh.appNat f (compileArgs_fresh Γ f) (compileTerm_fresh Γ a) (compileTerm_fresh Γ f)
  | .proj _ d => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_fresh _ d | nfresh_step')
  | .case (ind, pars) d [] => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_fresh _ d | exact compileAlts_fresh _ _ _ _ _ _ _ | nfresh_step')
  | .case (ind, pars) d [(ns, f)] => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_fresh _ d | exact compileTerm_fresh _ f |
      exact compileAlts_fresh _ _ _ _ _ _ _ | nfresh_step')
  | .case (ind, pars) d (b1 :: b2 :: brs) => by
    simp only [compileTerm]
    repeat (first | exact compileTerm_fresh _ d | exact compileAlts_fresh _ _ _ _ _ _ _ | nfresh_step')
  | .fix defs idx => by
    refine ⟨fun st r st' h => ?_⟩
    simp only [compileTerm] at h
    obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, -⟩ := runM_lookupAll h1
    obtain ⟨fs, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨hfs, rfl⟩ := runM_freshFuns_eq _ h3
    obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨u2, st4, h7, h8⟩ := runM_bind_ok.mp h6
    have hrec := forIn_record (g := fun p => (p.1, Origin.fix Γ.length defs p.2))
      (fun p _ st st' r h => by
        obtain ⟨f, i⟩ := p
        simp only at h
        obtain ⟨u, st1, h1, h2⟩ := runM_bind_ok.mp h
        cases h1
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, rfl⟩) _ h5
    subst hrec
    have hfl : fs.length = defs.length := by simp [hfs]
    have hfnd : fs.Nodup := by
      rw [hfs]
      show List.Pairwise (· ≠ ·) _
      rw [List.pairwise_map]
      exact List.nodup_range.imp fun hne e => hne (by simpa using e)
    have hfix : fixNames fs 0 defs.length = fs := by
      apply List.ext_getElem (by simp [fixNames, hfl])
      intro j h1 h2
      simp only [fixNames, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    have hzip : (fs.zip (List.range fs.length)).map (fun p => p.1) = fs := by
      rw [List.map_fst_zip]; simp
    have hA : NamesOK [] st1 (St.mk st1.nextVar (st1.nextFun + defs.length) st1.decls
        (((fs.zip (List.range fs.length)).map
          (fun p => (p.1, Origin.fix Γ.length defs p.2))).reverse ++ st1.origins)) := by
      refine ⟨by simp, [], _, by simp, rfl, by simp, ?_, by simp, ?_⟩
      · rw [List.map_reverse, List.map_map]
        refine List.pairwise_reverse.mpr ?_
        have : ((fun (q : Name × Origin) => q.1) ∘ fun p => (p.1, Origin.fix Γ.length defs p.2)) =
            (fun p : Name × Nat => p.1) := rfl
        rw [this, hzip]; exact hfnd.imp Ne.symm
      · intro p hp
        simp only [List.mem_reverse, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        have hq1 := (List.of_mem_zip hq).1
        simp only [hfs, List.mem_map, List.mem_range] at hq1
        obtain ⟨k, hk, e⟩ := hq1
        exact ⟨st1.nextFun + k, by omega,
          by show st1.nextFun + k < st1.nextFun + defs.length; omega, Or.inr e.symm⟩
    have hB := compileFix_names _ _ fs defs 0 _ _ _ h7 (fun n hn x hl => by
        rw [hfix] at hn
        simp only [hfs, List.mem_map, List.mem_range] at hn
        obtain ⟨k, hk, rfl⟩ := hn
        obtain ⟨k', hk', -, e⟩ := hl
        change st1.nextFun + defs.length ≤ k' at hk'
        simp at e; omega) (by rw [hfix]; exact hfnd)
    have hAB := NamesOK.trans_rec hA rfl hB (fun n hn => by
        rw [hfix] at hn
        simp only [hfs, List.mem_map, List.mem_range] at hn
        obtain ⟨k, hk, rfl⟩ := hn
        exact ⟨st1.nextFun + k, by simp, by simp; omega, Or.inr rfl⟩)
    split at h8
    · exact hAB.trans ((Fresh.bind (Fresh.bindV (lenv := lenv) _) fun _ => Fresh.pure _).run _ _ _ h8)
    · cases h8
termination_by t => sizeOf t

theorem compileArgs_fresh (Γ : List FVarId) : ∀ t, Fresh lenv (compileArgs Γ t)
  | .app f a => by
    rw [compileArgs_app]; exact Fresh.argSnoc (compileArgs_fresh Γ f) (compileTerm_fresh Γ a)
  | .box | .bvar _ | .fvar _ | .prim _ | .lambda _ _ | .letIn _ _ _ | .const _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => by
    rw [compileArgs_nil Γ (by simp)]; repeat nfresh_step'
termination_by t => sizeOf t

theorem compileAlts_fresh (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId)
    (c : Nat) : ∀ brs, Fresh lenv (compileAlts Γ ind pars x j c brs)
  | [] => by simp only [compileAlts]; repeat nfresh_step'
  | (ns, t) :: brs => by
    simp only [compileAlts]
    repeat (first | exact compileTerm_fresh _ t | exact compileAlts_fresh _ _ _ _ _ _ brs |
      nfresh_step')
termination_by brs => sizeOf brs

theorem compileFix_names (n : Nat) (fvs : List Nat) (fs : List Name) :
    ∀ (defs : List (@FixDef LBTerm)) (i : Nat) (st : St) (u : Unit) (st' : St),
    runM (compileFix n fvs fs i defs) lenv st = .ok (u, st') →
    (∀ m ∈ fixNames fs i defs.length, ∀ x, ¬ LiftedIn st.nextFun x m) →
    (fixNames fs i defs.length).Nodup →
    NamesOK (fixNames fs i defs.length) st st'
  | [], i, st, u, st', h, _, _ => by
    simp only [compileFix, runM_pure_ok] at h
    obtain ⟨-, rfl⟩ := h
    exact NamesOK.of_eq rfl rfl (Nat.le_refl _)
  | ⟨na, b, ra⟩ :: ds, i, st, u, st', h, hE, hnd => by
    have hfd : Fresh lenv (fixDeclM n fvs fs i ⟨na, b, ra⟩) := by
      cases b <;> simp only [fixDeclM] <;>
        repeat (first | exact compileTerm_fresh _ _ | nfresh_step')
    obtain ⟨dcl, s1, h1, h2⟩ := runM_compileFix_cons h
    have hname := runM_fixDeclM_name h1
    have hN1 := hfd.run _ _ _ h1
    rw [List.length_cons, fixNames_succ] at hE hnd ⊢
    have hN3 := compileFix_names n fvs fs ds (i + 1) _ _ _ h2
      (fun m hm x hl => hE m (List.mem_cons_of_mem _ hm) x (hl.mono hN1.1 (Nat.le_refl _)))
      (List.nodup_cons.mp hnd).2
    have hN2 := NamesOK.emit s1 dcl
    rw [hname] at hN2
    have hN23 := NamesOK.trans_E hN2 hN3
      (fun m hm x hl => hE m (by simp at hm; simp [hm]) x (hl.mono hN1.1 (Nat.le_refl _)))
      (fun m hm x hl => hE m (List.mem_cons_of_mem _ hm) x (hl.mono hN1.1 (Nat.le_refl _)))
      (fun m hm => by simp at hm; subst hm; exact (List.nodup_cons.mp hnd).1)
    have := NamesOK.trans_E hN1 hN23 (by simp)
      (fun m hm x => by
        rcases List.mem_append.mp hm with hm | hm
        · simp at hm; subst hm; exact hE _ (List.mem_cons_self ..) x
        · exact hE m (List.mem_cons_of_mem _ hm) x)
      (by simp)
    simpa using this
termination_by defs => sizeOf defs
end

end LcnfProof.PassB.N
