import LcnfProof.PassBN.Inv

/-!
#The compile invariant, by induction on the term
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin} {R : List Kername}

set_option maxHeartbeats 2000000 in
mutual
theorem compileTerm_good (Γ : List FVarId) :
    ∀ t, Scoped Γ.length t → ConstsIn R t → Good lenv P O R (compileTerm Γ t)
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ | .const _, _, _
  | .construct _ _ [], _, _ | .construct _ _ (_ :: _), _, _ => by
    simp only [compileTerm]; repeat ngood_step'
  | .lambda na b, hs, hc => by
    have hocc : ∀ i, occ (i + 1) b = true → i < Γ.length := fun i hi => hs i (by simpa [occ] using hi)
    have hcb : ∀ kn ∈ constsOf b, kn ∈ R := fun kn hk => hc kn (by simpa [constsOf] using hk)
    have ihb : ∀ Γ' : List FVarId, Γ'.length = Γ.length + 1 → Good lenv P O R (compileTerm Γ' b) :=
      fun Γ' hl => compileTerm_good Γ' b (fun i hi => by
        cases i with
        | zero => omega
        | succ i => have := hocc i hi; omega) hcb
    cases hne : encLit? (.lambda na b) with
    | some n => simp only [compileTerm, hne]; repeat ngood_step'
    | none =>
      refine ⟨(compileTerm_mono Γ _).le lenv, fun st r st' h hst => ?_⟩
      obtain ⟨-, hcode⟩ := lambda_code hne h hst hocc hcb
      simp only [compileTerm, hne] at h
      obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨rfl, -⟩ := runM_lookupAll h1
      obtain ⟨f, st2, h3, h4⟩ := runM_bind_ok.mp h2
      cases h3
      obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
      cases h5
      obtain ⟨ps, st4, h7, h8⟩ := runM_bind_ok.mp h6
      obtain ⟨rfl, rfl⟩ := runM_freshVars _ h7
      obtain ⟨x, st5, h9, h10⟩ := runM_bind_ok.mp h8
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
      obtain ⟨⟨c0, a0⟩, st6, h11, h12⟩ := runM_bind_ok.mp h10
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
      have le67 := (Good.mat (lenv := lenv) (P := P) (O := O) (R := R) _).le _ _ _ h13
      have hst7 : StIn P O st7 := hst.mono (St.Le.push_fresh _ _)
      have hN := ((ihb _ (by simp [liftEnv_length])).code _ _ _ h11 (hst7.mono le67)).trans
        ((Good.mat (lenv := lenv) (P := P) (O := O) (R := R) _).code _ _ _ h13 hst7)
      intro p hp
      rcases hN p hp with hp' | hp'
      · simp only [List.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · exact Or.inr hcode
        · exact Or.inl hp'
      · exact Or.inr hp'
  | .letIn _ b0 b1, hs, hc => by
    have ih0 := compileTerm_good Γ b0 (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    have ih1 : ∀ x, Good lenv P O R (compileTerm (x :: Γ) b1) := fun x =>
      compileTerm_good _ b1 (fun i hi => by
        cases i with
        | zero => simp
        | succ i => have := hs i (by simp [occ, hi]); simp; omega)
        (fun kn hk => hc kn (by simp [constsOf, hk]))
    simp only [compileTerm]
    repeat (first | exact ih0 | exact ih1 _ | ngood_step')
  | .app f a, hs, hc => by
    have ihf := compileTerm_good Γ f (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    have iha := compileTerm_good Γ a (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    rw [compileTerm_app]
    exact Good.appNat f (compileArgs_good Γ f (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))) iha ihf
  | .proj _ d, hs, hc => by
    have ihd := compileTerm_good Γ d (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    simp only [compileTerm]
    repeat (first | exact ihd | ngood_step')
  | .case (ind, pars) d [], hs, hc => by
    have ihd := compileTerm_good Γ d (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    have hbr : ∀ (ns : List BinderName) (t : LBTerm), (ns, t) ∈ [] → Scoped (ns.length + Γ.length) t ∧ ConstsIn R t :=
      fun ns t hm => ⟨fun i hi => by
        by_cases hlt : i < ns.length
        · omega
        · have := hs (i - ns.length) (by
            simp only [occ, Bool.or_eq_true]
            exact Or.inr (occB_of_mem hm (by rw [Nat.sub_add_cancel (by omega)]; exact hi)))
          omega,
        fun kn hk => hc kn (by simp [constsOf, constsOfB_of_mem hm kn hk])⟩
    have ihalts : ∀ x j, Good lenv P O R (compileAlts Γ ind pars x j 0 []) := fun x j =>
      compileAlts_good Γ ind pars x j 0 [] hbr
    simp only [compileTerm]
    repeat (first | exact ihd | exact ihalts _ _ |
      (refine Good.bind_run (Good.boxes _) fun q s s' hq => ?_
       obtain ⟨cb, ys⟩ := q
       exact Good.bind (ihbr ys (runM_boxes_length _ hq)) fun _ => Good.pure _) |
      ngood_step')
  | .case (ind, pars) d [(ns0, f)], hs, hc => by
    have ihd := compileTerm_good Γ d (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    have hbr : ∀ (ns : List BinderName) (t : LBTerm), (ns, t) ∈ [(ns0, f)] → Scoped (ns.length + Γ.length) t ∧ ConstsIn R t :=
      fun ns t hm => ⟨fun i hi => by
        by_cases hlt : i < ns.length
        · omega
        · have := hs (i - ns.length) (by
            simp only [occ, Bool.or_eq_true]
            exact Or.inr (occB_of_mem hm (by rw [Nat.sub_add_cancel (by omega)]; exact hi)))
          omega,
        fun kn hk => hc kn (by simp [constsOf, constsOfB_of_mem hm kn hk])⟩
    have ihalts : ∀ x j, Good lenv P O R (compileAlts Γ ind pars x j 0 [(ns0, f)]) := fun x j =>
      compileAlts_good Γ ind pars x j 0 [(ns0, f)] hbr
    have ihbr : ∀ ys : List FVarId, ys.length = ns0.length →
        Good lenv P O R (compileTerm (ys ++ Γ) f) := fun ys hl =>
      compileTerm_good _ f (by simpa [hl] using (hbr ns0 f (List.mem_singleton_self _)).1)
        (hbr ns0 f (List.mem_singleton_self _)).2
    simp only [compileTerm]
    repeat (first | exact ihd | exact ihalts _ _ |
      (refine Good.bind_run (Good.boxes _) fun q s s' hq => ?_
       obtain ⟨cb, ys⟩ := q
       exact Good.bind (ihbr ys (runM_boxes_length _ hq)) fun _ => Good.pure _) |
      ngood_step')
  | .case (ind, pars) d (b1 :: b2 :: brs), hs, hc => by
    have ihd := compileTerm_good Γ d (fun i hi => hs i (by simp [occ, hi]))
      (fun kn hk => hc kn (by simp [constsOf, hk]))
    have hbr : ∀ (ns : List BinderName) (t : LBTerm), (ns, t) ∈ (b1 :: b2 :: brs) → Scoped (ns.length + Γ.length) t ∧ ConstsIn R t :=
      fun ns t hm => ⟨fun i hi => by
        by_cases hlt : i < ns.length
        · omega
        · have := hs (i - ns.length) (by
            simp only [occ, Bool.or_eq_true]
            exact Or.inr (occB_of_mem hm (by rw [Nat.sub_add_cancel (by omega)]; exact hi)))
          omega,
        fun kn hk => hc kn (by simp [constsOf, constsOfB_of_mem hm kn hk])⟩
    have ihalts : ∀ x j, Good lenv P O R (compileAlts Γ ind pars x j 0 (b1 :: b2 :: brs)) := fun x j =>
      compileAlts_good Γ ind pars x j 0 (b1 :: b2 :: brs) hbr
    simp only [compileTerm]
    repeat (first | exact ihd | exact ihalts _ _ |
      (refine Good.bind_run (Good.boxes _) fun q s s' hq => ?_
       obtain ⟨cb, ys⟩ := q
       exact Good.bind (ihbr ys (runM_boxes_length _ hq)) fun _ => Good.pure _) |
      ngood_step')
  | .fix defs idx, hs, hc => by
    have hoccD : ∀ k, occD (k + defs.length) defs = true → k < Γ.length :=
      fun k hk => hs k (by simpa [occ] using hk)
    have hcD : ∀ kn ∈ constsOfD defs, kn ∈ R := fun kn hk => hc kn (by simpa [constsOf] using hk)
    refine ⟨(compileTerm_mono Γ _).le lenv, fun st r st' h hst => ?_⟩
    simp only [compileTerm] at h
    obtain ⟨us, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, -⟩ := runM_lookupAll h1
    obtain ⟨fs, st2, h3, h4⟩ := runM_bind_ok.mp h2
    obtain ⟨hfsl, -⟩ := runM_freshFuns _ h3
    obtain ⟨u1, st3, h5, h6⟩ := runM_bind_ok.mp h4
    obtain ⟨u2, st4, h7, h8⟩ := runM_bind_ok.mp h6
    have ihfix : Good lenv P O R (compileFix Γ.length (freeAboveD Γ.length defs.length defs) fs 0
        defs) := compileFix_good Γ.length (freeAboveD Γ.length defs.length defs) fs 0 defs (fun d hd => ⟨fun k hk => by
        by_cases hlt : k < fs.length
        · omega
        · have := hoccD (k - fs.length) (by
            rw [← hfsl, Nat.sub_add_cancel (by omega)]; exact occD_of_mem hd hk)
          omega, fun kn hk => hcD kn (constsOfD_of_mem hd kn hk)⟩)
    have le34 := ihfix.le _ _ _ h7
    have hmono3 := (Mono.forIn (fun _ _ => by repeat nmono_step) _ _).le _ _ _ _ h5
    have le4 : St.Le st4 st' := by
      split at h8
      · exact (Mono.bind (Mono.bindV _) fun _ => Mono.pure _).le _ _ _ _ h8
      · cases h8
    have hst4 := hst.mono le4
    have horig := forIn_origins (g := fun p => (p.1, Origin.fix Γ.length defs p.2))
      (fun _ _ => by repeat nmono_step) (fun p _ st st' r h => by
        obtain ⟨f, i⟩ := p
        simp only at h
        obtain ⟨u, st1, h1, h2⟩ := runM_bind_ok.mp h
        cases h1
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, List.mem_cons_self ..⟩) _ h5
    have hrec := forIn_origins_inv (g := fun p => (p.1, Origin.fix Γ.length defs p.2))
      (fun p _ st st' r h => by
        obtain ⟨f, i⟩ := p
        simp only at h
        obtain ⟨u, st1, h1, h2⟩ := runM_bind_ok.mp h
        cases h1
        simp only [runM_pure_ok] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, rfl⟩) _ h5
    have hdecls := compileFix_decls defs 0 h7
    have hruns := compileFix_runs defs 0 h7
    -- the code of the global of definition `j`
    have hcode : ∀ j (hj : j < fs.length), OriginCode lenv P O R fs[j] (.fix Γ.length defs j) := by
      intro j hj
      obtain ⟨s, s', dcl, hrun, hle, hmem⟩ := hruns j (by omega)
      have hname := runM_fixDeclM_name hrun
      refine ⟨hoccD, hcD, fs, defs[j], s, s', dcl, by simp, hfsl, by simp [hj], fun j' hj' => ⟨?_, ?_⟩,
        by simpa using hrun, hst4.mono hle, ?_⟩
      · have hm : (fs.getD j' .anonymous, j') ∈ fs.zip (List.range fs.length) := by
          rw [List.mem_iff_getElem]
          exact ⟨j', by simp [hj'], by simp [List.getD_eq_getElem?_getD, hj']⟩
        have := horig _ hm
        obtain ⟨os, hos⟩ := le34.origins
        exact hst4.2 _ _ (by rw [hos]; exact List.mem_append_right _ this)
      · obtain ⟨d, hd, hdn, hdp⟩ := hdecls j' (by omega)
        have := hst4.1 d hd
        rw [hdn, Nat.zero_add] at this
        simp only [IProg.arity?, this, hdp]
      · have := hst4.1 dcl hmem
        rw [hname, Nat.zero_add] at this
        simpa [List.getD_eq_getElem?_getD, hj] using this
    have hN34 := ihfix.code _ _ _ h7 hst4
    have hN12 := (Good.mapM (lenv := lenv) (P := P) (O := O) (R := R)
      (fun _ => Good.freshFun `passB.fix) defs).code _ _ _ h3
      (hst4.mono (hmono3.trans le34))
    have hor : st'.origins = st4.origins := by
      split at h8
      · simp only [bindV] at h8
        obtain ⟨⟨c, y⟩, st5, h9, h10⟩ := runM_bind_ok.mp h8
        obtain ⟨y', st6, h11, h12⟩ := runM_bind_ok.mp h9
        obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h11
        simp only [runM_pure_ok, Prod.mk.injEq] at h12 h10
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h12
        obtain ⟨-, rfl⟩ := h10
        rfl
      · cases h8
    intro p hp
    rw [hor] at hp
    rcases hN34 p hp with hp | hp
    · rcases hrec p hp with hp | ⟨a, ha, rfl⟩
      · exact hN12 p hp
      · rw [List.mem_iff_getElem] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        simp only [List.length_zip, List.length_range, Nat.min_self] at hk
        right
        simpa using hcode k hk
    · exact Or.inr hp

termination_by t _ _ => sizeOf t

theorem compileArgs_good (Γ : List FVarId) :
    ∀ t, Scoped Γ.length t → ConstsIn R t → Good lenv P O R (compileArgs Γ t)
  | .app f a, hs, hc => by
    rw [compileArgs_app]
    exact Good.argSnoc
      (compileArgs_good Γ f (fun i hi => hs i (by simp [occ, hi]))
        (fun kn hk => hc kn (by simp [constsOf, hk])))
      (compileTerm_good Γ a (fun i hi => hs i (by simp [occ, hi]))
        (fun kn hk => hc kn (by simp [constsOf, hk])))
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ | .lambda _ _, _, _
  | .letIn _ _ _, _, _ | .const _, _, _ | .construct _ _ _, _, _ | .case _ _ _, _, _
  | .proj _ _, _, _ | .fix _ _, _, _ => by
    rw [compileArgs_nil Γ (by simp)]; repeat ngood_step'
termination_by t _ _ => sizeOf t

theorem compileAlts_good (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId)
    (c : Nat) : ∀ brs, (∀ ns t, (ns, t) ∈ brs → Scoped (ns.length + Γ.length) t ∧ ConstsIn R t) →
      Good lenv P O R (compileAlts Γ ind pars x j c brs)
  | [], _ => by simp only [compileAlts]; repeat ngood_step'
  | (ns, t) :: brs, hb => by
    have ihr := compileAlts_good Γ ind pars x j (c + 1) brs
      (fun ns' t' hm => hb ns' t' (List.mem_cons_of_mem _ hm))
    simp only [compileAlts]
    refine Good.bind_run (Good.mapM (fun _ => Good.freshVar) _) fun ys s s' hys => ?_
    have hyl : ys.length = ns.length := by rw [(runM_freshVars _ hys).1]; simp
    have iht := compileTerm_good (ys.reverse ++ Γ) t
      (by simpa [hyl] using (hb ns t (List.mem_cons_self ..)).1) (hb ns t (List.mem_cons_self ..)).2
    repeat (first | exact iht | exact ihr | ngood_step')
termination_by brs _ => sizeOf brs

theorem compileFix_good (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ d ∈ defs, Scoped (fs.length + n) d.body ∧ ConstsIn R d.body) →
      Good lenv P O R (compileFix n fvs fs i defs)
  | [], _ => by simp only [compileFix]; repeat ngood_step'
  | ⟨na, b, ra⟩ :: ds, hd => by
    have ihr := compileFix_good n fvs fs (i + 1) ds (fun d hm => hd d (List.mem_cons_of_mem _ hm))
    have h0 := hd _ (List.mem_cons_self ..)
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine Good.bind_run (Good.fixPrelude _ _ _) fun q s s' hq => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := q
      obtain ⟨-, -, -, hΓ, -⟩ := runM_fixPrelude (P := P) hq
      have ih := compileTerm_good (x :: Γ') bb (fun k hk => by
          cases k with
          | zero => simp
          | succ k =>
            have := h0.1 k (by simpa [occ] using hk)
            simp [hΓ, liftEnv_length]; omega)
        (fun kn hk => h0.2 kn (by simpa [constsOf] using hk))
      repeat (first | exact ih | exact ihr | ngood_step')
    all_goals
      simp only [compileFix]
      refine Good.bind_run (Good.fixPrelude _ _ _) fun q s s' hq => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := q
      obtain ⟨-, -, -, hΓ, -⟩ := runM_fixPrelude (P := P) hq
      have ih := compileTerm_good Γ' _ (fun k hk => by
          have := h0.1 k hk
          simp [hΓ, liftEnv_length]; omega) h0.2
      repeat (first | exact ih | exact ihr | ngood_step')
termination_by defs _ => sizeOf defs
end

end LcnfProof.PassB.N
