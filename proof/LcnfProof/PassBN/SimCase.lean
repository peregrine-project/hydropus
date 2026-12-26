import LcnfProof.PassBN.SimConst

/-!
#Simulation lemmas of pass B: `case`

`case` on a proof (`caseBox`): the discriminant is evaluated, the fields are bound to `□`
(`boxes`), the branch follows. `case` on a constructor value (`caseCon`): `cases` on the tag, the
alternative of the constructor projects the fields and jumps to the join point that holds the rest
of the code.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-! ## `boxes` -/

theorem sim_boxes (H : CodeHyp lenv P) : ∀ (n : Nat) {st st' : St} {cb : Ctx} {ys : List FVarId},
    runM (boxes n) lenv st = .ok ((cb, ys), st') →
    st'.nextVar = st.nextVar + n ∧ ys.length = n ∧
    ∃ δ, DomIn st.nextVar st'.nextVar δ ∧
      (∀ y ∈ ys, IEnv.find? δ y = some (.pap boxName [])) ∧
      ∀ (σ : IEnv) (k : Code .impure) (m : Nat) (R : IVal),
        Impure.evalCode P m (δ ++ σ) k = .ok R → ∃ m', Impure.evalCode P m' σ (cb k) = .ok R
  | 0, st, st', cb, ys, h => by
    simp only [boxes, runM_pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, [], DomIn.nil, by simp, fun σ k m R hk => ⟨m, hk⟩⟩
  | n + 1, st, st', cb, ys, h => by
    simp only [boxes, boxV, bindV] at h
    obtain ⟨⟨c, x⟩, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨x', st2, h3, h4⟩ := runM_bind_ok.mp h1
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
    simp only [runM_pure_ok, Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
    obtain ⟨⟨cs, xs⟩, st3, h5, h6⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok, Prod.mk.injEq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
    obtain ⟨hn, hl, δ, hd, hys, hk⟩ := sim_boxes H n h5
    simp only at hn
    refine ⟨by omega, by simp [hl], δ ++ [(pbVar st.nextVar, .pap boxName [])], ?_, ?_, ?_⟩
    · refine (hd.mono (by simp) (Nat.le_refl _)).append (DomIn.cons (Nat.le_refl _) (by omega)
        DomIn.nil)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [IEnv.find?_append, hd.find?_none (fun m hm e => by
          have := pbVar_inj.mp e; simp at hm; omega)]
        simp [IEnv.find?_cons_self]
      · rw [IEnv.find?_append, hys y hy]; rfl
    · intro σ k m R hk'
      rw [List.append_assoc, List.singleton_append] at hk'
      obtain ⟨m1, hm1⟩ := hk _ k m R hk'
      have hlet : Impure.evalLet P 1 σ (.pap boxName #[]) = .ok (.pap boxName []) := by
        simp [Impure.evalLet, Impure.argVals, H.box_arity, bind, Res.bind, pure]
      exact evalCode_letV hlet hm1

/-! ## Inversion of the compilation of `case` -/

theorem runM_case_inv {Γ : List FVarId} {ind : InductiveId} {pars : Nat} {d : LBTerm}
    {brs : List (List BinderName × LBTerm)} {st st' : St} {ctx : Ctx} {a : Atom}
    (hc : runM (compileTerm Γ (.case (ind, pars) d brs)) lenv st = .ok ((ctx, a), st')) :
    ∃ cd0 ad st1 cd x st2, runM (compileTerm Γ d) lenv st = .ok ((cd0, ad), st1) ∧
      runM (mat (cd0, ad)) lenv st1 = .ok ((cd, x), st2) ∧
      (indIsPropAndPars lenv ind = some (true, pars) → ∀ ns f, brs = [(ns, f)] →
        ∃ cb ys st3 cf, runM (boxes ns.length) lenv st2 = .ok ((cb, ys), st3) ∧
          runM (compileTerm (ys ++ Γ) f) lenv st3 = .ok ((cf, a), st') ∧ ctx = cd ∘ cb ∘ cf) ∧
      (indIsPropAndPars lenv ind = some (false, pars) →
        ∃ alts, runM (compileAlts Γ ind pars x (pbVar st2.nextVar) 0 brs) lenv
            { st2 with nextVar := st2.nextVar + 2 } = .ok (alts, st') ∧
          a = .var (pbVar (st2.nextVar + 1)) ∧
          ctx = cd ∘ fun k => .jp (.mk (pbVar st2.nextVar) `jp #[mkParam (pbVar (st2.nextVar + 1))]
            tobjTy k) (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) := by
  simp only [compileTerm] at hc
  obtain ⟨⟨cd0, ad⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨cd, x⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨l, st3, h5, h6⟩ := runM_bind_ok.mp h4
  cases h5
  refine ⟨cd0, ad, st1, cd, x, st2, h1, h3, ?_, ?_⟩
  · intro hp ns f hb
    subst hb
    rw [hp] at h6
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h6
    obtain ⟨⟨cb, ys⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨⟨cf, a'⟩, st5, h9, h10⟩ := runM_bind_ok.mp h8
    simp only [runM_pure_ok, Prod.mk.injEq] at h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    exact ⟨cb, ys, st4, cf, h7, h9, rfl⟩
  · intro hp
    rw [hp] at h6
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h6
    obtain ⟨j, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h7
    obtain ⟨r, st5, h9, h10⟩ := runM_bind_ok.mp h8
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
    obtain ⟨alts, st6, h11, h12⟩ := runM_bind_ok.mp h10
    simp only [runM_pure_ok, Prod.mk.injEq] at h12
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h12
    exact ⟨alts, h11, rfl, rfl⟩

/-! ## `case` on a proof -/

theorem sim_caseBox (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {ind : InductiveId}
    {pars : Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} {ns : List BinderName}
    {f : LBTerm} {v : EVal} (ihd : TermSim lenv P O R ρ d .box)
    (hp : indIsPropAndPars lenv ind = some (true, pars)) (hb : brs = [(ns, f)])
    (ihf : TermSim lenv P O R (List.replicate ns.length .box ++ ρ) f v) :
    TermSim lenv P O R ρ (.case (ind, pars) d brs) v := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hcomp hst
  subst hb
  obtain ⟨cd0, ad, st1, cd, x, st2, h1, h2, htrue, -⟩ := runM_case_inv hcomp
  obtain ⟨cb, ys, st3, cf, h3, h4, rfl⟩ := htrue hp ns f rfl
  have le1 := (compileTerm_mono Γ d).le _ _ _ _ h1
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have le3 := (Mono.boxes _).le _ _ _ _ h3
  have le4 := (compileTerm_mono _ f).le _ _ _ _ h4
  have hst3 : StIn P O st3 := hst.mono le4
  have outd := ihd Γ σ st st1 cd0 ad (fun kn hk => hR kn (by simp [constsOf, hk]))
    (fun i hi => hsc i (by simp [occ, hi])) hρ hfr hdead h1 ((hst3.mono le3).mono le2)
  intro k Q hk
  refine sim_mat H le1.nextVar outd h2 _ Q fun δd hdd _ => ?_
  obtain ⟨hn3, hyl, δb, hdb, hys, hkb⟩ := sim_boxes H ns.length h3
  have hfr2 : FreshFrom st2.nextVar (δd ++ σ) := hfr.append hdd (le1.trans le2).nextVar
  have hfr3 : FreshFrom st3.nextVar (δb ++ (δd ++ σ)) := hfr2.append hdb le3.nextVar
  have hdead3 : IEnv.find? (δb ++ (δd ++ σ)) deadVar = none :=
    find?_deadVar_append hdb (find?_deadVar_append hdd hdead)
  have hρ3 : EnvRel lenv O (List.replicate ns.length .box ++ ρ) (ys ++ Γ) (δb ++ (δd ++ σ)) := by
    have hρ' := (hρ.append hdd hfr).append hdb hfr2
    refine ⟨by simp [hyl, hρ.1], fun i y hi hy => ?_⟩
    by_cases hlt : i < ys.length
    · rw [List.getElem?_append_left hlt] at hi
      have hy' : y ∈ ys := List.mem_of_getElem? hi
      refine ⟨.box, .pap boxName [], ?_, ?_, W.box⟩
      · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate]; simp; omega
      · rw [IEnv.find?_append, hys y hy']; rfl
    · rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨v', w', h1', h2', h3'⟩ := hρ'.2 _ y hi hy
      refine ⟨v', w', ?_, h2', h3'⟩
      rw [List.getElem?_append_right (by simp; omega)]
      simpa [hyl] using h1'
  have hsc3 : ScopedIn (ys ++ Γ) f := by
    intro i hi
    by_cases hlt : i < ys.length
    · refine ⟨ys[i], List.getElem?_append_left hlt ▸ List.getElem?_eq_getElem hlt, ?_⟩
      have := hys _ (List.getElem_mem hlt)
      intro e; rw [e] at this
      rw [hdb.find?_none (fun m _ e' => pbVar_ne_deadVar m e'.symm)] at this; cases this
    · obtain ⟨y, hy, hyd⟩ := hsc (i - ys.length) (by
        simp only [occ, occB, Bool.or_eq_true]
        right; left
        rw [← hyl, Nat.sub_add_cancel (by omega)]; exact hi)
      exact ⟨y, by rw [List.getElem?_append_right (by omega)]; exact hy, hyd⟩
  have outf := ihf (ys ++ Γ) (δb ++ (δd ++ σ)) st3 st' cf a
    (fun kn hk => hR kn (by simp [constsOf, constsOfB, hk])) hsc3 hρ3 hfr3 hdead3 h4 hst
  obtain ⟨m, R, hm, hQ⟩ := outf k Q fun δf hdf haf => by
    have := hk (δf ++ δb ++ δd) (((hdf.mono ((le1.trans le2).trans le3).nextVar
      (Nat.le_refl _)).append (hdb.mono (le1.trans le2).nextVar le4.nextVar)).append
      (hdd.mono (Nat.le_refl _) (le3.trans le4).nextVar))
      (by rwa [List.append_assoc, List.append_assoc])
    rwa [List.append_assoc, List.append_assoc] at this
  obtain ⟨m2, hm2⟩ := hkb _ _ _ _ hm
  exact ⟨m2, R, hm2, hQ⟩

end LcnfProof.PassB.N
