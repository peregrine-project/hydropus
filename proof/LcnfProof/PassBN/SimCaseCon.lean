import LcnfProof.PassBN.Alts

/-!
#Simulation lemma of pass B: `case` on a constructor value

The code of `case (ind, pars) d brs` on a non-propositional inductive: the discriminant `x`, the
join point `j (r) := k` for the rest, and `cases x` whose alternative for tag `c` projects the
fields of branch `c`, runs the branch, and jumps to `j` with its value. The branch runs in an
environment that binds the fields and the join point; `TermOut` is in continuation-passing form so
that the value of the branch need not be chosen before `k`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

theorem EnvRel.append_left {ρ ρ0 : List EVal} {Γ Γ0 : List FVarId} {σ : IEnv}
    (h : EnvRel lenv O ρ Γ σ) (hl : Γ0.length = ρ0.length)
    (h0 : ∀ (i : Nat) (x : FVarId), Γ0[i]? = some x → ∃ v w, ρ0[i]? = some v ∧ IEnv.find? σ x = some w ∧
      W lenv O v w) :
    EnvRel lenv O (ρ0 ++ ρ) (Γ0 ++ Γ) σ := by
  refine ⟨by simp [hl, h.1], fun i x hi hx => ?_⟩
  by_cases hlt : i < Γ0.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨v, w, h1, h2, h3⟩ := h0 i x hi
    exact ⟨v, w, by rw [List.getElem?_append_left (by omega)]; exact h1, h2, h3⟩
  · rw [List.getElem?_append_right (by omega)] at hi
    obtain ⟨v, w, h1, h2, h3⟩ := h.2 _ x hi hx
    exact ⟨v, w, by rw [List.getElem?_append_right (by omega), ← hl]; exact h1, h2, h3⟩

theorem projEnv_dom {pars s n : Nat} {ws : List IVal} :
    DomIn s (s + n) (projEnv pars ws ((List.range n).zip ((List.range n).map
      fun i => pbVar (s + i)))) := by
  intro p hp
  simp only [projEnv, zip_range_map, List.mem_reverse, List.map_map, List.mem_map,
    List.mem_range, Function.comp_def] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨s + i, by omega, by omega, rfl⟩

theorem projEnv_find? {pars s n k : Nat} {ws : List IVal} (hk : k < n) :
    IEnv.find? (projEnv pars ws ((List.range n).zip ((List.range n).map fun i => pbVar (s + i))))
      (pbVar (s + k)) = some (ws.getD (pars + k) .erased) := by
  apply find?_of_unique
  · simp only [projEnv, zip_range_map, List.mem_reverse, List.map_map, List.mem_map,
      List.mem_range, Function.comp_def]
    exact ⟨k, hk, rfl⟩
  · intro q hq hq1
    simp only [projEnv, zip_range_map, List.mem_reverse, List.map_map, List.mem_map,
      List.mem_range, Function.comp_def] at hq
    obtain ⟨i, _, rfl⟩ := hq
    have := pbVar_inj.mp hq1
    simp only at this ⊢
    rw [show i = k by omega]

theorem sim_caseCon (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {ind : InductiveId}
    {pars c : Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm} {vs : List EVal} {cdecl : ConstructorBody} {v : EVal}
    (ihd : TermSim lenv P O R ρ d (.con ind c vs))
    (hc : ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl)) (hbr : brs[c]? = some br)
    (hlen : vs.length = pars + cdecl.nargs) (hfl : (vs.drop pars).length = br.1.length)
    (ihb : TermSim lenv P O R ((vs.drop pars).reverse ++ ρ) br.2 v) :
    TermSim lenv P O R ρ (.case (ind, pars) d brs) v := by
  obtain ⟨ns, t⟩ := br
  simp only at hfl ihb
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hcomp hst
  obtain ⟨cd0, ad, st1, cd, x, st2, h1, h2, -, hfalse⟩ := runM_case_inv hcomp
  obtain ⟨mib, oib, hl, hnp, hind⟩ := ctorIsPropParsDecl_inv hc
  obtain ⟨alts, h3, rfl, rfl⟩ := hfalse hind
  obtain ⟨s1, s3, ct0, at0, s4, ct, rb, hle1, h4, h5, hle2, hsel⟩ :=
    compileAlts_inv brs 0 h3 c ns t hbr
  have le1 := (compileTerm_mono Γ d).le _ _ _ _ h1
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have le2' : St.Le st2 { st2 with nextVar := st2.nextVar + 2 } :=
    ⟨⟨[], by simp⟩, ⟨[], by simp⟩, by simp⟩
  have le1' : St.Le s1 { s1 with nextVar := s1.nextVar + ns.length } :=
    ⟨⟨[], by simp⟩, ⟨[], by simp⟩, by simp⟩
  have le3 := (compileTerm_mono _ t).le _ _ _ _ h4
  have le4 := (Mono.mat _).le _ _ _ _ h5
  have hst4 : StIn P O s4 := hst.mono hle2
  have hst1 : StIn P O st1 :=
    hst4.mono (le2.trans (le2'.trans (hle1.trans (le1'.trans (le3.trans le4)))))
  have hnum : st2.nextVar + 2 ≤ s1.nextVar := by have := hle1.nextVar; simpa using this
  have hend : s1.nextVar + ns.length ≤ st'.nextVar := by
    have := (le3.trans (le4.trans hle2)).nextVar; simpa using this
  have outd := ihd Γ σ st st1 cd0 ad (fun kn hk => hR kn (by simp [constsOf, hk]))
    (fun i hi => hsc i (by simp [occ, hi])) hρ hfr hdead h1 hst1
  intro k Q hk
  refine sim_mat H le1.nextVar outd h2 _ Q fun δd hdd ⟨wd, hwd, hWd⟩ => ?_
  obtain ⟨ws, rfl, hf⟩ := W_con_sat hWd hl (by rw [hlen, hnp])
  have hwl : ws.length = vs.length := (forall2_length hf).symm
  have hn : ns.length + pars = vs.length := by simp at hfl; omega
  -- the environment of the branch
  have hfr1 : FreshFrom st2.nextVar (δd ++ σ) := hfr.append hdd (le1.trans le2).nextVar
  have hdead1 : IEnv.find? (δd ++ σ) deadVar = none := find?_deadVar_append hdd hdead
  have hxne := hfr1.ne_of_find? hwd
  let n := ns.length
  let ys := (List.range n).map fun i => pbVar (s1.nextVar + i)
  let l := (List.range n).zip ys
  let jpv := IVal.jp (δd ++ σ) [pbVar (st2.nextVar + 1)] k
  let δpre := projEnv pars ws l ++ [(pbVar st2.nextVar, jpv)]
  have hdpre : DomIn st2.nextVar (s1.nextVar + n) δpre :=
    (projEnv_dom.mono (by omega) (Nat.le_refl _)).append
      (DomIn.cons (Nat.le_refl _) (by omega) DomIn.nil)
  have hσb : projEnv pars ws l ++ ((pbVar st2.nextVar, jpv) :: (δd ++ σ)) = δpre ++ (δd ++ σ) := by
    simp [δpre]
  have hfrb : FreshFrom (s1.nextVar + n) (δpre ++ (δd ++ σ)) := hfr1.append hdpre (by omega)
  have hdeadb : IEnv.find? (δpre ++ (δd ++ σ)) deadVar = none := find?_deadVar_append hdpre hdead1
  have hysl : ys.length = n := by simp [ys]
  have hys : ∀ i (h : i < ys.length), ys[i] = pbVar (s1.nextVar + i) := by simp [ys]
  have hρb : EnvRel lenv O ((vs.drop pars).reverse ++ ρ) (ys.reverse ++ Γ) (δpre ++ (δd ++ σ)) := by
    refine EnvRel.append_left ((hρ.append hdd hfr).append hdpre hfr1) (by simp [hysl]; omega) ?_
    intro i y hi
    have hin : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [hysl] using this
    have hy : y = pbVar (s1.nextVar + (n - 1 - i)) := by
      rw [List.getElem?_reverse (by simpa [hysl] using hin)] at hi
      simp only [hysl] at hi
      rw [List.getElem?_eq_getElem (by rw [hysl]; omega), hys _ (by rw [hysl]; omega)] at hi
      exact (Option.some.inj hi).symm
    subst hy
    have hk' : pars + (n - 1 - i) < vs.length := by omega
    obtain ⟨w, hw, hW⟩ := forall2_getElem? hf (List.getElem?_eq_getElem hk')
    refine ⟨vs[pars + (n - 1 - i)], w, ?_, ?_, hW⟩
    · rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop]
      simp only [List.length_drop]
      rw [List.getElem?_eq_getElem (by omega)]
      congr 2; omega
    · rw [IEnv.find?_append, IEnv.find?_append, projEnv_find? (by omega)]
      simp [List.getD_eq_getElem?_getD, hw]
  have hscb : ScopedIn (ys.reverse ++ Γ) t := by
    intro i hi
    by_cases hlt : i < n
    · refine ⟨pbVar (s1.nextVar + (n - 1 - i)), ?_, pbVar_ne_deadVar _⟩
      rw [List.getElem?_append_left (by simp [hysl]; omega),
        List.getElem?_reverse (by simp [hysl]; omega)]
      simp only [hysl]
      rw [List.getElem?_eq_getElem (by rw [hysl]; omega), hys _ (by rw [hysl]; omega)]
    · obtain ⟨y, hy, hyd⟩ := hsc (i - n) (by
        simp only [occ, Bool.or_eq_true]
        right
        exact occB_of_getElem? hbr (by rw [Nat.sub_add_cancel (by omega)]; exact hi))
      exact ⟨y, by rw [List.getElem?_append_right (by simp [hysl]; omega)]; simpa [hysl] using hy,
        hyd⟩
  have outb := ihb (ys.reverse ++ Γ) (δpre ++ (δd ++ σ)) _ s3 ct0 at0
    (fun kn hk => hR kn (by
      simp only [constsOf, List.mem_append]; exact Or.inr (constsOfB_of_getElem? hbr hk)))
    hscb hρb hfrb hdeadb h4 (hst4.mono le4)
  -- the branch, ending with the jump to the join point
  obtain ⟨m, R0, hm, hQ⟩ := sim_mat H le3.nextVar outb h5 (.jmp (pbVar st2.nextVar)
    #[.fvar rb]) Q fun δb hdb ⟨wb, hwb, hWb⟩ => by
      obtain ⟨m, R0, hm, hQ⟩ := hk ((pbVar (st2.nextVar + 1), wb) :: δd)
        (DomIn.cons (by have := (le1.trans le2).nextVar; omega) (by omega)
          (hdd.mono (Nat.le_refl _) (by omega)))
        ⟨wb, IEnv.find?_cons_self, hWb⟩
      have hj : IEnv.find? (δb ++ (δpre ++ (δd ++ σ))) (pbVar st2.nextVar) = some jpv := by
        rw [IEnv.find?_append, hdb.find?_none (fun m hm e => by
          have := pbVar_inj.mp e; simp at hm; omega)]
        rw [Option.none_or, IEnv.find?_append, IEnv.find?_append,
          projEnv_dom.find?_none (fun m hm e => by have := pbVar_inj.mp e; omega)]
        simp [IEnv.find?_cons_self]
      refine ⟨m + 1, R0, ?_, hQ⟩
      have hargs : Impure.argVals (δb ++ (δpre ++ (δd ++ σ))) #[.fvar rb] = .ok [wb] := by
        simp [Impure.argVals, Impure.argVal, hwb, Res.ofOption, bind, Res.bind, pure]
      simp only [Impure.evalCode, hargs, hj, bind, Res.bind]
      simpa [jpv, Impure.bindParams] using hm
  -- the projections of the fields
  rw [← hσb] at hm
  have hx' : IEnv.find? ((pbVar st2.nextVar, jpv) :: (δd ++ σ)) x =
      some (.ctor (ctorInfo ind c vs.length) ws []) := by
    rw [IEnv.find?_cons_ne (fun e => hxne st2.nextVar (Nat.le_refl _) e.symm)]; exact hwd
  obtain ⟨m2, hm2⟩ := eval_projCtx l _ _ m R0 hx'
    (fun p hp => by
      simp only [l, ys, zip_range_map, List.mem_map, List.mem_range] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact fun e => hxne (s1.nextVar + i) (by omega) e.symm)
    (fun p hp => by
      simp only [l, ys, zip_range_map, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp only; omega) hm
  -- `jp` and `cases`
  refine ⟨m2 + 2, R0, ?_, hQ⟩
  have hsel' : altForTag alts c = some (projCtx pars x l (ct (.jmp (pbVar st2.nextVar)
      #[.fvar rb]))) := by
    rw [altForTag_eq]; simp only [Nat.zero_add] at hsel; rw [hsel]; rfl
  simp only [Function.comp, Impure.evalCode]
  simp [FunDecl.fvarId, FunDecl.params, FunDecl.value, Cases.discr, Cases.alts,
    IEnv.find?_cons_ne (fun e => hxne st2.nextVar (Nat.le_refl _) e.symm), hwd, tagOf,
    ctorInfo, hsel', Impure.jpParams, mkParam]
  exact hm2

end LcnfProof.PassB.N
