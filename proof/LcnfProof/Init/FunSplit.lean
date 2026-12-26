import LcnfProof.Init.FunCall

/-!
# A-normal form on the kernel side

`fsem_let` (`Init/FunParam.lean`) relates `let x := v; k` to a kernel term `e` that evaluates
through a value of a strict subterm `a` (`Split x a e e'`). Here `Split` is proved for an argument
of a saturated application of a declaration unfolded by δ (`split_delta_arg`) or evaluated through
its pre-definition (`split_deltaRec_arg`, with the inversion `srcEval_recSpine_casesC` that keeps the
premises of the δ rule for pre-definitions), and composed with the replacement of the argument
inside a further such application. `fsem_conv`: code related to a term
whose values include those of `e` is related to `e`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunSplit

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

section deltaRec

variable {g : Name} {ci : ConstantInfo} {pre : Expr} {us : List Level}

/-- `srcEval_recSpine_cases` (`Keq/SimRec.lean`) keeping the premises of `deltaRec`. -/
theorem srcEval_recSpine_casesC (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    {bs : List Expr} {v : Expr} (h : SrcEval σ C (mkAppN (.const g us) bs.toArray) v) :
    (bs.length = lamArity pre ∧ 0 < lamArity pre ∧ σ.axiomatized ci = false ∧
      ∃ vs : List Expr, bs.length = vs.length ∧
      (∀ (i : Nat) a v, bs[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      C (mkAppN (.const g us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) ∧
      SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) ∨
    (∃ bs' a w, bs = bs' ++ [a] ∧ SrcEval σ C (mkAppN (.const g us) bs'.toArray) w) := by
  obtain ⟨dv, rfl⟩ : ∃ dv, ci = .defnInfo dv := by
    cases ci <;> simp [ConstantInfo.isDefinition] at hdef; exact ⟨_, rfl⟩
  have hhd : ∀ F' a', (Expr.const g us) ≠ .app F' a' := fun _ _ h => by cases h
  generalize hE : mkAppN (.const g us) bs.toArray = E at h
  cases h with
  | beta _ hG =>
    obtain ⟨bs', rfl, rfl⟩ := mkAppN_eq_app hE hhd
    exact .inr ⟨bs', _, _, rfl, hG⟩
  | appCong _ hG =>
    obtain ⟨bs', rfl, rfl⟩ := mkAppN_eq_app hE hhd
    exact .inr ⟨bs', _, _, rfl, hG⟩
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta hu =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp [EvalEnv.unfold?, hf, hpre] at hu
  | constAtom hat' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    rw [hat] at hat'; cases hat'
  | deltaRec hf' _ _ _ hax hpre' hpos hlen hlen' hargs hC hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
    rw [hpre] at hpre'; cases hpre'
    exact .inl ⟨hlen, hpos, hax, _, hlen', hargs, hC, hv⟩
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
  | ctor hf' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | casesIota hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesLitZero hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesLitSucc hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | quotMk hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | quotLift hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIota hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIotaMut hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIotaNested hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'


/-- `deltaRec` inversion keeping its premises. -/
theorem srcEval_app_deltaRec_invC (hf : findDecl σ.decls g = some ci)
    (hdef : ci.isDefinition = true) (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false)
    (hpre : σ.recPre? ci = some pre) {bs : List Expr} {v : Expr} (hlen : bs.length = lamArity pre)
    (h : SrcEval σ C (mkAppN (.const g us) bs.toArray) v) :
    0 < lamArity pre ∧ σ.axiomatized ci = false ∧ ∃ vs : List Expr, bs.length = vs.length ∧
      (∀ (i : Nat) a v, bs[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      C (mkAppN (.const g us) vs.toArray) (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) ∧
      SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v := by
  rcases srcEval_recSpine_casesC hf hdef hcs hat hpre h with
    ⟨-, hpos, hax, hvs⟩ | ⟨bs', a, w, rfl, hw⟩
  · exact ⟨hpos, hax, hvs⟩
  · exact absurd hw (srcEval_partial_none hf hdef hcs hat hpre _ bs' rfl
      (by simp at hlen; omega) w)

end deltaRec

/-! ## Replacing an argument by a value -/

/-- The arguments with the `i`-th replaced, evaluated pointwise to the same values. -/
theorem args_set {es vs : List Expr} {i : Nat} {b vb : Expr}
    (hargs : ∀ (j : Nat) a v, es[j]? = some a → vs[j]? = some v → SrcEval σ C a v)
    (hvi : vs[i]? = some vb) (hb : SrcEval σ C b vb) :
    ∀ (j : Nat) a v, (es.set i b)[j]? = some a → vs[j]? = some v → SrcEval σ C a v := by
  intro j a v ha hv
  rw [List.getElem?_set] at ha
  split at ha
  · rename_i hij
    subst hij
    split at ha
    · cases ha; rw [hvi] at hv; cases hv; exact hb
    · cases ha
  · exact hargs j a v ha hv

/-- **An argument of a δ-spine as a strict subterm.** -/
theorem split_delta_arg {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {es : List Expr} {i : Nat} {a : Expr} {x : FVarId}
    (hlam : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg)) (ha : es[i]? = some a)
    (hx : ∀ b ∈ es, fvOcc x b = false) :
    Split σ C x a (mkAppN (.const g us) es.toArray)
      (mkAppN (.const g us) (es.set i (.fvar x)).toArray) := by
  intro θ0 v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu _ (by rw [List.length_map]; exact hlam) v h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have hiv : i < vs.length := by rw [← hvl, List.length_map]; exact hi
  have hai := hargs i (substF θ0 0 es[i]) vs[i] (by simp [hi]) (by simp [hiv])
  refine ⟨vs[i], hai, ?_⟩
  rw [substF_mkAppN, substF_const]
  have hmap : (es.set i (.fvar x)).map (substF ((x, vs[i]) :: θ0) 0) =
      (es.map (substF θ0 0)).set i vs[i] := by
    rw [List.map_set]
    congr 1
    · apply List.map_congr_left
      intro b hb
      exact substF_ext b 0 fun q hq => by
        have hqx : q ≠ x := by intro e; rw [e, hx b hb] at hq; cases hq
        have hb' : (x == q) = false := by simpa using (Ne.symm hqx)
        simp [sfind, hb']
    · exact substF_fvar_some (by simp [sfind])
  rw [hmap]
  refine DeltaFwd.srcEval_unfold_spine hu _ vs v
    (by rw [List.length_set, List.length_map]; exact hlam)
    (by rw [List.length_set, hvl]) ?_ hv
  exact args_set hargs (by simp [hiv]) (SrcSelf.srcEval_self hai)

/-- **An argument of a saturated spine of a declaration with a pre-definition as a strict
subterm.** -/
theorem split_deltaRec_arg {g : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr}
    (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    {es : List Expr} {i : Nat} {a : Expr} {x : FVarId} (hlen : es.length = lamArity pre)
    (ha : es[i]? = some a) (hx : ∀ b ∈ es, fvOcc x b = false) :
    Split σ C x a (mkAppN (.const g us) es.toArray)
      (mkAppN (.const g us) (es.set i (.fvar x)).toArray) := by
  intro θ0 v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨hpos, hax, vs, hvl, hargs, hC, hv⟩ :=
    srcEval_app_deltaRec_invC hf hdef hcs hat hpre (by rw [List.length_map]; exact hlen) h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have hiv : i < vs.length := by rw [← hvl, List.length_map]; exact hi
  have hai := hargs i (substF θ0 0 es[i]) vs[i] (by simp [hi]) (by simp [hiv])
  refine ⟨vs[i], hai, ?_⟩
  rw [substF_mkAppN, substF_const]
  have hmap : (es.set i (.fvar x)).map (substF ((x, vs[i]) :: θ0) 0) =
      (es.map (substF θ0 0)).set i vs[i] := by
    rw [List.map_set]
    congr 1
    · apply List.map_congr_left
      intro b hb
      exact substF_ext b 0 fun q hq => by
        have hqx : q ≠ x := by intro e; rw [e, hx b hb] at hq; cases hq
        have hb' : (x == q) = false := by simpa using (Ne.symm hqx)
        simp [sfind, hb']
    · exact substF_fvar_some (by simp [sfind])
  rw [hmap]
  have hdv := ci.isDefinition
  exact SrcEval.deltaRec hf hdef hcs hat hax hpre hpos
    (by rw [List.length_set, List.length_map]; exact hlen) (by rw [List.length_set, hvl])
    (args_set hargs (by simp [hiv]) (SrcSelf.srcEval_self hai)) hC hv

/-! ## Conversion -/

theorem resSubst_phi {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)}
    {ρ : Env} (hsr : SubstRel σ C θ ρ) (hΦ : FRel σ C P Φ ρ) :
    ResSubst σ C (phiSubst Φ ++ θ) := by
  intro p a hp
  unfold sfind at hp
  rw [List.find?_append] at hp
  cases hf : (phiSubst Φ).find? (·.1 == p) with
  | none =>
    rw [hf] at hp
    exact (hsr p a hp).1
  | some y =>
    rw [hf] at hp
    have hya : y.2 = a := by simpa using hp
    subst hya
    have hm := List.mem_of_find?_eq_some hf
    simp only [phiSubst, List.mem_map] at hm
    obtain ⟨⟨f, t, lam⟩, hm, rfl⟩ := hm
    exact (hΦ f t lam hm).1.res

/-- **Conversion**: every value of `e` is a value of `e'` under every substitution of results. -/
theorem fsem_conv {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {e e' : Expr} {c : Code .pure}
    (hcv : ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v →
      SrcEval σ C (substF θ 0 e') v)
    (h : FSem σ C P H Φ N R e' c) : FSem σ C P H Φ N R e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  exact h θ ρ B v hne hty hsr hsz hH hΦ hfr (hcv _ (resSubst_phi hsr hΦ) v hev)

end LcnfProof.Init.FunSplit
