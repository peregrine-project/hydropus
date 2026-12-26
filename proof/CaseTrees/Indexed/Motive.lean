import CaseTrees.Indexed.Unique
import MetaleanExt.Compat.Typing.Inductive

/-!
# The canonical motive (premises of `ITyped.split`)

The motive `imotive = fun j y => Π (e : j = is), T` applied to indices `js` and a major `y`
reduces by β to `Π (e : js₀ = is), T` (`imotive_whred`).
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

theorem wkN_subst_ite {m K : Nat} (X : Expr ζ ℓ m) (xs : Fin K → Expr ζ ℓ m) :
    (X.wkN K).subst
      (fun v : Fin (m + K) => if h : v.val < m then .var ⟨v.val, h⟩ else xs ⟨v.val - m, by omega⟩) =
      X := by
  rw [Expr.wkN_eq_rename, Expr.rename_subst]
  conv_rhs => rw [← Expr.subst_id X]
  congr 1
  funext v
  simp [Subst.precomp, Ren.wkN, Subst.id]

theorem imotive_whred (Q : EqPkg E ℓ) {n m : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1) (ls : Fin ι.nlevels → Level ℓ)
    (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (i A T : Expr ζ ℓ n) (ρ : Subst ζ ℓ n m)
    (js : Fin (ι.nindices s) → Expr ζ ℓ m) (y : Expr ζ ℓ m) :
    E ⊢ Inductive.motiveResult ((imotive E Q η s hidx ls u ps i A T).subst ρ) js y ⤳*
      .forallE (Q.eq u (A.subst ρ) (js (idx0 hidx s)) (i.subst ρ)) (T.subst ρ).wk := by
  unfold Inductive.motiveResult
  rw [CaseTrees.apps_snoc]
  unfold imotive
  rw [Ctx.lam_subst (k := ι.nindices s + 1)]
  refine CaseTrees.lam_apps_whred'' _ (by omega) _ _ ?_
  simp only [Expr.subst, Q.eq_subst]
  have hA : ((A.wkN (ι.nindices s)).wk).subst (ρ.liftN (ι.nindices s + 1)) =
      (A.subst ρ).wkN (ι.nindices s + 1) := Expr.wkN_subst ρ A (ι.nindices s + 1)
  have hi : ((i.wkN (ι.nindices s)).wk).subst (ρ.liftN (ι.nindices s + 1)) =
      (i.subst ρ).wkN (ι.nindices s + 1) := Expr.wkN_subst ρ i (ι.nindices s + 1)
  have hT : (((T.wkN (ι.nindices s)).wk).wk).subst (ρ.liftN (ι.nindices s + 1)).lift =
      ((T.subst ρ).wkN (ι.nindices s + 1)).wk := by
    rw [Expr.wk_subst_lift]; exact congrArg Expr.wk (Expr.wkN_subst ρ T (ι.nindices s + 1))
  have hv : ρ.liftN (ι.nindices s + 1) ⟨n, by have := hidx s; omega⟩ =
      .var ⟨m, by omega⟩ := by
    have h := Subst.liftN_var ρ (k := ι.nindices s + 1) ⟨0, by omega⟩
    simpa [Fin.natAdd] using h
  rw [hA, hi, hT, hv, Expr.wk_subst_lift, wkN_subst_ite, wkN_subst_ite, wkN_subst_ite]
  congr 2
  simp only [Expr.subst, lt_irrefl, dite_false, Nat.sub_self]
  have h0 : (⟨0, by omega⟩ : Fin (ι.nindices s + 1)) = (idx0 hidx s).castSucc := rfl
  rw [h0, Fin.snoc_castSucc]

theorem indexType_wkN_idx0 {ι : IndSig} (I : Inductive ζ ι) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) (k : Nat)
    (is' : Fin (ι.nindices s) → Expr ζ ℓ (n + k)) :
    (I.indexType ls s ps is (idx0 hidx s)).wkN k =
      I.indexType ls s (fun p => (ps p).wkN k) is' (idx0 hidx s) := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars, Inductive.indexType_subst]
  rw [indexType_idx0 I ls s hidx _ _ is']
  congr 1
  funext p
  rw [Expr.subst_vars, Expr.wkN_eq_rename]

/-- The canonical motive is typed. -/
theorem imotive_typed (hE : EnvWF E) (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {hidx : ∀ s', ι.nindices s' = 1} {ls : Fin ι.nlevels → Level ℓ} {l u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {i A T : Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hA : E[Γ] ⊢ A : .sort u)
    (hAidx : E[Γ] ⊢ A ≡ (E.get η).block.indexType ls s ps is (idx0 hidx s) : .sort u)
    (hi : E[Γ] ⊢ i : A) (hT : E[Γ] ⊢ T : .sort l) :
    E[Γ] ⊢ imotive E Q η s hidx ls u ps i A T : (E.get η).block.motiveType η ls ps l s := by
  have hB := (hE.entryWF η).block
  have htele := hB.motiveTele (s := s) hΓ hps
  have hctx := htele.appendCtxWF hΓ
  have hΓi := (hB.indexTele (s := s) hps).appendCtxWF hΓ
  unfold imotive Inductive.motiveType
  apply Ctx.lam_congr hctx
  have hAi : E[Γ ++ (E.get η).block.indexTele ls s ps] ⊢ A.wkN (ι.nindices s) : .sort u := by
    simpa using hA.wkN (Δ := (E.get η).block.indexTele ls s ps)
  have hii := hi.wkN (Δ := (E.get η).block.indexTele ls s ps)
  have hvi : E[Γ ++ (E.get η).block.indexTele ls s ps] ⊢
      .var ⟨n, by have := hidx s; omega⟩ : A.wkN (ι.nindices s) := by
    have hv := hΓi.var (Fin.natAdd n (idx0 hidx s))
    rw [Inductive.indexTele_get] at hv
    have hc := hAidx.wkN (Δ := (E.get η).block.indexTele ls s ps)
    rw [indexType_wkN_idx0 _ ls s hidx ps is _ (fun i => .var (i.natAdd n))] at hc
    simp only [Expr.wkN_sort] at hc
    have h := Defeq.defeqDF hc.symm hv
    simpa [Fin.natAdd, idx0] using h
  set D := Expr.ind η s ls (fun p => (ps p).wkN (ι.nindices s))
    (fun index => .var ⟨n + index.val, by omega⟩) with hD
  have hP := Q.eq_typed (hAi.wk D) (hvi.wk D) (hii.wk D)
  simp only [Expr.var_wk, Fin.castSucc_mk] at hP
  have h0 := hT.wkN (Δ := (E.get η).block.indexTele ls s ps)
  rw [Expr.wkN_sort] at h0
  have hTb : E[((Γ ++ (E.get η).block.indexTele ls s ps).snoc D).snoc
      (Q.eq u (A.wkN (ι.nindices s)).wk (.var ⟨n, by have := hidx s; omega⟩)
        (i.wkN (ι.nindices s)).wk)] ⊢ ((T.wkN (ι.nindices s)).wk).wk : .sort l :=
    (h0.wk D).wk _
  have h := Defeq.forallEDF hP hTb hTb
  rw [show (Level.zero : Level ℓ).imax l = l from Level.ext (by simp)] at h
  exact h

/-- The case type of the recursor, for the motive `M`, is the motive applied to the
constructor's result index and the constructor, over the fields, weakened past the induction
hypotheses. -/
theorem caseType_eq_ind {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (M : Expr ζ ℓ n) :
    (E.get η).block.caseType η ls ps (fun _ => M) s c =
      (Inductive.motiveResult ((M.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
        (fun j => ((E.get η).block.ctors s c).targetIndex ls ((ι.ctors s c).fieldParams ps)
          (ι.ctors s c).fieldOrdinary j)
        (ctorTerm η s c ls ps)).wkN (ι.ctors s c).nrecFields := by
  rw [← CaseTrees.subst_castAdd_eq_wkN, Inductive.motiveResult_subst]
  simp only [Ctor.targetIndex_subst, CaseTrees.subst_castAdd_eq_wkN, ctorTerm,
    CaseTrees.wkN_ctor]
  rfl

/-- The motive's β-reduct at the split variable. -/
theorem imotive_res (hE : EnvWF E) (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {hidx : ∀ s', ι.nindices s' = 1} {ls : Fin ι.nlevels → Level ℓ} {l u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {A T : Expr ζ ℓ n}
    (hsort : ∀ s', s' = s)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hA : E[Γ] ⊢ A : .sort u)
    (hAidx : E[Γ] ⊢ A ≡ (E.get η).block.indexType ls s ps is (idx0 hidx s) : .sort u)
    (hi : E[Γ] ⊢ ICT.splitIdx hidx is : A) (hT : E[Γ] ⊢ T : .sort l) :
    E[Γ.snoc (.ind η s ls ps is)] ⊢
      Inductive.motiveResult (imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T).wk
        (fun i => (is i).wk) (.var (Fin.last n)) ≡
      .forallE (Q.eq u A.wk (ICT.splitIdx hidx is).wk (ICT.splitIdx hidx is).wk) T.wk.wk :
      .sort l := by
  have hB := (hE.entryWF η).block
  have hD : E[Γ] ⊢ (Expr.ind η s ls ps is) typ := ⟨_, Defeq.indDF hps his⟩
  have hΓ' : E[Γ.snoc (.ind η s ls ps is)] ⊢ ok := hΓ.snoc hD
  have hwk := SubstWF.wk (.ind η s ls ps is) hΓ
  have hmot := (imotive_typed hE Q hΓ hps hA hAidx hi hT).substitution hwk
  simp only [Inductive.motiveType_subst, Expr.subst_wk] at hmot
  have hps' : ∀ p, E[Γ.snoc (.ind η s ls ps is)] ⊢ (ps p).wk :
      (E.get η).block.paramType ls (fun p => (ps p).wk) p := fun p => by
    have h := (hps p).substitution hwk
    simpa only [Inductive.paramType_subst, Expr.subst_wk] using h
  have his' : ∀ i, E[Γ.snoc (.ind η s ls ps is)] ⊢ (is i).wk :
      (E.get η).block.indexType ls s (fun p => (ps p).wk) (fun i => (is i).wk) i := fun i => by
    have h := (his i).substitution hwk
    simpa only [Inductive.indexType_subst, Expr.subst_wk] using h
  have hty := hB.motiveResult_congr
    (ms₁ := fun _ => (imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T).wk)
    (ms₂ := fun _ => (imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T).wk)
    (s := s) (l := l) hΓ' hps' (fun s₁ => by obtain rfl := hsort s₁; exact hmot) his'
    (CtxWF.varLast hΓ')
  have hred := imotive_whred Q η s hidx ls u ps (ICT.splitIdx hidx is) A T Subst.wk
    (fun i => (is i).wk) (.var (Fin.last n))
  simp only [Expr.subst_wk] at hred
  exact WHRedS.defeq hE hΓ' hred hty

/-- The motive's β-reduct at constructor `c`, in the context of the recursor's case. -/
theorem imotive_case (hE : EnvWF E) (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {hidx : ∀ s', ι.nindices s' = 1} {ls : Fin ι.nlevels → Level ℓ} {l u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {A T : Expr ζ ℓ n}
    (hsort : ∀ s', s' = s)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hA : E[Γ] ⊢ A : .sort u)
    (hAidx : E[Γ] ⊢ A ≡ (E.get η).block.indexType ls s ps is (idx0 hidx s) : .sort u)
    (hi : E[Γ] ⊢ ICT.splitIdx hidx is : A) (hT : E[Γ] ⊢ T : .sort l)
    (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) :
    E[Γ ++ (E.get η).block.caseTele η ls ps
        (fun _ => imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T) s' c] ⊢
      (E.get η).block.caseType η ls ps
        (fun _ => imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T) s' c ≡
      (Expr.forallE (branchEq E Q η s' hidx c ls u ps (ICT.splitIdx hidx is) A)
        (branchType _ _ T)).wkN (ι.ctors s' c).nrecFields : .sort l := by
  obtain rfl := hsort s'
  have hB := (hE.entryWF η).block
  have hctor := hB.ctors s' c
  have hΓf := (hctor.fieldTele rfl hΓ hps).appendCtxWF hΓ
  have hps' := fun p => CtorWF.fieldParams (ps₂ := ps) ((E.get η).block.ctors s' c) p hps
  have hσ := hctor.fieldTargetSubst hps
  have hmot := imotive_typed hE Q hΓ hps hA hAidx hi hT
  have hmot' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hmot
  simp only [Inductive.motiveType_wkN] at hmot'
  have hX := hB.motiveResult_congr
    (ms₁ := fun _ => ((imotive E Q η s' hidx ls u ps (ICT.splitIdx hidx is) A T).wkN
      (ι.ctors s' c).nfields).wkN (ι.ctors s' c).nrecFields)
    (ms₂ := fun _ => ((imotive E Q η s' hidx ls u ps (ICT.splitIdx hidx is) A T).wkN
      (ι.ctors s' c).nfields).wkN (ι.ctors s' c).nrecFields)
    (s := s') (l := l) hΓf hps' (fun s₁ => by obtain rfl := hsort s₁; exact hmot')
    (fun j => hctor.targetIndex j hσ) (CaseTrees.ctorTerm_typed hE hΓ c hps)
  have hred := imotive_whred Q η s' hidx ls u ps (ICT.splitIdx hidx is) A T
    (wkSubst n (ι.ctors s' c).nfields (ι.ctors s' c).nrecFields)
    (fun j => ((E.get η).block.ctors s' c).targetIndex ls ((ι.ctors s' c).fieldParams ps)
      (ι.ctors s' c).fieldOrdinary j) (ctorTerm η s' c ls ps)
  simp only [CaseTrees.subst_wkSubst] at hred
  have hdef := WHRedS.defeq hE hΓf hred hX
  have hw := hdef.wkN (Δ := ((E.get η).block.ctors s' c).ihTele ls ps
    fun _ => imotive E Q η s' hidx ls u ps (ICT.splitIdx hidx is) A T)
  rw [CaseTrees.caseTele_eq, caseType_eq_ind]
  simp only [Expr.wkN_sort] at hw
  exact hw

/-- **The split rule with the canonical motive.** The premises about the motive are discharged;
what remains are the typing of the parameters, indices, index type and result type, the
constructor index, the unifiers and the branches. -/
theorem ITyped.split' (hE : EnvWF E) {Q : EqPkg E ℓ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {hidx : ∀ s', ι.nindices s' = 1}
    {ls : Fin ι.nlevels → Level ℓ} {l u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {A T : Expr ζ ℓ n}
    {m : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Nat}
    {Δ' : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → Ctx ζ ℓ 0 (m s' c)}
    {U : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Unifier ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1) (m s' c)}
    {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → ICT ζ ℓ (m s' c)}
    (hsort : ∀ s', s' = s)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hA : E[Γ] ⊢ A : .sort u)
    (hi : E[Γ] ⊢ ICT.splitIdx hidx is : A)
    (hAidx : E[Γ] ⊢ A ≡ (E.get η).block.indexType ls s ps is (idx0 hidx s) : .sort u)
    (hT : E[Γ] ⊢ T : .sort l)
    (hcidx : ∀ s' c, E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps] ⊢
      ctorIdx E η s' hidx c ls ps : (A.wkN _).wkN _)
    (hU : ∀ s' c, (U s' c).OK E
      (branchCtx E Q Γ η s' hidx c ls u ps (ICT.splitIdx hidx is) A) (Δ' s' c))
    (hunif : ∀ s' c, (br s' c).isAbsurd = false →
      E[Δ' s' c] ⊢ (ctorIdx E η s' hidx c ls ps).wk.subst (U s' c).g ≡
        ((((ICT.splitIdx hidx is).wkN _).wkN _).wk).subst (U s' c).g :
        ((((A.wkN _).wkN _).wk).subst (U s' c).g))
    (hbr : ∀ s' c, ITyped E Q (Δ' s' c) (br s' c)
      ((branchType (ι.ctors s' c).nfields (ι.ctors s' c).nrecFields T).subst (U s' c).g)) :
    ITyped E Q (Γ.snoc (.ind η s ls ps is))
      (.split η s hidx ls l u l ps is A (imotive E Q η s hidx ls u ps (ICT.splitIdx hidx is) A T)
        T m Δ' U br) T.wk :=
  .split hsort hrec hps his hA hi hAidx hT (imotive_typed hE Q hΓ hps hA hAidx hi hT)
    (imotive_res hE Q hΓ hsort hps his hA hAidx hi hT)
    (fun s' c => imotive_case hE Q hΓ hsort hps hA hAidx hi hT s' c) hcidx hU hunif hbr

end CaseTrees.Indexed
