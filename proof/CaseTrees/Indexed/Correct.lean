import CaseTrees.Indexed.Elab

/-!
# Typing and clauses of the elaboration of indexed case trees
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

/-- Weakening past the field telescope of a constructor. -/
theorem Defeq.wkFields {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢
      (e₁.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields ≡
      (e₂.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields :
      (t.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields := by
  have hp := (h.wkN (Δ := ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps)).wkN
    (Δ := ((E.get η).block.ctors s c).recursiveFieldTele η ls
      (fun p => (ps p).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0))
  simpa [Tele.append_assoc, Ctor.fieldTele] using hp

/-- The context of a branch is well formed. -/
theorem branchCtx_ok (hE : EnvWF E) (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s' : Fin ι.nsorts}
    {hidx : ∀ s', ι.nindices s' = 1} {c : Fin (ι.nctors s')} {ls : Fin ι.nlevels → Level ℓ}
    {u : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n} {i A : Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hA : E[Γ] ⊢ A : .sort u) (hi : E[Γ] ⊢ i : A)
    (hcidx : E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps] ⊢
      ctorIdx E η s' hidx c ls ps : (A.wkN _).wkN _) :
    E[branchCtx E Q Γ η s' hidx c ls u ps i A] ⊢ ok := by
  have hB := (hE.entryWF η).block
  have hF := ((hB.ctors s' c).fieldTele rfl hΓ hps).appendCtxWF hΓ
  have hA' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hA
  have hi' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hi
  simp only [Expr.wkN_sort] at hA'
  exact .snoc hF ⟨_, Q.eq_typed hA' hcidx hi'⟩

/-- **Typing.** The elaboration of a well-typed indexed case tree is well typed. -/
theorem ielab_typed (hE : EnvWF E) {Q : EqPkg E ℓ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ct : ICT ζ ℓ n} {T : Expr ζ ℓ n} (h : ITyped E Q Γ ct T) (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ ielab E Q ct : T := by
  induction h with
  | leaf hrhs => exact hrhs
  | absurd ht => exact ht
  | conv _ hTT' ih => exact Defeq.defeqDF hTT' (ih hΓ)
  | @split n Γ ι η s hidx ls l u lT ps is A M T m Δ' U br hsort hrec hps his hA hi _ hT hmot
      hres hcase hcidx hU hunif hbr ih =>
    have .snoc hΓ₀ _ := hΓ
    have hB := (hE.entryWF η).block
    have hwk := SubstWF.wk (.ind η s ls ps is) hΓ₀
    have hms : ∀ s₁, E[Γ] ⊢ (fun _ => M) s₁ : (E.get η).block.motiveType η ls ps l s₁ := by
      intro s₁; obtain rfl := hsort s₁; exact hmot
    -- the minor premises
    have hminor : ∀ s' c, E[Γ] ⊢ iminor E Q η hidx ls u ps (ICT.splitIdx hidx is) A M s' c
        ((U s' c).elim lT (branchType _ _ T) (ielab E Q (br s' c))) :
        (E.get η).block.caseFnType η ls ps (fun _ => M) s' c := by
      intro s' c
      have hΔc := branchCtx_ok hE Q hΓ₀ (c := c) (s' := s') (hidx := hidx) (u := u) hps hA hi
        (hcidx s' c)
      have hF := ((hB.ctors s' c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
      have hA' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hA
      have hi' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hi
      have hT' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hT
      simp only [Expr.wkN_sort] at hA' hT'
      have hP := Q.eq_typed hA' (hcidx s' c) hi'
      have hTc : E[branchCtx E Q Γ η s' hidx c ls u ps (ICT.splitIdx hidx is) A] ⊢
          branchType _ _ T : .sort lT := hT'.wk _
      have hb := ih s' c ((hU s' c).okT hΔc)
      have hel := (hU s' c).elim_typed hΔc hTc hb
      have hlam : E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps] ⊢
          Expr.lam (branchEq E Q η s' hidx c ls u ps (ICT.splitIdx hidx is) A)
            ((U s' c).elim lT (branchType _ _ T) (ielab E Q (br s' c))) :
          .forallE (branchEq E Q η s' hidx c ls u ps (ICT.splitIdx hidx is) A)
            (branchType _ _ T) :=
        Defeq.lamDF hP hTc hTc hel hel
      have hctx := (hB.caseTele (c := c) hΓ₀ hps hms).appendCtxWF hΓ₀
      unfold iminor Inductive.caseFnType
      apply Ctx.lam_congr hctx
      have h2 := hlam.wkN (Δ := ((E.get η).block.ctors s' c).ihTele ls ps fun _ => M)
      rw [CaseTrees.caseTele_eq] at hctx ⊢
      have h3 := hcase s' c
      rw [CaseTrees.caseTele_eq] at h3
      exact Defeq.defeqDF h3.symm h2
    -- the recursor application
    have hrecr : E[Γ.snoc (.ind η s ls ps is)] ⊢
        Expr.recr η s ls l (fun p => (ps p).wk) (fun _ => M.wk)
          (fun s' c => (iminor E Q η hidx ls u ps (ICT.splitIdx hidx is) A M s' c
            ((U s' c).elim lT (branchType _ _ T) (ielab E Q (br s' c)))).wk)
          (fun i => (is i).wk) (.var (Fin.last _)) :
        .forallE (Q.eq u A.wk (ICT.splitIdx hidx is).wk (ICT.splitIdx hidx is).wk) T.wk.wk := by
      refine Defeq.defeqDF hres ?_
      refine Defeq.recrDF hrec (fun p => ?_) (fun s₁ => ?_) (fun s₁ c₁ => ?_)
        (fun i => ?_) (CtxWF.varLast hΓ) hres.left
      · have h := (hps p).substitution hwk
        simpa only [Inductive.paramType_subst, Expr.subst_wk] using h
      · have h := (hms s₁).substitution hwk
        simpa only [Inductive.motiveType_subst, Expr.subst_wk] using h
      · have h := (hminor s₁ c₁).substitution hwk
        simpa only [Inductive.caseFnType_subst, Expr.subst_wk] using h
      · have h := (his i).substitution hwk
        simpa only [Inductive.indexType_subst, Expr.subst_wk] using h
    have hAw := hA.wk (.ind η s ls ps is)
    have hiw := hi.wk (.ind η s ls ps is)
    have hP := Q.eq_typed hAw hiw hiw
    have hTw := (hT.wk (.ind η s ls ps is)).wk
      (Q.eq u A.wk (ICT.splitIdx hidx is).wk (ICT.splitIdx hidx is).wk)
    have hrefl := Q.refl_typed hAw hiw
    have h := Defeq.appDF hP hTw hrecr hrefl (by rw [Expr.inst_wk]; exact hT.wk _)
    rw [Expr.inst_wk] at h
    exact h

/-! ## Clauses -/

/-- A frame under a substitution (copied from `EraseProof/Bridge/Cong.lean`). -/
def frameSubst {n m : Nat} (σ : Subst ζ ℓ n m) : Frame ζ ℓ n → Frame ζ ℓ m
  | .app a => .app (a.subst σ)
  | .recr η s ls l ps ms mins is =>
    .recr η s ls l (fun p => (ps p).subst σ) (fun t => (ms t).subst σ)
      (fun t c => (mins t c).subst σ) (fun i => (is i).subst σ)
  | .quotLift η l₁ l₂ α r β f h =>
    .quotLift η l₁ l₂ (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ) (h.subst σ)
  | .quotInd η l α r β f => .quotInd η l (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ)

theorem plug_subst {n m : Nat} (σ : Subst ζ ℓ n m) (K : Frame ζ ℓ n) (e : Expr ζ ℓ n) :
    (K.plug e).subst σ = (frameSubst σ K).plug (e.subst σ) := by
  cases K <;> rfl

/-- Weak-head reduction is stable under substitution. Copied from
`EraseProof.CongRed.WHRed.subst` (`EraseProof/Bridge/Cong.lean`), so that this library does not
import the #erase proof. -/
theorem whred_subst {n m : Nat} {e₁ e₂ : Expr ζ ℓ n} (h : WHRed E e₁ e₂) (σ : Subst ζ ℓ n m) :
    WHRed E (e₁.subst σ) (e₂.subst σ) := by
  induction h generalizing m with
  | frame _ ih => rw [plug_subst, plug_subst]; exact .frame (ih σ)
  | beta =>
    simp only [Expr.subst]
    rw [Expr.inst_subst]
    exact .beta
  | zeta =>
    simp only [Expr.subst]
    rw [Expr.inst_subst]
    exact .zeta
  | delta => simp only [Expr.subst, Expr.wkClosed_subst]; exact .delta
  | iota => simp only [Expr.subst, Inductive.iotaRhs_subst]; exact .iota
  | quotIota => exact .quotIota
  | quotIndIota => exact .quotIndIota

theorem whredS_subst {n m : Nat} {e₁ e₂ : Expr ζ ℓ n} (h : WHRedS E e₁ e₂)
    (σ : Subst ζ ℓ n m) : WHRedS E (e₁.subst σ) (e₂.subst σ) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (whred_subst h σ)

theorem iminor_eq (E : Env ζ) (Q : EqPkg E ℓ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (hidx : ∀ s', ι.nindices s' = 1) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (i A M : Expr ζ ℓ n) (s' : Fin ι.nsorts)
    (c : Fin (ι.nctors s'))
    (body : Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1)) :
    iminor E Q η hidx ls u ps i A M s' c body =
      minorFor E η ls ps M s' c (.lam (branchEq E Q η s' hidx c ls u ps i A) body) := rfl

/-- The recursor of a split with minor premises `minorFor … (F s' c)`, instantiated by the
pattern substitution of constructor `c`, reduces by ι and β to `F s c` (M1's `split_whred`,
for any motive and minor bodies). -/
theorem recr_ctor_whred (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) (M : Expr ζ ℓ n)
    (F : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields))
    (c : Fin (ι.nctors s)) :
    E ⊢ (Expr.recr η s ls l (fun p => (ps p).wk) (fun _ => M.wk)
        (fun s' c => (minorFor E η ls ps M s' c (F s' c)).wk)
        (fun i => (is i).wk) (.var (Fin.last _))).subst (ctorSubst η s c ls ps) ⤳* F s c := by
  simp only [Expr.subst]
  rw [show ctorSubst η s c ls ps (Fin.last n) = ctorTerm η s c ls ps by simp [ctorSubst]]
  unfold ctorTerm
  refine Relation.ReflTransGen.head WHRed.iota ?_
  unfold Inductive.iotaRhs
  beta_reduce
  rw [← Expr.apps_append _ (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive,
    ← Expr.apps_append, CaseTrees.wk_subst_ctorSubst']
  unfold minorFor
  rw [(Inductive.caseTele_subst ..).lam, CtorSig.liftCaseSubst]
  refine CaseTrees.lam_apps_whred'' (E := E)
    (m := n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nfields +
      (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    _ (by omega) _ _ ?_
  exact CaseTrees.minor_body_subst _ _ _ fun _ => rfl

theorem wkSubst_typed {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n} :
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢
      wkSubst n (ι.ctors s c).nfields (ι.ctors s c).nrecFields ⊣ Γ := by
  intro v
  rw [CaseTrees.subst_wkSubst]
  simp only [wkSubst]
  exact Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) (hΓ.var v)

theorem ctorSubst_comp {n m : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (τ : Subst ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) m) :
    (ctorSubst η s c ls ps).comp τ =
      ((wkSubst n _ _).comp τ).extend ((ctorTerm η s c ls ps).subst τ) := by
  funext v
  cases v using Fin.lastCases <;> simp [ctorSubst, Subst.comp]

theorem indexType_idx0 {ι : IndSig} (I : Inductive ζ ι) {n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (s : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is is' : Fin (ι.nindices s) → Expr ζ ℓ n) :
    I.indexType ls s ps is (idx0 hidx s) = I.indexType ls s ps is' (idx0 hidx s) := by
  unfold Inductive.indexType
  congr 2
  funext p
  exact absurd p.isLt (by simp [idx0])

theorem fin_idx0 {ι : IndSig} (hidx : ∀ s', ι.nindices s' = 1) (s : Fin ι.nsorts)
    (i : Fin (ι.nindices s)) : i = idx0 hidx s := by
  apply Fin.ext; have h1 := i.isLt; have h2 := hidx s; simp only [idx0]; omega

theorem iclauses_absurd (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (b : ICT ζ ℓ n)
    (h : b.isAbsurd = true) : iclauses E Γ b = [] := by
  cases b <;> simp_all [ICT.isAbsurd, iclauses]

/-- **Clauses.** Every clause of a well-typed indexed case tree holds definitionally: the pattern
substitution (including the inaccessible patterns that unification forces) is well typed, and
the elaborated term instantiated by it is definitionally equal to the right-hand side. -/
theorem ielab_clause (hE : EnvWF E) {Q : EqPkg E ℓ} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ct : ICT ζ ℓ n} {T : Expr ζ ℓ n} (h : ITyped E Q Γ ct T) (hΓ : E[Γ] ⊢ ok) :
    ∀ q ∈ iclauses E Γ ct, E[q.Δ] ⊢ ok ∧
      E[q.Δ] ⊢ q.σ ⊣ Γ ∧ E[q.Δ] ⊢ (ielab E Q ct).subst q.σ ≡ q.rhs : T.subst q.σ := by
  induction h with
  | @leaf n Γ rhs T hrhs =>
    intro q hq
    simp only [iclauses, List.mem_singleton] at hq
    subst hq
    exact ⟨hΓ, SubstWF.id hΓ, by simpa [ielab] using hrhs⟩
  | absurd _ =>
    intro q hq
    simp [iclauses] at hq
  | conv _ hTT' ih =>
    intro q hq
    have ⟨hok, hσ, heq⟩ := ih hΓ q hq
    exact ⟨hok, hσ, Defeq.defeqDF (hTT'.substitution hσ) heq⟩
  | @split n Γ ι η s hidx ls l u lT ps is A M T m Δ' U br hsort hrec hps his hA hi hAidx hT hmot
      hres hcase hcidx hU hunif hbr ih =>
    intro q hq
    have hty := ielab_typed hE (ITyped.split hsort hrec hps his hA hi hAidx hT hmot hres hcase
      hcidx hU hunif hbr) hΓ
    have .snoc hΓ₀ _ := hΓ
    simp only [iclauses, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
    obtain ⟨c, q', hq', rfl⟩ := hq
    have hΔc := branchCtx_ok hE Q hΓ₀ (c := c) (s' := s) (hidx := hidx) (u := u) hps hA hi
      (hcidx s c)
    have hU' := hU s c
    have ⟨hq'ok, hq'σ, hq'eq⟩ := ih s c (hU'.okT hΔc) q' hq'
    have hnab : (br s c).isAbsurd = false := by
      refine Bool.eq_false_iff.mpr fun hab => ?_
      rw [iclauses_absurd E _ _ hab] at hq'
      simp at hq'
    have hun := (hunif s c hnab).substitution hq'σ
    have hτ := SubstWF.comp (hU'.g_wf hΔc) hq'σ
    have hτ' := SubstEq.wk_comp hτ
    set τ := (U s c).g.comp q'.σ with hτdef
    set τ' : Subst ζ ℓ _ _ := Subst.wk.comp τ with hτ'def
    have hσeq : (fun v => ((ictorSubst η s c ls ps v).subst (U s c).g).subst q'.σ) =
        (ctorSubst η s c ls ps).comp τ' := by
      funext v
      simp only [ictorSubst, Expr.subst_subst, Expr.wk_subst, Subst.comp, τ', τ]
      congr 1
    rw [hσeq]
    -- the substitution `ρ` of the variables of `Γ₀`
    set ρ : Subst ζ ℓ n _ := (wkSubst n (ι.ctors s c).nfields (ι.ctors s c).nrecFields).comp τ'
      with hρdef
    have hρ : E[q'.Δ] ⊢ ρ ⊣ Γ := SubstWF.comp (wkSubst_typed hΓ₀) hτ'
    have hwkρ : ∀ e : Expr ζ ℓ n, ((e.wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).subst τ' =
        e.subst ρ := by
      intro e; rw [← CaseTrees.subst_wkSubst, Expr.subst_subst]
    have hwkτ : ∀ e : Expr ζ ℓ _, e.wk.subst τ = e.subst τ' := by
      intro e; rw [Expr.wk_subst]
    -- unification, instantiated by the clause
    have hun' : E[q'.Δ] ⊢ (ctorIdx E η s hidx c ls ps).subst τ' ≡ (ICT.splitIdx hidx is).subst ρ :
        A.subst ρ := by
      have h := hun
      simp only [Expr.subst_subst] at h
      rw [← hτdef] at h; simp only [hwkτ, hwkρ] at h
      exact h
    have hAρ := hA.substitution hρ
    have hiρ := hi.substitution hρ
    -- the constructor term has the type of the split variable
    have hctor : E[q'.Δ] ⊢ (ctorTerm η s c ls ps).subst τ' : (Expr.ind η s ls ps is).subst ρ := by
      have hct := (CaseTrees.ctorTerm_typed hE hΓ₀ c hps).substitution hτ'
      refine Defeq.defeqDF (l := (E.get η).block.level{ls}) ?_ hct
      simp only [Expr.subst]
      have hps' : ∀ p, (((ι.ctors s c).fieldParams ps) p).subst τ' = (ps p).subst ρ := by
        intro p; exact hwkρ (ps p)
      simp only [hps']
      refine Defeq.indDF (fun p => ?_) (fun i => ?_)
      · have h := (hps p).substitution hρ
        simpa only [Inductive.paramType_subst] using h
      · obtain rfl := fin_idx0 hidx s i
        have hconv := hAidx.substitution hρ
        simp only [Inductive.indexType_subst] at hconv
        rw [indexType_idx0 _ ls s hidx _ _ (fun i => (((E.get η).block.ctors s c).targetIndex ls
          ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary i).subst τ')] at hconv
        exact Defeq.defeqDF hconv hun'
    have hσ : E[q'.Δ] ⊢ (ctorSubst η s c ls ps).comp τ' ⊣ Γ.snoc (.ind η s ls ps is) := by
      rw [ctorSubst_comp]
      exact SubstEq.extend hctor hρ
    refine ⟨hq'ok, hσ, ?_⟩
    -- the branch, its type and the proof term passed to it
    set body := (U s c).elim lT (branchType (ι.ctors s c).nfields (ι.ctors s c).nrecFields T)
      (ielab E Q (br s c)) with hbody
    set r' := (Q.refl u A.wk (ICT.splitIdx hidx is).wk).subst ((ctorSubst η s c ls ps).comp τ')
      with hr'
    have hwkσ : ∀ e : Expr ζ ℓ n, e.wk.subst ((ctorSubst η s c ls ps).comp τ') = e.subst ρ := by
      intro e
      rw [Expr.wk_subst, ctorSubst_comp]
      congr 1
      funext v
      simp only [Subst.wk_comp_apply, Subst.extend_castSucc, ρ]
    have hr'eq : r' = Q.refl u (A.subst ρ) ((ICT.splitIdx hidx is).subst ρ) := by
      rw [hr', Q.refl_subst, hwkσ, hwkσ]
    -- reduction
    have hred : E ⊢ (ielab E Q (.split η s hidx ls l u lT ps is A M T m Δ' U br)).subst
        ((ctorSubst η s c ls ps).comp τ') ⤳* (body.subst τ'.lift).inst r' := by
      have hX := recr_ctor_whred E η s ls l ps is M
        (fun s' c => .lam (branchEq E Q η s' hidx c ls u ps (ICT.splitIdx hidx is) A)
          ((U s' c).elim lT (branchType _ _ T) (ielab E Q (br s' c)))) c
      have hX' := WHRedS.frame (.app r') (whredS_subst hX τ')
      simp only [Expr.subst_subst] at hX'
      refine Relation.ReflTransGen.tail hX' ?_
      exact WHRed.beta
    have hty' := hty.substitution hσ
    have hdef := WHRedS.defeq hE hq'ok hred hty'
    rw [Expr.inst_subst_lift] at hdef
    -- the equation variable: `r'` and the clause's proof agree by proof irrelevance
    have hF := ((((hE.entryWF η).block).ctors s c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    have hA' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hA
    have hi' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hi
    have hT' := Defeq.wkFields (η := η) (c := c) (ls := ls) (ps := ps) hT
    simp only [Expr.wkN_sort] at hA' hT'
    have hPF := Q.eq_typed hA' (hcidx s c) hi'
    have hPeq : (branchEq E Q η s hidx c ls u ps (ICT.splitIdx hidx is) A).subst τ' =
        Q.eq u (A.subst ρ) ((ctorIdx E η s hidx c ls ps).subst τ')
          ((ICT.splitIdx hidx is).subst ρ) := by
      unfold branchEq; rw [Q.eq_subst, hwkρ, hwkρ]
    have hP := hPF.substitution hτ'
    have hτlast := hτ (Fin.last _)
    simp only [branchCtx, Ctx.get_last, hwkτ] at hτlast
    have hr'ty : E[q'.Δ] ⊢ r' : (branchEq E Q η s hidx c ls u ps (ICT.splitIdx hidx is) A).subst τ' := by
      rw [hr'eq, hPeq]
      exact Defeq.defeqDF (Q.eq_congr hAρ hun'.symm hiρ) (Q.refl_typed hAρ hiρ)
    have hsub1 : E[q'.Δ] ⊢ τ'.extend r' ≡ τ'.extend (τ (Fin.last _)) ⊣
        branchCtx E Q Γ η s hidx c ls u ps (ICT.splitIdx hidx is) A :=
      SubstEq.extend (Defeq.proofIrrel hP hr'ty hτlast) hτ'
    have hτext : τ'.extend (τ (Fin.last _)) = τ := Subst.extend_wk_comp τ
    rw [hτext] at hsub1
    -- the branch
    have hΔ'ok := hU'.okT hΔc
    have hb := ielab_typed hE (hbr s c) hΔ'ok
    have hTc : E[branchCtx E Q Γ η s hidx c ls u ps (ICT.splitIdx hidx is) A] ⊢
        branchType _ _ T : .sort lT := hT'.wk _
    have hel := hU'.elim_typed hΔc hTc hb
    have hb1 := Defeq.substitution_congr hΔc hsub1 hel
    have hb2 := (hU'.elim_beta hΔc hTc hb).substitution hq'σ
    have hb3 := hq'eq
    simp only [Expr.subst_subst] at hb2 hb3
    rw [← hτdef] at hb2 hb3
    have hTτ : (branchType (ι.ctors s c).nfields (ι.ctors s c).nrecFields T).subst τ = T.subst ρ := by
      unfold branchType; rw [hwkτ, hwkρ]
    have hTr : (branchType (ι.ctors s c).nfields (ι.ctors s c).nrecFields T).subst (τ'.extend r') =
        T.subst ρ := by
      unfold branchType; rw [Expr.wk_subst_extend, hwkρ]
    rw [hTτ] at hb2 hb3
    rw [hTr] at hb1
    rw [hwkσ] at hdef ⊢
    exact hdef.trans (hb1.trans (hb2.trans hb3))

end CaseTrees.Indexed
