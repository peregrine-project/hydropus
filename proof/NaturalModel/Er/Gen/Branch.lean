import NaturalModel.Er.Gen.Oracles

/-!
# The conversion in a branch of a case split

`cvG_branch`: in the branch of the constructor `c` a recursor at the scrutinee may be replaced by the
right side of its computation rule. The guards of the branch are the equation of the scrutinee and
those of its indices; no equation between types is needed. It holds for every inductive block and
every recursor that the kernel accepts, also one into `Prop`.

`CvG.substitution`, `CvG.mono`, `CvG.wk`: a conversion under substitution, more guards and weakening.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-- Weakening of a recursor. -/
theorem wkN_recr {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n)
    (is : Fin (ι.nindices s) → Expr ζ 0 n) (maj : Expr ζ 0 n) : ∀ k : Nat,
    (Expr.recr η s ls l ps ms mins is maj).wkN k =
      .recr η s ls l (fun i => (ps i).wkN k) (fun i => (ms i).wkN k) (fun s c => (mins s c).wkN k)
        (fun i => (is i).wkN k) (maj.wkN k)
  | 0 => rfl
  | k + 1 => by
    show ((Expr.recr η s ls l ps ms mins is maj).wkN k).wk = _
    rw [wkN_recr η s ls l ps ms mins is maj k]
    rfl

variable {n : Nat} {Γ : Ctx ζ 0 0 n}

/-- Weakening by the two parts of a telescope keeps typing. -/
theorem wk2_typed {a b : Nat} {Δ₁ : Ctx ζ 0 n (n + a)} {Δ₂ : Ctx ζ 0 (n + a) (n + a + b)}
    {e e' T : Expr ζ 0 n} (h : E[Γ] ⊢ e ≡ e' : T) :
    E[Γ ++ (Δ₁ ++ Δ₂)] ⊢ (e.wkN a).wkN b ≡ (e'.wkN a).wkN b : (T.wkN a).wkN b := by
  rw [append_assoc']
  exact h.wkN.wkN

/-- **The computation rule for every recursor that the kernel accepts.** The rule of the kernel is for
blocks with large elimination; into `Prop` both sides are proofs. -/
theorem iota_all (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (hal : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ f, E[Γ] ⊢ fds f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)
    (hr : ∀ f, E[Γ] ⊢ recFds f : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f) :
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls l ps ms mins s c fds recFds ≡
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hty : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort l :=
    Inductive.motiveResult_congr (hms s) (fun i => (hB.ctors s c).targetIndex_congr hB.params i hps hf)
      (Defeq.ctor_congr hB hps hf hr)
  have hl := Inductive.iotaLhs_hasType (hB.ctors s c) hal hΓ hps hms hmins hf hr
  have hr' := hB.iotaRhs_hasType hal hΓ hps hms hmins hf hr
  rcases hal with hLE | rfl
  · exact .iota hLE hps hms hmins hf hr hty hl hr'
  · exact .proofIrrel hty hl hr'

section branch

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
  {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
  {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n}
  {maj : Expr ζ 0 n}

/-- The right side of the computation rule in the branch of `c`: the alternative of `c` applied to the
fields and the induction hypotheses. -/
def branchRhs (E : Env ζ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n) :
    Expr ζ 0 (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  (E.get η).block.iotaRhs η ls l ((ι.ctors s c).fieldParams ps) (fun i => wkF s c (ms i))
    (fun s' c' => wkF s c (mins s' c')) s c (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive

/-- **The conversion in a branch**, with the type of the right side. `G` are the other guards. -/
theorem cvG_branch (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {T : Expr ζ 0 n}
    (ht : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T) (c : Fin (ι.nctors s))
    (G : Guards ζ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) :
    CvG E (Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps)
        ((wkF s c maj, fieldNode η s c ls ps) :: (indexGuards E η s c ls ps is ++ G))
        (wkF s c (.recr η s ls l ps ms mins is maj)) (branchRhs E η s c ls l ps ms mins) ∧
      E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ branchRhs E η s c ls l ps ms mins :
        (E.get η).block.iotaType η ls ((ι.ctors s c).fieldParams ps) (fun i => wkF s c (ms i)) s c
          (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  obtain ⟨hal, hps, hms, hmins, his, hmaj⟩ := Defeq.recr_typed hE ht
  have hok : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hw : ∀ {e T : Expr ζ 0 n}, E[Γ] ⊢ e : T →
      E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ wkF s c e : wkF s c T :=
    fun h => wk2_typed h
  have hps' := fun p => CtorWF.fieldParams ((E.get η).block.ctors s c) p hps
  have hms' : ∀ i, E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ wkF s c (ms i) :
      (E.get η).block.motiveType η ls ((ι.ctors s c).fieldParams ps) l i := fun i => by
    have := hw (hms i)
    rwa [wkF, wkF, Inductive.motiveType_wkN, Inductive.motiveType_wkN] at this
  have hmins' : ∀ s' c', E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢
      wkF s c (mins s' c') : (E.get η).block.caseFnType η ls ((ι.ctors s c).fieldParams ps)
        (fun i => wkF s c (ms i)) s' c' := fun s' c' => by
    have := hw (hmins s' c')
    rwa [wkF, wkF, Inductive.caseFnType_wkN, Inductive.caseFnType_wkN] at this
  have hfo := fun f => (hB.ctors s c).fieldOrdinary (η := η) (Γ := Γ) (ls := ls) f hps
  have hfr := fun f => (hB.ctors s c).fieldRecursive (η := η) (ls := ls) f hΓ hps
  have hio := iota_all hE hok hal hps' hms' hmins' hfo hfr
  have hl := hio.left
  have hrecr := hw ht
  refine ⟨?_, hio.symm.left⟩
  have e1 : wkF s c (.recr η s ls l ps ms mins is maj) =
      .recr η s ls l ((ι.ctors s c).fieldParams ps) (fun i => wkF s c (ms i))
        (fun s' c' => wkF s c (mins s' c')) (fun i => wkF s c (is i)) (wkF s c maj) := by
    unfold wkF; rw [wkN_recr, wkN_recr]; rfl
  rw [e1] at hrecr ⊢
  refine .trans (.recr η s ls l _ _ _ _ _ _ _ ⟨_, hrecr⟩ ⟨_, hl⟩ (fun i => ?_) ?_) (.defeq hio)
  · refine .guard (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      ⟨_, hw (his i)⟩ ⟨_, (hB.ctors s c).targetIndex_congr hB.params i hps' hfo⟩
  · exact .guard (List.mem_cons_self ..) ⟨_, hw hmaj⟩ ⟨_, Defeq.ctor_congr hB hps' hfo hfr⟩

end branch

/-! ## Substitution in a conversion -/

theorem Typed.sub {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {τ : Subst ζ 0 n m} {e : Expr ζ 0 n}
    (h : Typed E Γ e) (hτ : SubstWF E Γ Δ τ) : Typed E Δ (e.subst τ) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.substitution hτ⟩

/-- **A typed substitution keeps the conversion**, with the guards substituted. -/
theorem CvG.substitution {m : Nat} {Δ : Ctx ζ 0 0 m} {τ : Subst ζ 0 n m} (hτ : SubstWF E Γ Δ τ)
    {G : Guards ζ n} {a b : Expr ζ 0 n} (h : CvG E Γ G a b) :
    CvG E Δ (G.map fun p => (p.1.subst τ, p.2.subst τ)) (a.subst τ) (b.subst τ) := by
  induction h generalizing m with
  | defeq h => exact .defeq (h.substitution hτ)
  | guard h ha hb => exact .guard (List.mem_map.2 ⟨_, h, rfl⟩) (ha.sub hτ) (hb.sub hτ)
  | symm _ ih => exact (ih hτ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hτ).trans (ih₂ hτ)
  | lam G₀ hA hb hb' h₀ _ ih =>
    have hτ' := SubstWF.lift ⟨_, hA⟩ hτ
    refine .lam (G₀.map fun p => (p.1.subst τ, p.2.subst τ)) (hA.substitution hτ) (hb.substitution hτ')
      (hb'.substitution hτ') (fun p hp => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2, h3⟩ := h₀ q hq
      exact ⟨List.mem_map.2 ⟨q, h1, rfl⟩, h2.sub hτ, h3.sub hτ⟩
    · have := ih hτ'
      simpa only [List.map_map, Function.comp_def, Expr.wk_subst_lift] using this
  | subst Θ σ₁ σ₂ F B hΘ hF h₁ h₂ _ ih =>
    rw [Expr.subst_subst, Expr.subst_subst]
    refine .subst Θ _ _ F B hΘ hF (fun v => ?_) (fun v => ?_) fun v => ih v hτ
    · have := (h₁ v).substitution hτ; rwa [Expr.subst_subst] at this
    · have := (h₂ v).substitution hτ; rwa [Expr.subst_subst] at this
  | proofs ha hA hb hB =>
    exact .proofs (ha.substitution hτ) (hA.substitution hτ) (hb.substitution hτ) (hB.substitution hτ)
  | @eqn _ _ _ pr A α a b l ηeq he hp _ hα ha hb ih =>
    have e : (Quot.eqApp ηeq l α a b).subst τ =
        Quot.eqApp ηeq l (α.subst τ) (a.subst τ) (b.subst τ) := by
      simp only [Quot.eqApp, Expr.subst]
      congr 1 <;> funext i <;> fin_cases i <;> rfl
    have ih := ih hτ
    rw [e] at ih
    exact .eqn ηeq he (hp.substitution hτ) ih (hα.substitution hτ) (ha.substitution hτ)
      (hb.substitution hτ)
  | app h₁ h₂ _ _ ihf iha => exact .app (h₁.sub hτ) (h₂.sub hτ) (ihf hτ) (iha hτ)
  | ind η s ls ps ps' is is' h₁ h₂ _ _ ihp ihi =>
    exact .ind η s ls _ _ _ _ (h₁.sub hτ) (h₂.sub hτ) (fun p => ihp p hτ) fun i => ihi i hτ
  | ctor η s c ls ps ps' fds fds' rs rs' h₁ h₂ _ _ _ ihp ihf ihr =>
    exact .ctor η s c ls _ _ _ _ _ _ (h₁.sub hτ) (h₂.sub hτ) (fun p => ihp p hτ) (fun f => ihf f hτ) fun f => ihr f hτ
  | recr η s ls l ps ms mins is is' maj maj' h₁ h₂ _ _ ihi ihm =>
    exact .recr η s ls l _ _ _ _ _ _ _ (h₁.sub hτ) (h₂.sub hτ) (fun i => ihi i hτ) (ihm hτ)

/-- More guards. -/
theorem CvG.mono {G G' : Guards ζ n} (hG : ∀ p ∈ G, p ∈ G') {a b : Expr ζ 0 n}
    (h : CvG E Γ G a b) : CvG E Γ G' a b := by
  induction h with
  | defeq h => exact .defeq h
  | guard h ha hb => exact .guard (hG _ h) ha hb
  | symm _ ih => exact (ih hG).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hG).trans (ih₂ hG)
  | lam G₀ hA hb hb' h₀ h _ => exact .lam G₀ hA hb hb' (fun p hp => ⟨hG p (h₀ p hp).1, (h₀ p hp).2⟩) h
  | subst Θ σ₁ σ₂ F B hΘ hF h₁ h₂ _ ih => exact .subst Θ σ₁ σ₂ F B hΘ hF h₁ h₂ fun v => ih v hG
  | proofs ha hA hb hB => exact .proofs ha hA hb hB
  | eqn ηeq he hp _ hα ha hb ih => exact .eqn ηeq he hp (ih hG) hα ha hb
  | app h₁ h₂ _ _ ihf iha => exact .app h₁ h₂ (ihf hG) (iha hG)
  | ind η s ls ps ps' is is' h₁ h₂ _ _ ihp ihi =>
    exact .ind η s ls _ _ _ _ h₁ h₂ (fun p => ihp p hG) fun i => ihi i hG
  | ctor η s c ls ps ps' fds fds' rs rs' h₁ h₂ _ _ _ ihp ihf ihr =>
    exact .ctor η s c ls _ _ _ _ _ _ h₁ h₂ (fun p => ihp p hG) (fun f => ihf f hG) fun f => ihr f hG
  | recr η s ls l ps ms mins is is' maj maj' h₁ h₂ _ _ ihi ihm =>
    exact .recr η s ls l _ _ _ _ _ _ _ h₁ h₂ (fun i => ihi i hG) (ihm hG)

/-- **Weakening of a conversion by one variable.** -/
theorem CvG.wk {G : Guards ζ n} (hΓ : E[Γ] ⊢ ok) (A : Expr ζ 0 n) {a b : Expr ζ 0 n}
    (h : CvG E Γ G a b) : CvG E (Γ.snoc A) (G.map fun p => (p.1.wk, p.2.wk)) a.wk b.wk := by
  have := h.substitution (SubstWF.wk A hΓ)
  simpa only [Expr.subst_wk] using this

end NaturalModel.E4.Gen
