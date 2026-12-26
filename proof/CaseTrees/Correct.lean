import CaseTrees.Elab
import Metalean.Typing.Inductive
import Metalean.Typing.Env
import Metalean.Typing.Telescope
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import MetaleanExt.Compat.Metatheory.SubjectReduction
import MetaleanExt.StructSemantics.Compat

open Metalean.OldSet

namespace CaseTrees

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-! ## Substitution identities -/

theorem subst_wkSubst {n a b : Nat} (e : Expr ζ ℓ n) :
    e.subst (wkSubst n a b) = (e.wkN a).wkN b := by
  have h : wkSubst (ζ := ζ) (ℓ := ℓ) n a b =
      fun v => .var ((Ren.wkN b).comp (Ren.wkN a) v) := by
    funext v; simp [wkSubst, Ren.comp, Ren.wkN]
  rw [h, Expr.subst_vars, Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]

theorem wk_subst_ctorSubst {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (e : Expr ζ ℓ n) :
    e.wk.subst (ctorSubst η s c ls ps) = (e.wkN _).wkN _ := by
  rw [Expr.wk_subst, ← subst_wkSubst]
  congr 1
  funext v
  simp [ctorSubst]

theorem wkN_app {n : Nat} (f a : Expr ζ ℓ n) (k : Nat) :
    (Expr.app f a).wkN k = .app (f.wkN k) (a.wkN k) := by
  simp [Expr.wkN_eq_rename]

theorem wkN_ctor {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) (k : Nat) :
    (Expr.ctor η s c ls ps fds recFds).wkN k =
      .ctor η s c ls (fun i => (ps i).wkN k) (fun i => (fds i).wkN k)
        (fun i => (recFds i).wkN k) := by
  simp [Expr.wkN_eq_rename]

theorem funext_fin_zero {k : Nat} {α : Sort _} (h : k = 0) (f g : Fin k → α) : f = g :=
  funext fun i => absurd i.isLt (by omega)

variable {E : Env ζ}

/-! ## The pattern substitution of a branch is well typed -/

theorem ctorTerm_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (c : Fin (ι.nctors s))
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ ctorTerm η s c ls ps :
      .ind η s ls ((ι.ctors s c).fieldParams ps)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls ((ι.ctors s c).fieldParams ps)
          (ι.ctors s c).fieldOrdinary i) := by
  have hB := (hE.entryWF η).block
  have hctor := hB.ctors s c
  have hΓ' := (hctor.fieldTele rfl hΓ hps).appendCtxWF hΓ
  have hps' := fun p => CtorWF.fieldParams (ps₂ := ps) ((E.get η).block.ctors s c) p hps
  have hfields := fun f => hctor.fieldOrdinary f hps
  have hrec := fun f => hctor.fieldRecursive f hΓ hps
  have hσ := hctor.fieldTargetSubst hps
  exact Defeq.ctor_congr hB hps' hfields hrec


theorem ctorSubst_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (c : Fin (ι.nctors s))
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} (hidx : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ ctorSubst η s c ls ps ⊣
      Γ.snoc (.ind η s ls ps is) := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    rw [Ctx.get_last, wk_subst_ctorSubst, Expr.wkN_ind, Expr.wkN_ind]
    simp only [ctorSubst, Subst.extend_last]
    have h := ctorTerm_typed hE hΓ c hps
    rwa [funext_fin_zero hidx (fun i => ((E.get η).block.ctors s c).targetIndex ls
      ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary i)] at h
  | cast v =>
    rw [Ctx.get_castSucc, wk_subst_ctorSubst]
    simp only [ctorSubst, Subst.extend_castSucc, wkSubst]
    have hp := ((hΓ.var v).wkN (Δ := ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps)).wkN
      (Δ := ((E.get η).block.ctors s c).recursiveFieldTele η ls
        (fun p => (ps p).wkN (ι.ctors s c).nfields) (Expr.boundVars n (ι.ctors s c).nfields 0))
    simpa [Tele.append_assoc, Ctor.fieldTele] using hp


theorem caseType_eq {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (M : Expr ζ ℓ n) (hidx : ι.nindices s = 0) :
    ((Inductive.motiveResult M.wk (fun i => (is i).wk) (.var (Fin.last n))).subst
        (ctorSubst η s c ls ps)).wkN (ι.ctors s c).nrecFields =
      (E.get η).block.caseType η ls ps (fun _ => M) s c := by
  unfold Inductive.caseType Inductive.motiveResult
  rw [Expr.apps_eq_self_of_zero hidx, Expr.apps_eq_self_of_zero hidx]
  change (Expr.app (M.wk.subst (ctorSubst η s c ls ps))
    (ctorSubst η s c ls ps (Fin.last n))).wkN _ = _
  rw [wk_subst_ctorSubst, wkN_app]
  simp only [ctorSubst, Subst.extend_last, ctorTerm, wkN_ctor]
  rfl


theorem caseTele_eq {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (Γ : Ctx ζ ℓ 0 n) :
    Γ ++ (E.get η).block.caseTele η ls ps ms s c =
      Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps ++
        ((E.get η).block.ctors s c).ihTele ls ps ms := by
  rw [Inductive.caseTele, Tele.append_assoc]

/-- The minor premise of a branch is typed by the recursor's case type. -/
theorem minorFor_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {M : Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmot : E[Γ] ⊢ M : (E.get η).block.motiveType η ls ps l s)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢
      Inductive.motiveResult M.wk (fun i => (is i).wk) (.var (Fin.last n)) ≡ T : .sort l)
    (c : Fin (ι.nctors s))
    {b : Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    (hb : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ b :
      T.subst (ctorSubst η s c ls ps)) :
    E[Γ] ⊢ minorFor E η ls ps M s c b :
      (E.get η).block.caseFnType η ls ps (fun _ => M) s c := by
  have hB := (hE.entryWF η).block
  have hms : ∀ s₁, E[Γ] ⊢ (fun _ => M) s₁ : (E.get η).block.motiveType η ls ps l s₁ := by
    intro s₁; obtain rfl := hsort s₁; exact hmot
  have hctx := (hB.caseTele (c := c) hΓ hps hms).appendCtxWF hΓ
  unfold minorFor Inductive.caseFnType
  apply Ctx.lam_congr hctx
  have hσ := ctorSubst_typed (is := is) hE hΓ c hidx hps
  have h1 := (hT.substitution hσ).wkN (Δ := ((E.get η).block.ctors s c).ihTele ls ps fun _ => M)
  have h2 := hb.wkN (Δ := ((E.get η).block.ctors s c).ihTele ls ps fun _ => M)
  rw [caseType_eq (E := E) η s c ls ps is M hidx] at h1
  have h1' : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps ++
      ((E.get η).block.ctors s c).ihTele ls ps fun _ => M] ⊢
      (T.subst (ctorSubst η s c ls ps)).wkN (ι.ctors s c).nrecFields ≡
      (E.get η).block.caseType η ls ps (fun _ => M) s c : .sort l := by
    have h := h1.symm
    rwa [show (Expr.sort l : Expr ζ ℓ (n + 1)).subst (ctorSubst η s c ls ps) = .sort l from rfl,
      Expr.wkN_sort] at h
  rw [caseTele_eq]
  exact Defeq.defeqDF h1' h2


/-! ## Typing -/

/-- The recursor term of a split is typed by the result type when its branch bodies are typed by
the result type instantiated by the pattern substitutions. -/
theorem splitTerm_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {bs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)}
    (hΓ : E[Γ.snoc (.ind η s ls ps is)] ⊢ ok)
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmot : E[Γ] ⊢ motiveFor E η s ls ps T : (E.get η).block.motiveType η ls ps l s)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢
      Inductive.motiveResult (motiveFor E η s ls ps T).wk (fun i => (is i).wk)
        (.var (Fin.last n)) ≡ T : .sort l)
    (hb : ∀ s' c, E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps] ⊢ bs s' c :
      T.subst (ctorSubst η s' c ls ps)) :
    E[Γ.snoc (.ind η s ls ps is)] ⊢ splitTerm E η s ls l ps is T bs : T := by
  have .snoc hΓ₀ _ := hΓ
  have hwk := SubstWF.wk (.ind η s ls ps is) hΓ₀
  unfold splitTerm
  refine Defeq.defeqDF hT ?_
  refine Defeq.recrDF hrec (fun p => ?_) (fun s₁ => ?_) (fun s₁ c₁ => ?_)
    (fun i => absurd i.isLt (by omega)) ?_ hT.left
  · have h := (hps p).substitution hwk
    simpa only [Inductive.paramType_subst, Expr.subst_wk] using h
  · obtain rfl := hsort s₁
    have h := hmot.substitution hwk
    simpa only [Inductive.motiveType_subst, Expr.subst_wk] using h
  · obtain rfl := hsort s₁
    have h := (minorFor_typed hE hΓ₀ hsort hidx hps hmot hT c₁ (hb s₁ c₁)).substitution hwk
    simpa only [Inductive.caseFnType_subst, Expr.subst_wk] using h
  · exact CtxWF.varLast hΓ

/-- The prefix of a well-formed appended context is well formed. -/
theorem ctxWF_of_append {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ t ih =>
    have .snoc h _ := h
    exact ih h

/-! ## Clauses: reduction of a split on a constructor -/

/-- A λ over a telescope of `k` binders applied to `k` arguments reduces by β to its body with the
arguments substituted. Copied from `EraseProof.Ctx.lam_apps_whred` (`EraseProof/Bridge/Perm.lean`),
so that this library does not import the #erase proof. -/
theorem lam_apps_whred {E : Env ζ} {n m k : Nat} (Δ : Ctx ζ ℓ n m) (hk : m = n + k)
    (e : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ n) (σ : Subst ζ ℓ m n)
    (hσ : ∀ v : Fin m, σ v = if h : v.val < n then .var ⟨v.val, h⟩ else xs ⟨v.val - n, by omega⟩) :
    E ⊢ (Δ.lam e).apps xs ⤳* e.subst σ := by
  subst hk
  induction Δ using Tele.addInduction with
  | nil =>
    have : σ = Subst.id := funext fun v => by
      rw [hσ]; simp [Subst.id]
    subst this
    simp [Expr.subst_id]
    exact .refl
  | snoc k Δ₀ t₁ ih =>
    let σ₀ : Subst ζ ℓ (n + k) n := fun v => σ v.castSucc
    have h₀ := ih (fun i => xs i.castSucc) (.lam t₁ e) σ₀ fun v => by
      simp only [σ₀, hσ, Fin.val_castSucc]
      split_ifs <;> first | omega | rfl
    have hσ' : σ = σ₀.extend (xs (Fin.last k)) := by
      funext v
      cases v using Fin.lastCases with
      | last =>
        rw [hσ]
        split
        · rename_i h; exact absurd h (by simp [Nat.add_eq])
        exact (congrArg xs (Fin.ext (by simp))).trans (Subst.extend_last σ₀ _).symm
      | cast v => simp [σ₀]
    rw [Expr.apps_last]
    refine (WHRedS.frame (.app (xs (Fin.last k))) h₀).tail ?_
    simp only [Frame.plug, Expr.subst]
    have := WHRed.beta (E := E) (t := t₁.subst σ₀) (e' := e.subst σ₀.lift) (a := xs (Fin.last k))
    rwa [Expr.inst_subst_lift, ← hσ'] at this

theorem lam_apps_whred' {E : Env ζ} {n m k : Nat} (Δ : Ctx ζ ℓ n m) (hk : m = n + k)
    (e : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ n) :
    E ⊢ (Δ.lam e).apps xs ⤳* e.subst
      (fun v => if h : v.val < n then .var ⟨v.val, h⟩ else xs ⟨v.val - n, by omega⟩) :=
  lam_apps_whred Δ hk e xs _ fun _ => rfl

theorem lam_apps_whred'' {E : Env ζ} {n m k : Nat} (Δ : Ctx ζ ℓ n m) (hk : m = n + k)
    (e : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ n) {r : Expr ζ ℓ n}
    (heq : e.subst
      (fun v => if h : v.val < n then .var ⟨v.val, h⟩ else xs ⟨v.val - n, by omega⟩) = r) :
    E ⊢ (Δ.lam e).apps xs ⤳* r :=
  heq ▸ lam_apps_whred' Δ hk e xs

theorem wk_subst_ctorSubst' {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (e : Expr ζ ℓ n) :
    e.wk.subst (ctorSubst η s c ls ps) = e.subst (wkSubst n _ _) := by
  rw [Expr.wk_subst]
  congr 1
  funext v
  simp [ctorSubst]


theorem append3_left {α : Sort _} {a b c : Nat} (A : Fin a → α) (B : Fin b → α) (C : Fin c → α)
    (i : Fin (a + b + c)) (h : i.val < a) : Fin.append (Fin.append A B) C i = A ⟨i.val, h⟩ := by
  have : i = Fin.castAdd c (Fin.castAdd b ⟨i.val, h⟩) := Fin.ext rfl
  exact (congrArg (Fin.append (Fin.append A B) C) this).trans
    (by rw [Fin.append_left, Fin.append_left])

theorem append3_mid {α : Sort _} {a b c : Nat} (A : Fin a → α) (B : Fin b → α) (C : Fin c → α)
    (i : Fin (a + b + c)) (h₁ : a ≤ i.val) (h₂ : i.val < a + b) :
    Fin.append (Fin.append A B) C i = B ⟨i.val - a, by omega⟩ := by
  have : i = Fin.castAdd c (Fin.natAdd a ⟨i.val - a, by omega⟩) := Fin.ext (by simp; omega)
  exact (congrArg (Fin.append (Fin.append A B) C) this).trans
    (by rw [Fin.append_left, Fin.append_right])

/-- The substitution left by the β-steps of a minor premise applied to the field variables is the
identity on the branch. -/
theorem minor_body_subst {n nf nr : Nat} (b : Expr ζ ℓ (n + nf + nr))
    (ihs : Fin nr → Expr ζ ℓ (n + nf + nr)) (σ : Subst ζ ℓ (n + nf + nr + nf + nr + nr) (n + nf + nr))
    (hσ : ∀ v : Fin (n + nf + nr + nf + nr + nr), σ v =
      if h : v.val < n + nf + nr then .var ⟨v.val, h⟩ else
        Fin.append (Fin.append (fun f : Fin nf => (Expr.var (f.natAdd n)).wkN nr)
          (fun f : Fin nr => (Expr.var (f.natAdd (n + nf)) : Expr ζ ℓ (n + nf + nr)))) ihs
          ⟨v.val - (n + nf + nr), by omega⟩) :
    ((b.wkN nr).subst
      ((((wkSubst (ζ := ζ) (ℓ := ℓ) n nf nr).liftN nf).liftN nr).liftN nr)).subst σ = b := by
  rw [Expr.wkN_eq_rename, Expr.rename_subst, Expr.subst_subst]
  conv_rhs => rw [← Expr.subst_id b]
  congr 1
  funext v
  simp only [Subst.comp, Subst.precomp, Ren.wkN, Subst.liftN_castAdd]
  cases v using Fin.addCases with
  | left v =>
    cases v using Fin.addCases with
    | left v =>
      simp [wkSubst, hσ, Subst.id]
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    | right j =>
      simp [hσ, Subst.id]
      rw [append3_left _ _ _ _ (by simp)]
  | right j =>
    simp [hσ, Subst.id]
    rw [dite_eq_right (by omega), append3_mid _ _ _ _ (by simp; omega) (by simp; omega)]
    congr 1; ext; simp; omega


/-- The recursor term of a split, instantiated by the pattern substitution of constructor `c`,
reduces by ι and β to the branch body of `c`. -/
theorem splitTerm_whred (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (T : Expr ζ ℓ (n + 1))
    (bs : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields))
    (c : Fin (ι.nctors s)) :
    E ⊢ (splitTerm E η s ls l ps is T bs).subst (ctorSubst η s c ls ps) ⤳* bs s c := by
  unfold splitTerm
  simp only [Expr.subst]
  rw [show ctorSubst η s c ls ps (Fin.last n) = ctorTerm η s c ls ps by simp [ctorSubst]]
  unfold ctorTerm
  refine Relation.ReflTransGen.head WHRed.iota ?_
  unfold Inductive.iotaRhs
  beta_reduce
  rw [← Expr.apps_append _ (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive,
    ← Expr.apps_append, wk_subst_ctorSubst']
  unfold minorFor
  rw [(Inductive.caseTele_subst ..).lam, CtorSig.liftCaseSubst]
  refine lam_apps_whred'' (E := E)
    (m := n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nfields +
      (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + (ι.ctors s c).nrecFields)
    _ (by omega) _ _ ?_
  exact minor_body_subst _ _ _ fun _ => rfl

/-- A split, instantiated by the pattern substitution of constructor `c`, reduces by ι and β to
the branch of `c`. -/
theorem split_whred (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (T : Expr ζ ℓ (n + 1))
    (br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields))
    (c : Fin (ι.nctors s)) :
    E ⊢ («elab» E (.split η s ls l ps is T br)).subst (ctorSubst η s c ls ps) ⤳*
      «elab» E (br s c) :=
  splitTerm_whred E η s ls l ps is T _ c

/-! ## The motive computed from the result type

`Typed.split` asks for the typing of `motiveFor E η s ls ps T` and for the β-equation of the motive
applied to the split variable. Both follow from `E[Γ.snoc A] ⊢ T : .sort l` for a block without
indices (`motiveFor_typed`, `motiveFor_beta`); `Typed.split'` is the resulting typing rule. -/

theorem subst_castAdd_eq_wkN {n : Nat} (k : Nat) (e : Expr ζ ℓ n) :
    e.subst (fun v => .var (v.castAdd k)) = e.wkN k := by
  rw [Expr.subst_vars, Expr.wkN_eq_rename]; rfl

theorem apps_snoc {n k : Nat} (f : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) (a : Expr ζ ℓ n) :
    (f.apps args).app a = f.apps (Fin.snoc args a) := by
  rw [Expr.apps_last]; simp

theorem motiveFor_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    (hidx : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l) :
    E[Γ] ⊢ motiveFor E η s ls ps T : (E.get η).block.motiveType η ls ps l s := by
  have hB := (hE.entryWF η).block
  have htele := hB.motiveTele (s := s) hΓ hps
  have hctx := htele.appendCtxWF hΓ
  unfold motiveFor Inductive.motiveType
  apply Ctx.lam_congr hctx
  have hA : E[Γ] ⊢ (Expr.ind η s ls ps is) typ :=
    ⟨_, Defeq.indDF hps fun i => absurd i.isLt (by omega)⟩
  have hρ : E[Γ ++ (E.get η).block.indexTele ls s ps] ⊢
      (fun v => .var (v.castAdd (ι.nindices s))) ⊣ Γ := by
    intro v
    have h := (hΓ.var v).wkN (Δ := (E.get η).block.indexTele ls s ps)
    rwa [Expr.var_wkN, ← subst_castAdd_eq_wkN] at h
  have hlift := SubstWF.lift hA hρ
  have h := hT.substitution hlift
  have hAeq : (Expr.ind η s ls ps is).subst (fun v => .var (v.castAdd (ι.nindices s))) =
      .ind η s ls (fun p => (ps p).wkN (ι.nindices s))
        (fun i => .var ⟨n + i.val, by omega⟩) := by
    show Expr.ind η s ls _ _ = _
    congr 1
    · funext p; exact subst_castAdd_eq_wkN _ _
    · exact funext_fin_zero hidx _ _
  rw [hAeq] at h
  exact h

theorem motiveFor_beta (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l) :
    E[Γ.snoc (.ind η s ls ps is)] ⊢
      Inductive.motiveResult (motiveFor E η s ls ps T).wk (fun i => (is i).wk)
        (.var (Fin.last n)) ≡ T : .sort l := by
  have hB := (hE.entryWF η).block
  have hA : E[Γ] ⊢ (Expr.ind η s ls ps is) typ :=
    ⟨_, Defeq.indDF hps fun i => absurd i.isLt (by omega)⟩
  have hΓ' : E[Γ.snoc (.ind η s ls ps is)] ⊢ ok := hΓ.snoc hA
  have hwk := SubstWF.wk (.ind η s ls ps is) hΓ
  have hmot := (motiveFor_typed hE hΓ hidx hps hT).substitution hwk
  simp only [Inductive.motiveType_subst, Expr.subst_wk] at hmot
  have hps' : ∀ p, E[Γ.snoc (.ind η s ls ps is)] ⊢ (ps p).wk :
      (E.get η).block.paramType ls (fun p => (ps p).wk) p := fun p => by
    have h := (hps p).substitution hwk
    simpa only [Inductive.paramType_subst, Expr.subst_wk] using h
  have hty := Inductive.motiveResult_congr (is₁ := fun i => (is i).wk)
    (is₂ := fun i => (is i).wk) hmot (fun i => absurd i.isLt (by omega)) (CtxWF.varLast hΓ')
  refine WHRedS.defeq hE hΓ' ?_ hty
  unfold Inductive.motiveResult
  rw [apps_snoc, ← Expr.subst_wk]
  unfold motiveFor
  rw [Ctx.lam_subst (k := ι.nindices s + 1), Inductive.motiveTele_subst]
  refine lam_apps_whred'' _ (by omega) _ _ ?_
  unfold motiveBody
  rw [Expr.subst_subst, Expr.subst_subst]
  conv_rhs => rw [← Expr.subst_id T]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [Subst.comp, Subst.lift_last, Expr.subst, Subst.liftN_last]
    rw [dite_eq_right (by simp; omega)]
    have hk : (⟨n + 1 + ι.nindices s - (n + 1), by omega⟩ : Fin (ι.nindices s + 1)) =
        Fin.last _ := Fin.ext (by simp)
    exact (congrArg (Fin.snoc (fun i => (is i).wk) (Expr.var (Fin.last n))) hk).trans
      (Fin.snoc_last _ _)
  | cast v =>
    have hv : (Fin.castAdd (ι.nindices s) v).castSucc = Fin.castAdd (ι.nindices s + 1) v :=
      Fin.ext rfl
    simp only [Subst.comp, Subst.lift_castSucc, Expr.var_wk, Expr.subst, hv,
      Subst.liftN_castAdd, Subst.wk, Expr.var_wkN]
    rw [dite_eq_left_of_eq_true (eq_true (by simp))]
    rfl


/-- A λ over a telescope of `k` binders applied to the `k` bound variables reduces to its body. -/
theorem lam_applyBound_whred {E : Env ζ} {n k : Nat} (Δ : Ctx ζ ℓ n (n + k))
    (e : Expr ζ ℓ (n + k)) : E ⊢ (Δ.lam e).applyBound k ⤳* e := by
  rw [Expr.applyBound_eq_apps, ← subst_castAdd_eq_wkN, Ctx.lam_subst]
  refine lam_apps_whred'' _ (by omega) _ _ ?_
  rw [Expr.subst_subst]
  conv_rhs => rw [← Expr.subst_id e]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left v =>
    simp only [Subst.comp, Subst.liftN_castAdd, Expr.var_wkN, Expr.subst, Subst.id]
    rw [dite_eq_left_of_eq_true (eq_true (by simp; omega))]
    rfl
  | right i =>
    simp only [Subst.comp, Subst.liftN_var, Expr.subst, Subst.id]
    rw [dite_eq_right (by simp)]
    congr 1; ext; simp

/-- Application to the bound variables of a telescope preserves definitional equality
(the congruence form of `Ctx.pi_applyBound`). -/
theorem pi_applyBound_congr {k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {e₁ e₂ : Expr ζ ℓ n} {t : Expr ζ ℓ (n + k)} {l : Level ℓ} :
    E[Γ ++ Δ] ⊢ ok →
    E[Γ ++ Δ] ⊢ t : .sort l →
    E[Γ] ⊢ e₁ ≡ e₂ : Δ.pi t →
    E[Γ ++ Δ] ⊢ e₁.applyBound k ≡ e₂.applyBound k : t := by
  intro hΓΔ ht he
  induction Δ using Tele.addInduction generalizing l with
  | nil => exact he
  | snoc k Δ t₁ ih =>
    have .snoc (hΓΔ : E[Γ ++ Δ] ⊢ ok) ⟨v, (ht' : E[Γ ++ Δ] ⊢ t₁ : .sort v)⟩ := hΓΔ
    simpa! [Expr.inst_wkFrom_last] using
      Defeq.appDF (ht'.wk t₁) (ht.wkFrom (Γ ++ Δ) #t[t₁] t₁)
        (by simpa [Expr.wk] using (ih hΓΔ (.forallEDF ht' ht ht) he).wk t₁)
        (by simpa using CtxWF.var (Fin.last (n + k)) (hΓΔ.snoc ⟨v, ht'⟩))
        (show E[(Γ ++ Δ).snoc t₁] ⊢ (t.wkFrom (n + k)).inst (.var (Fin.last (n + k))) : .sort l by
          simpa [Expr.inst_wkFrom_last])

/-- The split term of a `splitAt` node (a split of the last variable at the result type
`Ctx.pi T Θ`, whose branches abstract the later variables) is typed. -/
theorem splitAt_split_typed (hE : EnvWF E) {n r : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {Θ : Ctx ζ ℓ (n + 1) (n + 1 + r)} {T : Expr ζ ℓ (n + 1 + r)}
    {b : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + r)}
    (hΓA : E[Γ.snoc (.ind η s ls ps is)] ⊢ ok)
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hΘ : TeleWF E (fun _ => True) (Γ.snoc (.ind η s ls ps is)) Θ)
    (hP : E[Γ.snoc (.ind η s ls ps is)] ⊢ Ctx.pi T Θ : .sort l)
    (hb : ∀ s' c, E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps ++
        Θ.substN (ctorSubst η s' c ls ps) r] ⊢ b s' c :
      T.subst ((ctorSubst η s' c ls ps).liftN r)) :
    E[Γ.snoc (.ind η s ls ps is)] ⊢ splitTerm E η s ls l ps is (Ctx.pi T Θ)
      (fun s' c => Ctx.lam (b s' c) (Θ.substN (ctorSubst η s' c ls ps) r)) : Ctx.pi T Θ := by
  have .snoc hΓ₀ _ := hΓA
  have hB := (hE.entryWF η).block
  refine splitTerm_typed hE hΓA hsort hidx hrec hps (motiveFor_typed hE hΓ₀ hidx hps hP)
    (motiveFor_beta hE hΓ₀ hsort hidx hps hP) fun s' c => ?_
  obtain rfl := hsort s'
  have hctx := ((hB.ctors s' c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
  have hσc := ctorSubst_typed (is := is) hE hΓ₀ c hidx hps
  have hctx' := (hΘ.substitution hσc).appendCtxWF hctx
  rw [Ctx.pi_subst]
  exact Ctx.lam_congr hctx' (hb s' c)

/-- **Typing.** The elaboration of a well-typed case tree is well typed. -/
theorem elab_typed (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : CaseTree ζ ℓ n}
    {T : Expr ζ ℓ n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ «elab» E ct : T := by
  induction h with
  | leaf hrhs => exact hrhs
  | conv _ hTT' ih => exact Defeq.defeqDF hTT' (ih hΓ)
  | @split n Γ ι η s ls l ps is T br hsort hidx hrec hps his hmot hT hbr ih =>
    have .snoc hΓ₀ _ := hΓ
    have hB := (hE.entryWF η).block
    exact splitTerm_typed hE hΓ hsort hidx hrec hps hmot hT fun s' c =>
      ih s' c (((hB.ctors s' c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀)
  | @splitAt n r Γ ι η s ls l u ps is Θ T br hsort hidx hrec hps hΘ hTu hP hbr ih =>
    have hΓA := ctxWF_of_append hΓ
    have .snoc hΓ₀ _ := hΓA
    have hB := (hE.entryWF η).block
    refine Ctx.pi_applyBound hΓ
      (splitAt_split_typed hE hΓA hsort hidx hrec hps hΘ hP fun s' c => ?_)
    obtain rfl := hsort s'
    have hctx := ((hB.ctors s' c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    have hσc := ctorSubst_typed (is := is) hE hΓ₀ c hidx hps
    exact ih s' c ((hΘ.substitution hσc).appendCtxWF hctx)


/-! ## Clauses -/

/-- **Clauses.** Every clause of a well-typed case tree holds definitionally: the pattern
substitution is well typed, and the elaborated term instantiated by it is definitionally equal to
the right-hand side (by the recursors' ι rules and β). -/
theorem elab_clause (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : CaseTree ζ ℓ n}
    {T : Expr ζ ℓ n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok) :
    ∀ q ∈ clauses E Γ ct,
      E[q.Δ] ⊢ q.σ ⊣ Γ ∧ E[q.Δ] ⊢ («elab» E ct).subst q.σ ≡ q.rhs : T.subst q.σ := by
  induction h with
  | @leaf n Γ rhs T hrhs =>
    intro q hq
    simp only [clauses, List.mem_singleton] at hq
    subst hq
    exact ⟨SubstWF.id hΓ, by simpa using hrhs⟩
  | conv _ hTT' ih =>
    intro q hq
    have ⟨hσ, heq⟩ := ih hΓ q hq
    exact ⟨hσ, Defeq.defeqDF (hTT'.substitution hσ) heq⟩
  | @split n Γ ι η s ls l ps is T br hsort hidx hrec hps his hmot hT hbr ih =>
    intro q hq
    have hty := elab_typed hE (Typed.split hsort hidx hrec hps his hmot hT hbr) hΓ
    have .snoc hΓ₀ _ := hΓ
    have hB := (hE.entryWF η).block
    simp only [clauses, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
    obtain ⟨c, q', hq', rfl⟩ := hq
    have hctx := ((hB.ctors s c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    have ⟨hσ', heq'⟩ := ih s c hctx q' hq'
    have hσc := ctorSubst_typed (is := is) hE hΓ₀ c hidx hps
    have hred := WHRedS.defeq hE hctx (split_whred E η s ls l ps is T br c) (hty.substitution hσc)
    refine ⟨SubstWF.comp hσc hσ', ?_⟩
    have h := (hred.substitution hσ').trans heq'
    simpa only [Expr.subst_subst] using h
  | @splitAt n r Γ ι η s ls l u ps is Θ T br hsort hidx hrec hps hΘ hTu hP hbr ih =>
    intro q hq
    have hΓA := ctxWF_of_append hΓ
    have .snoc hΓ₀ _ := hΓA
    have hB := (hE.entryWF η).block
    simp only [clauses, splitCtx_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hq
    obtain ⟨c, q', hq', rfl⟩ := hq
    have hctx := ((hB.ctors s c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    have hσc := ctorSubst_typed (is := is) hE hΓ₀ c hidx hps
    have hctx' := (hΘ.substitution hσc).appendCtxWF hctx
    have ⟨hσ', heq'⟩ := ih s c hctx' q' hq'
    have hσl := SubstWF.liftN hΘ hσc
    refine ⟨SubstWF.comp hσl hσ', ?_⟩
    have hbr' : ∀ s' c, E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps ++
        Θ.substN (ctorSubst η s' c ls ps) r] ⊢ «elab» E (br s' c) :
        T.subst ((ctorSubst η s' c ls ps).liftN r) := fun s₁ c₁ => by
      obtain rfl := hsort s₁
      have hctx₁ := ((hB.ctors s₁ c₁).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
      have hσc₁ := ctorSubst_typed (is := is) hE hΓ₀ c₁ hidx hps
      exact elab_typed hE (hbr s₁ c₁) ((hΘ.substitution hσc₁).appendCtxWF hctx₁)
    have hsplit := splitAt_split_typed hE hΓA hsort hidx hrec hps hΘ hP hbr'
    have h1 := WHRedS.defeq hE hctx (splitTerm_whred E η s ls l ps is _ _ c)
      (hsplit.substitution hσc)
    rw [Ctx.pi_subst] at h1
    have hTσ := hTu.substitution hσl
    have h2 := pi_applyBound_congr hctx' hTσ h1
    have h3 := WHRedS.defeq hE hctx' (lam_applyBound_whred _ _) (h2.symm.trans h2)
    have h4 := h2.trans h3
    rw [← Expr.applyBound_subst] at h4
    have h := (h4.substitution hσ').trans heq'
    simpa only [Expr.subst_subst, «elab»] using h


/-! ## Uniqueness -/

/-- Two terms that satisfy all clauses agree, definitionally, on every clause instance. -/
theorem elab_unique_clauses (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : CaseTree ζ ℓ n}
    {T g : Expr ζ ℓ n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ clauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ) :
    ∀ q ∈ clauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ («elab» E ct).subst q.σ : T.subst q.σ :=
  fun q hq => (hcl q hq).trans (elab_clause hE h hΓ q hq).2.symm

/-- Exhaustiveness of a list of clauses in a set-theoretic interpretation: every valuation of the
context is the denotation of the patterns of some clause at a valuation of its pattern
variables. For the clauses of a case tree this is the statement that the denotation of an inductive
type without indices consists of constructor values; it is a property of the interpretation `ε`,
which `SemDeclRules` does not provide, and enters `elab_unique_sem` as a hypothesis. -/
def SemCover (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) {n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (cls : List (Clause ζ ℓ n)) : Prop :=
  ∀ γ : Fin n → ZFSet, ε[ν] ⊨ γ : Γ →
    ∃ q ∈ cls, ∃ δ : Fin q.m → ZFSet, ε[ν] ⊨ δ : q.Δ ∧ γ = fun v => ε[ν; δ]⟦q.σ v⟧

/-- **Uniqueness, in the set model.** A term that satisfies all clauses of a well-typed case tree
denotes, at every valuation of the context, the same set as the elaborated term, provided the
clauses are exhaustive in the interpretation (`SemCover`). -/
theorem elab_unique_sem {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
    (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν)
    (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : CaseTree ζ ℓ n}
    {T g : Expr ζ ℓ n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ clauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ)
    (hcover : SemCover ε ν Γ (clauses E Γ ct)) :
    ∀ γ : Fin n → ZFSet, ε[ν] ⊨ γ : Γ → ε[ν; γ]⟦g⟧ = ε[ν; γ]⟦«elab» E ct⟧ := by
  intro γ hγ
  obtain ⟨q, hq, δ, hδ, rfl⟩ := hcover γ hγ
  have h := (soundness hdecl hrule hE (elab_unique_clauses hE h hΓ hcl q hq) δ hδ).eq
  simpa only [Expr.denote_subst] using h


/-- The typing rule of a split with the motive computed from the result type: its premises are the
typing of the result type over the context extended by the split variable and the typing of the
branches. -/
theorem Typed.split' (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l)
    (hbr : ∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps) (br s' c)
      (T.subst (ctorSubst η s' c ls ps))) :
    Typed E (Γ.snoc (.ind η s ls ps is)) (.split η s ls l ps is T br) T :=
  .split hsort hidx hrec hps (fun i => absurd i.isLt (by omega))
    (motiveFor_typed hE hΓ hidx hps hT) (motiveFor_beta hE hΓ hsort hidx hps hT) hbr

end CaseTrees
