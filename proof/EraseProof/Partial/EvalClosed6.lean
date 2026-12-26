import EraseProof.Partial.LogRelC6

/-!
# Iterated instantiation of an application

`instL_app`: iterated instantiation of an application instantiates the function and the argument.

Counterpart: none.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- **Closed substitution of as many closed terms as binders closes a term.** -/
theorem closedn_substl : ∀ (ts : List LBTerm) (t : LBTerm), (∀ u ∈ ts, closedn 0 u = true) →
    closedn ts.length t = true → closedn 0 (substl ts t) = true
  | [], _, _, h => h
  | u :: ts, t, hts, h => by
    show closedn 0 (substl ts (csubst u 0 t)) = true
    refine closedn_substl ts _ (fun v hv => hts v (List.mem_cons_of_mem _ hv)) ?_
    exact TargetLift.closedn_csubst (hts u List.mem_cons_self) t ts.length 0
      (by simpa using h) (Nat.zero_le _)

/-- A fixpoint body is closed below the bound of its block. -/
theorem closedn_fixBody {k : Nat} : ∀ {defs : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    closednD k defs = true → defs[i]? = some d → closedn k d.body = true
  | [], _, _, _, h => by cases h
  | ⟨nm, b, r⟩ :: ds, 0, d, hc, h => by
    simp only [closednD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hc.1
  | ⟨nm, b, r⟩ :: ds, i + 1, d, hc, h => by
    simp only [closednD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact closedn_fixBody hc.2 h

/-- **The unfolding of a closed fixpoint is closed** (MetaRocq's `closed_cunfold_fix`). -/
theorem cunfoldFix_closed {mfix : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hc : closedn 0 (.fix mfix idx) = true) (h : cunfoldFix mfix idx = some (n, fn)) :
    closedn 0 fn = true := by
  unfold cunfoldFix at h
  cases hd : mfix[idx]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [closedn, Nat.zero_add] at hc
    apply closedn_substl
    · intro u hu
      simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at hu
      obtain ⟨i, -, rfl⟩ := hu
      simpa [closedn] using hc
    · simp only [fixSubst, List.length_map, List.length_reverse, List.length_range]
      exact closedn_fixBody hc hd

/-- **λ□ evaluation keeps terms closed** in an environment with closed bodies (MetaRocq's
`eval_closed`). -/
theorem LBEval.closed0 {L : GlobalDeclarations} (hL : LenvClosed L) {t v : LBTerm}
    (h : LBEval defaultFlags L t v) : closedn 0 t = true → closedn 0 v = true := by
  induction h using LBEval.ind with
  | box _ _ _ _ => intro _; rfl
  | beta _ _ _ ihf iha ihb =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht
    have hf := ihf ht.1
    simp only [closedn] at hf
    exact ihb (TargetLift.closedn_csubst (iha ht.2) _ 0 0 hf (Nat.le_refl _))
  | zeta _ _ ih1 ih2 =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht
    exact ih2 (TargetLift.closedn_csubst (ih1 ht.1) _ 0 0 ht.2 (Nat.le_refl _))
  | iota _ _ _ h₄ _ h₆ _ ihd ihr =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht
    have hd := AbsFV.closedn_mkApps.1 (ihd ht.1)
    apply ihr
    unfold iotaRed
    apply closedn_substl
    · intro u hu
      exact hd.2 u (List.mem_of_mem_drop (List.mem_reverse.1 hu))
    · rw [List.length_reverse, h₆]
      simpa using AbsFV.closednB_get ht.2 h₄
  | iotaBlock h₁ => cases h₁
  | iotaSing _ _ _ h₄ _ _ ihr =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht
    subst h₄
    apply ihr
    apply closedn_substl
    · intro u hu
      rw [List.eq_of_mem_replicate hu]
      rfl
    · rw [List.length_replicate]
      simpa using AbsFV.closednB_get (i := 0) ht.2 rfl
  | fix _ _ _ h₄ _ ihf iha ihr =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht
    have hf := AbsFV.closedn_mkApps.1 (ihf ht.1)
    apply ihr
    simp only [closedn, Bool.and_eq_true]
    exact ⟨AbsFV.closedn_mkApps.2 ⟨cunfoldFix_closed hf.1 h₄, hf.2⟩, iha ht.2⟩
  | fixValue _ _ _ _ _ ihf iha =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht ⊢
    exact ⟨ihf ht.1, iha ht.2⟩
  | fix' h₁ => cases h₁
  | delta h₁ h₂ _ ih => intro _; exact ih (hL _ _ _ h₁ h₂).1
  | proj _ _ _ _ h₅ _ ihd iha =>
    intro ht
    simp only [closedn] at ht
    have hd := AbsFV.closedn_mkApps.1 (ihd ht)
    exact iha (hd.2 _ (List.mem_of_getElem? h₅))
  | projBlock h₁ => cases h₁
  | projProp _ _ _ _ => intro _; rfl
  | construct _ _ _ _ _ ihf iha =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht ⊢
    exact ⟨ihf ht.1, iha ht.2⟩
  | constructBlock h₁ => cases h₁
  | appCong _ _ _ ihf iha =>
    intro ht
    simp only [closedn, Bool.and_eq_true] at ht ⊢
    exact ⟨ihf ht.1, iha ht.2⟩
  | prim => intro _; rfl
  | atom _ => exact id

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}
  {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- **The β case with the λ□ closedness from the environment and the erasure's scope**:
`fundC6_beta` with `hlbc` discharged by `LBEval.closed0` from `LenvClosed L` (the eraser keeps it,
`StateOK.closed`) and the bound `closedn γb.length ab` (decidable). -/
theorem fundC6_beta' (hE : EnvWF E) (hL : LenvClosed L)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hne : ∀ (h' A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
      TrM E B lps .nil [] (instL γs f) h' → E[.nil] ⊢ h' : .forallE A Bd →
      ¬ ErasedTy E lps (.forallE A Bd))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOf6 Rule σ C x₀ x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hγb : ∀ u ∈ γb, closedn 0 u = true) (hab : closedn γb.length ab = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC6 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb :=
  fundC6_beta hE hf ha hns hne hlen hlink hclv
    (fun _ hev => LBEval.closed0 hL hev (closedn_substl γb ab hγb hab)) ht hty h1 h2 h3 hk

/-- **The `letE` case with the λ□ closedness from the environment and the erasure's scope**:
`fundC6_letE` with `hlbcL` discharged by `LBEval.closed0` from `LenvClosed L` and the bound
`closedn Δ.length v'` (decidable). -/
theorem fundC6_letE' (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTyped6 E B lps Γ Δ γs →
      EnvTyped6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundC6 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundC6 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundC6_letE henv hE hhc hextL hclvL
    (fun γb _ hlen hγb hev => LBEval.closed0 hL hev (closedn_substl γb v' hγb (hlen ▸ hv'c)))
    ihv ihb

/-- **The β case with every closedness hypothesis discharged** (`fundC6_beta'` with `hclv` from
`srcEvalD_lbnd`): relative to the closedness of the declarations the semantics unfolds, of the
η-expansions and of the rule instances (`hrule`, `hunf`, `hpre`, `heta`), and the closed values of
the substitution (`hγc`, as `EnvRelC6` provides them). -/
theorem fundC6_betaC (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hne : ∀ (h' A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
      TrM E B lps .nil [] (instL γs f) h' → E[.nil] ⊢ h' : .forallE A Bd →
      ¬ ErasedTy E lps (.forallE A Bd))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOf6 Rule σ C x₀ x)
    (hγc : ∀ y ∈ γ, ClosedE6 y)
    (hγb : ∀ u ∈ γb, closedn 0 u = true) (hab : closedn γb.length ab = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC6 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have hγa : LBnd 0 (instL γ a) := by
    have h0 : LBnd 0 (instL γs a) := by
      have := trM_lbnd ht
      simp only [List.countP_nil, LBnd] at this
      exact this.2
    have h1' := lbnd_of_instL γs a h0
    rw [hlen] at h1'
    exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
  exact fundC6_beta' hE hL hf ha hns hne hlen hlink
    (fun _ hv => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hv hγa)) hγb hab ht hty h1 h2 h3 hk

/-- **The `letE` case with every closedness hypothesis discharged** (`fundC6_letE'` with
`hclvL` from `srcEvalD_lbnd`): relative to `hextL` and the closedness of the declarations the
semantics unfolds, of the η-expansions and of the rule instances. -/
theorem fundC6_letEC (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTyped6 E B lps Γ Δ γs →
      EnvTyped6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundC6 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundC6 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundC6_letE' henv hE hL hhc hextL
    (fun _ _ h0 hy => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hy h0)) hv'c ihv ihb

theorem instL_app : ∀ (γ : List Lean.Expr) (f a : Lean.Expr),
    instL γ (.app f a) = .app (instL γ f) (instL γ a)
  | [], _, _ => rfl
  | x :: γ, f, a => instL_app γ (f.instantiate1' x) (a.instantiate1' x)

theorem substl_app : ∀ (ts : List LBTerm) (u w : LBTerm),
    substl ts (.app u w) = .app (substl ts u) (substl ts w)
  | [], _, _ => rfl
  | t :: ts, u, w => substl_app ts (csubst t 0 u) (csubst t 0 w)

/-- **The application case in the form of the motive** (CertiRocq's `preord_exp_app_compat`):
from the motive for the function and the argument, the motive for the application, its β runs by
`fundC6_betaC`; relative to `hother`, the motive's conclusion for the runs that are not β runs
(`appCong`, the spine rules and the head rule), and to the β case's hypotheses for every typed
static substitution (`hns`, `hne`), with the λ□ argument's scope bound (`hab`). -/
theorem fundC6_app (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : FundC6 E B lps Rule σ C L Γ Δ f fb) (ha : FundC6 E B lps Rule σ C L Γ Δ a ab)
    (hns : ∀ γs, EnvTyped6 E B lps Γ Δ γs → ¬ SpecialHead B (instL γs f))
    (hne : ∀ (γs : List Lean.Expr) (h' A : Metalean.Expr ζ lps.length 0)
      (Bd : Metalean.Expr ζ lps.length 1), EnvTyped6 E B lps Γ Δ γs →
      TrM E B lps .nil [] (instL γs f) h' → E[.nil] ⊢ h' : .forallE A Bd →
      ¬ ErasedTy E lps (.forallE A Bd))
    (hab : closedn Δ.length ab = true)
    (hother : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTyped6 E B lps Γ Δ γs → EnvRelC6 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb) :
    FundC6 E B lps Rule σ C L Γ Δ (.app f a) (.app fb ab) := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_app] at ht hv
  rw [substl_app]
  by_cases hβ : ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v
  · obtain ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ := hβ
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hγc : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
    have hγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOf6 Rule σ C x₀ x := fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe i x₀ x xb hx₀ hx hxb).1
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    exact fundC6_betaC hE hL hrule hunf hpre heta
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hf k γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        ha k γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (hns γs hT) (fun h' A Bd => hne γs h' A Bd hT) hl1 hlink hγc hγb hab' ht hty h1 h2 h3 hc
  · exact hother k γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ

end

end EraseProof.Partial
