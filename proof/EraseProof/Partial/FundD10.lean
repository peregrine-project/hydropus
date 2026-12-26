import EraseProof.Partial.FundC10

/-!
# Recursive definitions at the previous step bound (`FundD10Open`)

The case `deltaRec` is a run that unfolds a recursive definition applied at the arity of its
pre-definition. Below that arity the spine has no run, so the induction hypothesis for the
function gives nothing. In the outer induction on the step bound the fundamental lemma at the
previous bound is available, and a `deltaRec` run of cost `c ≤ K + 1` has the runs of its arguments
and of its body below `K + 1`. The fundamental lemma there needs the erased dependencies of
the erasures it is applied to. Here:

* `AppDeltaRecExD10`, `AppDeltaRecD10`, `AppSpineD10`, `AppOtherD10`, `AppSpecialD10`: the
  cases of an application with the erased dependencies of the λ□ application as a premise, and the lemmas
  that build them (`appDeltaRecD10_of_Ex`, `appSpineD10_of`, `appOtherD10_of_spine`,
  `appSpecialD10_of`);
* `FundD10Open`: `FundC10Open` with the field `deltaRec : AppDeltaRecExD10`;
  `fundamentalD10`: the assembly by induction on the erasure (that of `fundamentalC8`, the
  application case passing the dependencies);
* `DeltaRecStep10 K`: the `deltaRec` case at bound `K + 1` from the fundamental lemma at bound `K`
  (an open step, named hypothesis); `appDeltaRecExD10_zero`: at bound `0` it holds (every run
  costs at least one step); `fundD10Open_of_step10`: the outer induction, `FundD10Open` at every
  bound from the other fields, the global environment's erasures (`hglobE`) and
  `DeltaRecStep10` at every bound.

The pieces for `DeltaRecStep10` are in other modules (`erases_spine_inv10`,
`erases_constRecPre_inv10`, `srcEvalDC_app_deltaRec_inv10`, `constFix_unfold10`, `FixEval10.lean`).

Counterpart: MetaRocq's `erases_correct` (`eval_fix` case, by induction on the evaluation);
CertiRocq's `preord_exp` (step-indexed, fixpoints by induction on the index).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations) (K : Nat)

/-- The runs of an application, at a head that is no special spine, by a rule other than β and the
congruence rule: they are simulated when the dependencies of the application are erased. -/
def AppOtherD10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true →
    ErasesDeps E B σ L (.app fb ab) → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- `AppOtherD10` at the runs that are not instances of the head rule. -/
def AppSpineD10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true →
    ErasesDeps E B σ L (.app fb ab) → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      (∃ (c' : Name) (us : List Level) (as : List Lean.Expr),
        Lean.Expr.app (instL γ f) (instL γ a) = mkAppN (.const c' us) as.toArray ∧
        ((specialArity σ c').isSome ∨
          ∃ ci pre, findDecl σ.decls c' = some ci ∧ σ.recPre? ci = some pre)) →
      (¬ ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
        Rule (.app (instL γ f) (instL γ a)) v prems ∧
        (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ c = (prems.map cs1).sum + 1) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- The runs of an application whose head is a δ-recursive constant, at a head that is no special
spine, with the application's dependencies as a premise. -/
def AppDeltaRecD10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm} {c' : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr}, f.getAppFn = .const c' us → findDecl σ.decls c' = some ci →
    σ.recPre? ci = some pre → specialArity σ c' = none →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true →
    ErasesDeps E B σ L (.app fb ab) → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      (¬ ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
        Rule (.app (instL γ f) (instL γ a)) v prems ∧
        (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ c = (prems.map cs1).sum + 1) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- **The `deltaRec` case with the application's dependencies**: the runs of a δ-recursive constant
applied at exactly its pre-definition's arity, with the erased dependencies of the application as a premise.
An open step (named hypothesis). -/
def AppDeltaRecExD10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm} {c' : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr}, f.getAppFn = .const c' us → findDecl σ.decls c' = some ci →
    σ.recPre? ci = some pre → specialArity σ c' = none →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true →
    ErasesDeps E B σ L (.app fb ab) → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      (∃ (as : List Lean.Expr), Lean.Expr.app (instL γ f) (instL γ a) =
        mkAppN (.const c' us) as.toArray ∧ as.length = lamArity pre) →
      (¬ ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
        Rule (.app (instL γ f) (instL γ a)) v prems ∧
        (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ c = (prems.map cs1).sum + 1) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- `AppSpecialC10` with the application's dependencies as a premise. -/
def AppSpecialD10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
  {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
  Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
  FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true →
  ErasesDeps E B σ L (.app fb ab) → E[Γ] ⊢ ok →
  ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
    (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀') →
    ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **`AppDeltaRecD10` from its case at the `deltaRec` runs.** -/
theorem appDeltaRecD10_of_Ex (hX : AppDeltaRecExD10 E B lps Rule σ C L K) :
    AppDeltaRecD10 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab c' us ci pre hfc hci hpre hna hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR
    t₀ T₀ ht hty v c hc hv hnβ hncg hrule
  rcases srcEvalDC_app_nonspecial_inv9 (instL_getAppFn_of_const9 γ hfc) hna hv with
    h | h | h | ⟨as, ci', pre', heq, hci', hrp', hlen, -⟩
  · exact absurd h hnβ
  · exact absurd h hncg
  · exact absurd h hrule
  · rw [hci] at hci'
    cases hci'
    rw [hpre] at hrp'
    cases hrp'
    exact hX hfc hci hpre hna hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ
      hncg ⟨as, heq, hlen⟩ hrule

/-- **`AppSpineD10` from the bound-variable case and `AppDeltaRecD10`**. -/
theorem appSpineD10_of (hB : AppSpineBVarC9 E B lps Rule σ C L K)
    (hD : AppDeltaRecD10 E B lps Rule σ C L K) : AppSpineD10 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
    hspine hrule
  obtain ⟨c', us, as, heq, harity⟩ := hspine
  have hfn : (instL γ f).getAppFn = .const c' us := by
    have := congrArg Lean.Expr.getAppFn heq
    simpa [Lean.Expr.getAppFn, SrcDefeq.getAppFn_mkAppN_const] using this
  rcases instL_getAppFn_const9 γ hfn with hc' | hbv
  · rcases harity with har | ⟨ci, pre, hci, hpre⟩
    · exact absurd (specialSpine_of_arity9 hc' har) hsp
    · have hna : specialArity σ c' = none := by
        cases h : specialArity σ c' with
        | none => rfl
        | some _ => exact absurd (specialSpine_of_arity9 hc' (by simp [h])) hsp
      exact hD hc' hci hpre hna hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv
        hnβ hncg hrule
  · exact hB hbv hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
      ⟨c', us, as, heq, harity⟩ hrule

/-- **`AppOtherD10` from the head rule's case and `AppSpineD10`**. -/
theorem appOtherD10_of_spine (hH : HeadSimC7 E B lps Rule σ C L)
    (hS : AppSpineD10 E B lps Rule σ C L K) : AppOtherD10 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
  by_cases hrule : ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app (instL γ f) (instL γ a)) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ c = (prems.map cs1).sum + 1
  · obtain ⟨prems, cs1, hr, hp, rfl⟩ := hrule
    have := hH (Erases.app hsp hf ha) k γs γ γb hT hR t₀ T₀ (by rw [instL_app]; exact ht) hty v
      prems cs1 (by rw [instL_app]; exact hr) hp hc
    rw [substl_app] at this
    exact this
  · rcases srcEvalDC_app_inv7 hv with h | h | h | h
    · exact absurd h hnβ
    · exact absurd h hncg
    · exact absurd h hrule
    · exact hS hsp hf ha hFf hFa hcl hd hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg h hrule

/-- **`AppSpecialD10` from `EtaSatConv10` and `AppOtherD10`** (`appSpecial_of10` with the
dependencies). -/
theorem appSpecialD10_of (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hη : EtaSatConv10 E B lps) (hother : AppOtherD10 E B lps Rule σ C L K) :
    AppSpecialD10 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hclfa hd hΓ k hkK γs γ γb hT hR t₀ T₀ ht hty hnot v c hc hv
  obtain ⟨h', a₀', hh, ha', hty'⟩ := hη _ _ t₀ T₀ ht hty hnot
  have hab : closedn Δ.length ab = true := by
    simp only [closedn, Bool.and_eq_true] at hclfa
    exact hclfa.2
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
        StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    have hγa : LBnd 0 (instL γ a) := by
      have h0 : LBnd 0 (instL γs a) := by
        have := trM_lbnd ht
        simp only [List.countP_nil, LBnd] at this
        exact this.2
      have h1' := lbnd_of_instL γs a h0
      rw [hl1] at h1'
      exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
    exact fundC7_betaE10 hE
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hFf k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hFa k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      hl1 hlink (fun _ hv => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hv hγa))
      (fun _ hev => LBEval.closed0 hL hev (closedn_substl γb ab hγb hab')) hh ha' hty' h1 h2 h3 hc
  · by_cases hcg : ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a'
    · obtain ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ := hcg
      exact fundC7_appCongE10 hE
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => hFf k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => hFa k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        hh ha' hty' h1 hnb h2 hc
    · exact hother hsp hf ha hFf hFa hclfa hd hΓ k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ hcg

end

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The open cases of the fundamental lemma with the `deltaRec` case at the dependencies**
(`FundC10Open` with `deltaRec : AppDeltaRecExD10`). -/
structure FundD10Open (K : Nat)
    (Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
    Nat → Lean.Expr → List BinderName × LBTerm → Prop) : Prop where
  /-- The values of runs are fixed points. -/
  hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x
  /-- The rule's conclusions are constant spines. -/
  hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us
  hL : LenvClosed L
  hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
    (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v)
  hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body
  hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre
  heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e'
  /-- The level of the inductive bound to `Nat` is not zero. -/
  hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
    (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
      Metalean.Level.zero
  /-- The global environment's simulation (the outer induction on the global environment). -/
  hglob : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
    σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
    (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        ∀ k, k < K → SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb
  /-- The head rule's own case (`HeadSimC7`). -/
  hheadS : HeadSimC7 E B lps Rule σ C L
  /-- The typed image of an application whose head saturates under the static substitution is
  typed as the application of the images (`EtaSatConv10`; it gives the field `appSpecial`,
  `appSpecial_of10`). -/
  hη : EtaSatConv10 E B lps
  /-- The head rule's results have `ValHead9` when its premises' results have it. -/
  hRV : RuleValHead9 σ Rule
  /-- The runs by `deltaRec` of a δ-recursive constant applied at exactly its pre-definition's
  arity, with the application's dependencies. -/
  deltaRec : AppDeltaRecExD10 E B lps Rule σ C L K
  /-- The `cases` rule. -/
  cases : ∀ {c : Name} {iv : InductiveVal} {us : List Level} {iid : InductiveId} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {maj : Lean.Expr}
    {maj' : LBTerm} {pre alts extra : List Lean.Expr} {brs : List (List BinderName × LBTerm)}
    {extra' : List LBTerm} (_ : σ.casesOn? c = some iv) (_ : ¬ CasesReduced iv us)
    (_ : EraseProof.Subsingleton E B iv.name) (_ : IndIdOf σ iv.name = some iid)
    (_ : pre.length = casesMajor iv) (_ : alts.length = iv.ctors.length)
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : brs.length = alts.length)
    (_ : ∀ (i : Nat) (cn : Name), iv.ctors[i]? = some cn → (ctorFields σ cn).isSome = true)
    (_ : ∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br)
    (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a'),
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (cn : Name) (alt : Lean.Expr) (br : List BinderName × LBTerm) (k : Nat),
      iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → Alt Γ Δ k alt br) →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
      (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- The `casesReduced` rule. -/
  casesReduced : ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {alt : Lean.Expr}
    {alt' : LBTerm} {us : List Level} {maj : Lean.Expr} {pre extra : List Lean.Expr}
    {extra' : List LBTerm} (_ : σ.casesOn? c = some iv) (_ : FieldsErasable E B iv.name)
    (_ : iv.ctors = [cn]) (_ : findDecl σ.decls cn = some (.ctorInfo cv))
    (_ : (indexFields cv.numParams cv.type).all (·.isNone) = true)
    (_ : pre.length = casesMajor iv) (_ : Erases E B lps σ Γ Δ alt alt')
    (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      Erases E B lps σ Γ Δ a a'),
    FundC8S E B lps Rule σ C L K Γ Δ alt alt' →
    (∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), extra[i]? = some a → extra'[i]? = some a' →
      FundC8S E B lps Rule σ C L K Γ Δ a a') →
    FundC8S E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
      (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- The `proj` rule at a structure that is not in `Prop`. -/
  proj : ∀ {S : Name} {iid : InductiveId} {iv : InductiveVal} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {e : Lean.Expr}
    {e' : LBTerm} {i : Nat} (_ : EraseProof.Subsingleton E B S) (_ : IndIdOf σ S = some iid)
    (_ : findDecl σ.decls S = some (.inductInfo iv))
    (_ : PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true)
    (_ : Erases E B lps σ Γ Δ e e') (_ : ¬ PropInductive E B S),
    FundC8S E B lps Rule σ C L K Γ Δ e e' →
    FundC8S E B lps Rule σ C L K Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- The `quotLift` rule at the arity, at a static instance whose quotient argument has an erased
  type (a quotient of a proposition). -/
  quotLiftProp : ∀ {c : Name} {qv : QuotVal} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x}
    {Δ : MLCtx ζ lps.length x} {f : Lean.Expr} {f' : LBTerm} {q : Lean.Expr} {q' : LBTerm}
    {us : List Level} {α r β h : Lean.Expr}
    (_ : findDecl σ.decls c = some (.quotInfo qv)) (_ : qv.kind = .lift)
    (_ : Erases E B lps σ Γ Δ f f') (_ : Erases E B lps σ Γ Δ q q'),
    FundC8S E B lps Rule σ C L K Γ Δ f f' → FundC8S E B lps Rule σ C L K Γ Δ q q' →
    closedn Δ.length (mkApps f' [q']) = true → ErasesDeps E B σ L (mkApps f' [q']) →
    E[Γ] ⊢ ok → ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      (∃ (q₀ : Metalean.Expr ζ lps.length 0) (θ : Metalean.Head ζ .quot)
        (u : Metalean.Level lps.length) (α₁ r₁ : Metalean.Expr ζ lps.length 0),
        TrM E B lps .nil [] (instL γs q) q₀ ∧ E[.nil] ⊢ q₀ : .quot θ u α₁ r₁ ∧
          ErasedTy E lps (.quot θ u α₁ r₁)) →
      ∀ v m, m ≤ k →
      SrcEvalDC Rule σ C m (instL γ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) v →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps f' [q'])) vb ∧
        ValRelC7 E B lps Rule σ C L (k - m) T₀ v vb
  /-- The `recLet` rule. -/
  recLet : ∀ {c : Name} {rv : RecursorVal} {us : List Level} {minors : List RecMinor}
    {F : LBTerm} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {maj : Lean.Expr} {maj' : LBTerm} {ps ms mins is extra : List Lean.Expr}
    {mins' is' extra' : List LBTerm} (_ : findDecl σ.decls c = some (.recInfo rv))
    (_ : RecFixOf E B σ rv us minors F) (_ : ps.length = rv.numParams)
    (_ : ms.length = rv.numMotives) (_ : mins.length = rv.numMinors)
    (_ : is.length = rv.numIndices) (_ : mins.length = mins'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 →
      mins'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x')
    (_ : is.length = is'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 →
      extra'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x'),
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → mins'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- The `recFix` rule. -/
  recFix : ∀ {c : Name} {rv : RecursorVal} {us : List Level} {minors : List RecMinor}
    {F : LBTerm} {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {maj : Lean.Expr} {maj' : LBTerm} {ps ms mins is extra : List Lean.Expr}
    {ws is' extra' : List LBTerm} (_ : findDecl σ.decls c = some (.recInfo rv))
    (_ : RecFixOf E B σ rv us minors F) (_ : ps.length = rv.numParams)
    (_ : ms.length = rv.numMotives) (_ : mins.length = rv.numMinors)
    (_ : is.length = rv.numIndices) (_ : mins.length = ws.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → ws[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : ∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w)
    (_ : is.length = is'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      Erases E B lps σ Γ Δ x_1 x')
    (_ : Erases E B lps σ Γ Δ maj maj') (_ : extra.length = extra'.length)
    (_ : ∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 →
      extra'[i]? = some x' → Erases E B lps σ Γ Δ x_1 x'),
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), mins[i]? = some x_1 → ws[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), is[i]? = some x_1 → is'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ maj maj' →
    (∀ (i : Nat) (x_1 : Lean.Expr) (x' : LBTerm), extra[i]? = some x_1 → extra'[i]? = some x' →
      FundC8S E B lps Rule σ C L K Γ Δ x_1 x') →
    FundC8S E B lps Rule σ C L K Γ Δ
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
      (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- The `done` rule of the alternatives. -/
  altDone : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {t : LBTerm} (_ : Erases E B lps σ Γ Δ e t),
    FundC8S E B lps Rule σ C L K Γ Δ e t → Alt Γ Δ 0 e ([], t)
  /-- The `lam` rule of the alternatives. -/
  altLam : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {A : Lean.Expr} {A' : Metalean.Expr ζ lps.length x} {k : Nat} {b : Lean.Expr}
    {ns : List BinderName} {t : LBTerm} {x_1 : Name} {bi : BinderInfo}
    (_ : TrM E B lps Γ Δ A A') (_ : E[Γ] ⊢ A' typ)
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
    Alt Γ Δ (k + 1) (.lam x_1 A b bi) (binderNameOf x_1 :: ns, t)
  /-- The `intro` rule of the alternatives. -/
  altIntro : ∀ {x : Nat} {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x}
    {e : Lean.Expr} {e' A' : Metalean.Expr ζ lps.length x}
    {B'' : Metalean.Expr ζ lps.length (x + 1)} {k : Nat} {ns : List BinderName} {t : LBTerm}
    {nm : BinderName} (_ : TrM E B lps Γ Δ e e') (_ : E[Γ] ⊢ e' : .forallE A' B'')
    (_ : ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k
      (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t)),
    Alt (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns, t) →
    Alt Γ Δ (k + 1) e (nm :: ns, t)


/-- **The `deltaRec` case at bound `K + 1` from the fundamental lemma at bound `K`.** An open step
(named hypothesis). -/
def DeltaRecStep10 (K : Nat) : Prop :=
  (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm}, Erases E B lps σ Γ Δ e tb → FundC8S E B lps Rule σ C L K Γ Δ e tb) →
  AppDeltaRecExD10 E B lps Rule σ C L (K + 1)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The fundamental lemma over `FundD10Open`** (`fundamentalC8` with the fields `constFix`,
`appOther`, `appSpecial` derived, the `deltaRec` case with the application's dependencies).
Counterpart: MetaRocq's `erases_correct` with `erases_deps`; CertiRocq's fundamental theorem of
`preord_exp`. -/
theorem fundamentalD10 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundD10Open E B lps Rule σ C L K Alt)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (he : Erases E B lps σ Γ Δ e tb) : FundC8S E B lps Rule σ C L K Γ Δ e tb := by
  refine Erases.rec (motive_1 := fun Γ Δ e tb _ => FundC8S E B lps Rule σ C L K Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => Alt Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro he
  case bvar => intro _ _ _ _ _ _ _; exact fundC7_bvar hE h.hval
  case fvar => intro _ _ _ _ _ _ _; exact fundC7_fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAty _ ih hcl hd hΓ
    cases hd with
    | lambda hb =>
    exact fundC7_lamT henv hE h.hhc hA hAty
      (ih (by simpa [closedn, MLCtx.pushLam] using hcl) hb (.snoc hΓ hAty))
  case letE =>
    rintro _ _ _ _ _ _ _ _ _ _ _ hv ⟨Tv, hvT⟩ _ _ ihv ihb hcl hd hΓ
    simp only [closedn, Bool.and_eq_true] at hcl
    cases hd with
    | letIn hdv hdb =>
    exact fundC7_letET henv hE h.hL h.hhc h.hrule h.hunf h.hpre h.heta hv hvT hcl.1
      (ihv hcl.1 hdv hΓ) (ihb (by simpa using hcl.2) hdb hΓ)
  case app =>
    intro _ _ _ _ _ _ _ hsp hf ha ihf iha hcl hd hΓ
    have hd0 := hd
    cases hd with
    | app hdf hda =>
    have hcl' := hcl
    simp only [closedn, Bool.and_eq_true] at hcl'
    have hO : AppOtherD10 E B lps Rule σ C L K := appOtherD10_of_spine h.hheadS
      (appSpineD10_of (appSpineBVarC9_of_valHead9 h.hRV) (appDeltaRecD10_of_Ex h.deltaRec))
    exact fundC7_appG hE h.hL h.hrule h.hunf h.hpre h.heta (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ)
      (appSpecialD10_of hE h.hL h.hrule h.hunf h.hpre h.heta h.hη hO hsp hf ha
        (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ) hcl hd0 hΓ) hcl'.2
      (hO hsp hf ha (ihf hcl'.1 hdf hΓ) (iha hcl'.2 hda hΓ) hcl hd0 hΓ)
  case const =>
    intro c _ _ _ us ha hsa hnr _ hd _
    exact fundC7_const henv hE hsub (fun ci body hu => h.hglob c ci body us hu hd)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.const ha hsa hnr) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      ha hsa
  case fixVar => intro _ _ _ _ _ _ _ _ _ hfix _ _ _; exact fundC7_fixVar hfix
  case constFix => exact constFix_of10 h.hheadS
  case ctor =>
    intro c cv iid _ _ _ us as as' hc hnp hid hle hlen hes ih hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := (erasesDeps_mkApps8 hd).2
    exact fundC7_ctor henv hE hsub hc hnp hid hle hlen
      (ctorL_of_deps8 henv hsub hbinj hc hid (erasesDeps_mkApps8 hd).1)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.ctor hc hnp hid hle hlen hes) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk)
      (fun i a a' ha ha' => ih i a a' ha ha' (hcl'.2 a' (List.mem_of_getElem? ha'))
        (hd' a' (List.mem_of_getElem? ha')) hΓ)
  case cases => exact h.cases
  case casesReduced => exact h.casesReduced
  case eta =>
    intro c us e' _ _ _ t as heta her ih hcl hd hΓ
    exact fundC7_eta henv hE hsub heta (fun ci hci => hTcl_of_progEnv7 henv hE hsub c us ci hci)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk =>
        h.hheadS (Erases.eta heta her) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk)
      (ih hcl hd hΓ)
  case proj =>
    intro S iid iv _ _ _ e e' i hss hid hfd hdisj he ih hcl hd hΓ
    by_cases hP : PropInductive E B S
    · have hIP := indP_of_deps8 hbinj hid hfd hP hd
      cases hd with
      | proj _ _ hde =>
      exact fundC7_projP hE h.hhc hP hIP
        (ih (by simpa [closedn] using hcl) hde hΓ)
    · exact h.proj hss hid hfd hdisj he hP ih hcl hd hΓ
  case litZero =>
    intro iid _ _ _ hiid _ hd hΓ
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := natL_of_deps8 henv hsub hbinj hNB hiid hd
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litZero hiid)
  case litSucc =>
    intro iid _ _ _ _ _ hiid hk _ _ hd hΓ
    cases hd with
    | app hdc _ =>
    obtain ⟨hL0, _, _, _, hL1, hpos⟩ := natL_of_deps8 henv hsub hbinj hNB hiid hdc
    exact fundC7_litN hE h.hhc h.hlev hΓ hiid hL0 hL1 hpos (.litSucc hiid hk)
  case quotMk =>
    intro c qv _ _ _ a a' us α r extra extra' hc hk ha hlex hext iha _ hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := erasesDeps_mkApps8 hd
    exact fundC7_quotMk henv hE hsub h.hL h.hrule h.hunf h.hpre h.heta hc hk hlex hcl'.1
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk' =>
        h.hheadS (Erases.quotMk hc hk ha hlex hext) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr
          hp hk')
      (iha hcl'.1 hd'.1 hΓ)
  case quotLift =>
    intro c qv _ Γ Δ f f' q q' us α r β hh extra extra' hc hk hf hq hlex hext ihf ihq ihx hcl hd hΓ
    have hcl' := AbsFV.closedn_mkApps.1 hcl
    have hd' := erasesDeps_mkApps8 hd
    have ihf' := ihf hcl'.1 hd'.1 hΓ
    have ihq' := ihq (hcl'.2 q' (by simp)) (hd'.2 q' (by simp)) hΓ
    have hcl0 : closedn Δ.length (mkApps f' [q']) = true :=
      AbsFV.closedn_mkApps.2 ⟨hcl'.1, fun a ha => hcl'.2 a (by simp at ha; simp [ha])⟩
    have h0 := fundC7_quotLift0 (us := us) (α := α) (r := r) (β := β) (h := hh) henv hE hsub hc hk
      (h.quotLiftProp hc hk hf hq ihf ihq hcl0 (.app hd'.1 (hd'.2 q' (by simp))) hΓ)
      (fun k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk' =>
        h.hheadS (Erases.quotLift (extra := []) (extra' := []) hc hk hf hq rfl
          (fun _ _ _ hx => by simp at hx)) k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp hk')
      ihf' ihq'
    exact fundC7_quotLiftX henv hE hsub h.hL h.hrule h.hunf h.hpre h.heta hc hk hlex
      (fun a' ha' => hcl'.2 a' (List.mem_cons_of_mem _ ha'))
      (fun es es' hp hp' hl k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk' =>
        h.hheadS (Erases.quotLift hc hk hf hq hl (fun i x x' hx hx' =>
          hext i x x' (prefix_getElem?7 hp hx) (prefix_getElem?7 hp' hx')))
          k γs γ γb hT hR t₀ T₀ ht hty v prems cs1 hr hp1 hk')
      h0
      (fun i x x' hx hx' =>
        ihx i x x' hx hx' (hcl'.2 x' (List.mem_cons_of_mem _ (List.mem_of_getElem? hx')))
          (hd'.2 x' (List.mem_cons_of_mem _ (List.mem_of_getElem? hx'))) hΓ)
  case recLet => exact h.recLet
  case recFix => exact h.recFix
  case mdata => intro _ _ _ _ _ _ _ ih hcl hd hΓ; exact fundC7_mdata h.hhc (ih hcl hd hΓ)
  case box => intro _ _ _ _ her _ _ _; exact fundC7_boxT henv hE her
  case done => exact h.altDone
  case alam => exact h.altLam
  case intro => exact h.altIntro

/-- **At bound `0` the `deltaRec` case holds**: every run costs at least one step. -/
theorem appDeltaRecExD10_zero : AppDeltaRecExD10 E B lps Rule σ C L 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk _ _ _ _ _ _ _ _ _ _ c hc hv
  have := hv.pos
  omega

/-- **The closed form over `FundD10Open`** (`simRelC8_closed`). -/
theorem simRelD10_closed (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (h : FundD10Open E B lps Rule σ C L K Alt) {e : Lean.Expr} {tb : LBTerm}
    (her : Erases E B lps σ .nil [] e tb) (hcl : closedn 0 tb = true)
    (hd : ErasesDeps E B σ L tb) {k : Nat} (hk : k ≤ K) :
    SimRelC7 E B lps Rule σ C L k e tb := by
  intro t₀ T₀ ht hty v c hc hv
  have hT : EnvTypedD6 E B lps .nil ([] : MLCtx ζ lps.length 0) [] :=
    ⟨rfl, nofun, fun v => v.elim0, fun v => v.elim0, nofun⟩
  exact fundamentalD10 henv hE hsub hbinj hNB h her hcl hd .nil k hk [] [] [] hT ⟨rfl, rfl, nofun⟩
    t₀ T₀ ht hty v c hc hv

/-- **The outer induction with the `deltaRec` step** (`fundC8Open_of_envErases8` with the field
`deltaRec` at bound `K + 1` from the fundamental lemma at bound `K`, `DeltaRecStep10`, and at bound
`0` from `appDeltaRecExD10_zero`). -/
theorem fundD10Open_of_step10 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls)
    (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      AppDeltaRecExD10 E B lps Rule σ C L K → FundD10Open E B lps Rule σ C L K Alt)
    (hglobE : ∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr),
      σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        closedn 0 bb = true ∧ ErasesDeps E B σ L bb ∧
        Erases E B ci.levelParams σ .nil [] body bb)
    (hstep : ∀ K, DeltaRecStep10 E B lps Rule σ C L K) :
    ∀ K, FundD10Open E B lps Rule σ C L K Alt := by
  intro K
  induction K with
  | zero =>
    refine hrest 0 (fun c ci body us hu hd _ => ?_) appDeltaRecExD10_zero
    obtain ⟨decl, bb, h1, h2, -, -, -⟩ := hglobE c ci body hu hd
    exact ⟨decl, bb, h1, h2, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    refine hrest (K + 1) (fun c ci body us hu hd ⟨t, hc⟩ => ?_)
      (hstep K fun her => fundamentalD10 henv hE hsub hbinj hNB ih her)
    obtain ⟨decl, bb, h1, h2, hcl, hdb, her⟩ := hglobE c ci body hu hd
    obtain ⟨v, η, ls, rfl, rfl, -, hls, htr, -⟩ := henv.unfold_delta hsub hu hc
    have her' : Erases E B lps σ .nil [] (Pure.instLevels v.levelParams us v.value) bb :=
      Erases.instLevels henv hE hsub hls htr her
    exact ⟨decl, bb, h1, h2, fun k hk =>
      simRelD10_closed henv hE hsub hbinj hNB ih her' hcl hdb (Nat.lt_succ_iff.mp hk)⟩


/-- **The closed form with the dependencies over `FundD10Open`** (`simRelC8_closed_env` with the
`deltaRec` step). -/
theorem simRelD10_closed_env (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (hNB : natCtorsB σ.decls = true)
    {Alt : ∀ {n : Nat}, Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n →
      Nat → Lean.Expr → List BinderName × LBTerm → Prop}
    (hrest : ∀ K, (∀ (c : Name) (ci : ConstantInfo) (body : Lean.Expr) (us : List Level),
        σ.unfold? c = some (ci, body) → ErasesDeps E B σ L (.const (toKername c)) →
        (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
        ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
          ∀ k, k < K →
            SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb) →
      AppDeltaRecExD10 E B lps Rule σ C L K → FundD10Open E B lps Rule σ C L K Alt)
    (hstep : ∀ K, DeltaRecStep10 E B lps Rule σ C L K)
    (hL : LenvClosed L) (hinj : KernameInj σ.decls)
    {e : Lean.Expr} {tb : LBTerm} (her : Erases E B lps σ .nil [] e tb)
    (hcl : closedn 0 tb = true) (hd : ErasesDeps E B σ L tb) (k : Nat) :
    SimRelC7 E B lps Rule σ C L k e tb :=
  simRelD10_closed henv hE hsub hbinj hNB
    (fundD10Open_of_step10 henv hE hsub hbinj hNB hrest (hglobE8_of_deps hL hinj) hstep k) her
    hcl hd (Nat.le_refl k)


/-- **Witness**: `AppDeltaRecExD10` holds in the evaluation environment without declarations. -/
theorem appDeltaRecExD10_empty {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}
    {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat} :
    AppDeltaRecExD10 E B lps Rule emptyEvalEnv7 C L K := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hci
  simp [findDecl, emptyEvalEnv7] at hci

/-- **Witness**: `FundD10Open` holds without declarations and without rule instances. -/
theorem fundD10Open_witness {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name)
    (C : Lean.Expr → Lean.Expr → Prop) (K : Nat) :
    FundD10Open E (fun _ => none) lps (fun _ _ _ => False) emptyEvalEnv7 C [] K
      (fun _ _ _ _ _ => True) :=
  have h := fundC10Open_witness E lps C K
  { hval := h.hval, hhc := h.hhc, hL := h.hL, hrule := h.hrule, hunf := h.hunf, hpre := h.hpre,
    heta := h.heta, hlev := h.hlev, hglob := h.hglob, hheadS := h.hheadS, hη := h.hη,
    hRV := h.hRV, deltaRec := appDeltaRecExD10_empty, cases := h.cases,
    casesReduced := h.casesReduced, proj := h.proj, quotLiftProp := h.quotLiftProp,
    recLet := h.recLet, recFix := h.recFix, altDone := fun _ _ => trivial,
    altLam := fun _ _ _ _ => trivial, altIntro := fun _ _ _ _ => trivial }

end

end EraseProof.Partial
