import EraseProof.Partial.FundC8
import EraseProof.Partial.SpineInv7

/-!
# The head of an application under instantiation

`inst_getAppFn_bvar9` and `instL_getAppFn_const9`: how instantiation acts on the head of an
application spine whose head is a bound variable or a constant.

Counterpart: none.
-/

open Lean Erasure
open Metalean (Defeq EnvWF)

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations) (K : Nat)

/-- **The type of the field `appOther` of `FundC8Open`**, as a definition (the runs of an
application other than β and `appCong`). -/
def AppOtherC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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

/-- **The field `appOther` at constant spines**: the runs of an application whose value instance
is a constant spine with a saturating arity or a compiled pre-definition, other than β, `appCong`
and the head rule. An open step (named hypothesis). -/
def AppSpineC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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

/-- **`AppSpineC9` at a bound-variable head** (A41): the function's head is a bound variable that
the value substitution instantiates to a constant spine. An open step (named hypothesis). -/
def AppSpineBVarC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, (∃ i, f.getAppFn = .bvar i) →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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

/-- **`AppSpineBVarC9` without over-applied constructor and quotient spines** (A41): the function's
value instance is not a constructor or quotient spine with at least its arity of arguments
(there `appSpine_over_false9` excludes every run). An open step (named hypothesis). -/
def AppSpineBVarNC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, (∃ i, f.getAppFn = .bvar i) →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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
      (¬ ∃ (c' : Name) (us : List Level) (as : List Lean.Expr),
        instL γ f = mkAppN (.const c' us) as.toArray ∧
        ((∃ cv, findDecl σ.decls c' = some (.ctorInfo cv) ∧
            cv.numParams + cv.numFields ≤ as.length) ∨
          ∃ qv ar, findDecl σ.decls c' = some (.quotInfo qv) ∧ quotEvalArity qv.kind = some ar ∧
            ar ≤ as.length)) →
      (∃ (c' : Name) (us : List Level) (as : List Lean.Expr),
        Lean.Expr.app (instL γ f) (instL γ a) = mkAppN (.const c' us) as.toArray ∧
        ((specialArity σ c').isSome ∨
          ∃ ci pre, findDecl σ.decls c' = some ci ∧ σ.recPre? ci = some pre)) →
      (¬ ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
        Rule (.app (instL γ f) (instL γ a)) v prems ∧
        (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ c = (prems.map cs1).sum + 1) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- **`AppSpineC9` at a δ-recursive constant head** (A42): the function's head is a constant with
a compiled pre-definition, run by `deltaRec` at its arity. An open step (named hypothesis). -/
def AppDeltaRecC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm} {c' : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr}, f.getAppFn = .const c' us → findDecl σ.decls c' = some ci →
    σ.recPre? ci = some pre → specialArity σ c' = none →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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


/-- **`AppDeltaRecC9` at the runs by `deltaRec`** (A42): the application is the δ-recursive
constant's spine at exactly its pre-definition's arity (`srcEvalDC_app_nonspecial_inv9` excludes
every other run). An open step (named hypothesis). -/
def AppDeltaRecExC9 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm} {c' : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr}, f.getAppFn = .const c' us → findDecl σ.decls c' = some ci →
    σ.recPre? ci = some pre → specialArity σ c' = none →
    ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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
end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The field `appOther` from the head rule's case and `AppSpineC9`.** -/
theorem appOther_of_spine9 (hH : HeadSimC7 E B lps Rule σ C L)
    (hS : AppSpineC9 E B lps Rule σ C L K) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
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
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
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
    · exact hS hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg h hrule


/-! ## The head of an instantiated spine -/

/-- The head of an instantiated spine is a bound variable only if the spine's head is one. -/
theorem inst_getAppFn_bvar9 {a : Lean.Expr} {d i : Nat} :
    ∀ {f : Lean.Expr}, f.getAppFn ≠ .bvar d → (f.instantiate1' a d).getAppFn = .bvar i →
      ∃ j, f.getAppFn = .bvar j
  | .app f x, hf, h => by
    simp only [Lean.Expr.getAppFn, Lean.Expr.instantiate1'] at hf h ⊢
    exact inst_getAppFn_bvar9 hf h
  | .bvar j, _, _ => ⟨j, rfl⟩
  | .const .., _, h | .fvar _, _, h | .mvar _, _, h | .sort _, _, h | .lam .., _, h
  | .forallE .., _, h | .letE .., _, h | .lit _, _, h | .mdata .., _, h | .proj .., _, h => by
    simp [Lean.Expr.instantiate1', Lean.Expr.getAppFn] at h

/-- **The head of an iterated instance** that is a constant is the term's own constant head or
the instance of a bound-variable head. -/
theorem instL_getAppFn_const9 {c : Name} {us : List Level} :
    ∀ (γ : List Lean.Expr) {e : Lean.Expr}, (instL γ e).getAppFn = .const c us →
      e.getAppFn = .const c us ∨ ∃ i, e.getAppFn = .bvar i := by
  intro γ
  induction γ with
  | nil => intro e h; exact .inl (by simpa [instL] using h)
  | cons x γ ih =>
    intro e h
    have h' : (instL γ (e.instantiate1' x)).getAppFn = .const c us := h
    by_cases hb : e.getAppFn = .bvar 0
    · exact .inr ⟨0, hb⟩
    rcases ih h' with h1 | ⟨i, h1⟩
    · exact .inl (RelInst.inst_getAppFn_const hb h1)
    · exact .inr (inst_getAppFn_bvar9 hb h1)

/-- A constant head with a saturating arity makes the spine special. -/
theorem specialSpine_of_arity9 {f : Lean.Expr} {c : Name} {us : List Level}
    (hf : f.getAppFn = .const c us) (h : (specialArity σ c).isSome) : SpecialSpine σ f := by
  refine ⟨c, us, hf, ?_⟩
  unfold specialArity at h
  split at h
  · rename_i cv hcv; exact .inl ⟨cv, hcv⟩
  · rename_i qv hqv; exact .inr (.inr (.inl ⟨qv, hqv, h⟩))
  · rename_i rv hrv; exact .inr (.inr (.inr ⟨rv, hrv⟩))
  · exact .inr (.inl (by simpa using h))

/-- **`AppSpineC9` from its two cases**: the head of `f` is a bound variable (`AppSpineBVarC9`)
or a constant, which `¬ SpecialSpine σ f` restricts to a compiled pre-definition without a
saturating arity (`AppDeltaRecC9`). -/
theorem appSpineC9_of9 (hB : AppSpineBVarC9 E B lps Rule σ C L K)
    (hD : AppDeltaRecC9 E B lps Rule σ C L K) : AppSpineC9 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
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
      exact hD hc' hci hpre hna hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv
        hnβ hncg hrule
  · exact hB hbv hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
      ⟨c', us, as, heq, harity⟩ hrule


/-- **Witness**: `AppDeltaRecC9` holds in the evaluation environment without declarations. -/
theorem appDeltaRecC9_empty : AppDeltaRecC9 E B lps Rule emptyEvalEnv7 C L K := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hci
  simp [findDecl, emptyEvalEnv7] at hci

/-- **Witness**: `AppSpineBVarC9` holds in the evaluation environment without declarations (no
constant has a saturating arity or a compiled pre-definition). -/
theorem appSpineBVarC9_empty : AppSpineBVarC9 E B lps Rule emptyEvalEnv7 C L K := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hspine
  obtain ⟨c', _, _, _, har | ⟨ci, _, hci, _⟩⟩ := hspine
  · simp [emptyEvalEnv7_specialArity] at har
  · simp [findDecl, emptyEvalEnv7] at hci


/-- **The runs of a constructor spine with an argument beyond its arity**: `beta`, `appCong` and the
head rule (the `ctor` rule needs exactly the arity, `eta` less). As `srcEvalDC_quot_over_inv7`. -/
theorem srcEvalDC_ctor_over_inv9 {c : Name} {us : List Level} {cv : ConstructorVal}
    {as : List Lean.Expr} {e : Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hle : cv.numParams + cv.numFields ≤ as.length)
    (h : SrcEvalDC Rule σ C m (.app (mkAppN (.const c us) as.toArray) e) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 e a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 (mkAppN (.const c us) as.toArray) f' ∧ ¬ BlocksCong σ f' ∧
      SrcEvalDC Rule σ C c2 e a') ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app (mkAppN (.const c us) as.toArray) e) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  have hsa : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  generalize hx : Lean.Expr.app (mkAppN (.const c us) as.toArray) e = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr ⟨_, _, hr, hp, rfl⟩)
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd hdef =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hfd
    cases hfd
    cases hdef
  | eta he =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har'
    cases har'
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    rw [hc] at hd
    cases hd
  | ctor hq hlen =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, hl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
    have h1 := congrArg List.length hl
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  | recIota hq | recIotaMut hq | recIotaNested hq | quotMk hq | quotLift hq =>
    rw [← SrcDefeq.mkAppN_snoc] at hx
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq

/-- **No spine run at an over-applied constructor or quotient spine**: when the function's value
instance is a constructor spine with at least the constructor's arity, or a quotient spine with at
least its arity, of arguments, every run of the application is β, `appCong` or the head rule, so
`AppSpineC9` holds there vacuously. -/
theorem appSpine_over_false9 {F A v : Lean.Expr} {m : Nat} {c : Name} {us : List Level}
    {as : List Lean.Expr} (hF : F = mkAppN (.const c us) as.toArray)
    (hover : (∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧
        cv.numParams + cv.numFields ≤ as.length) ∨
      ∃ qv ar, findDecl σ.decls c = some (.quotInfo qv) ∧ quotEvalArity qv.kind = some ar ∧
        ar ≤ as.length)
    (h : SrcEvalDC Rule σ C m (.app F A) v)
    (hnβ : ¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 F (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 A a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v)
    (hncg : ¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 F f' ∧ ¬ BlocksCong σ f' ∧ SrcEvalDC Rule σ C c2 A a')
    (hrule : ¬ ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app F A) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1) : False := by
  subst hF
  rcases hover with ⟨cv, hc, hle⟩ | ⟨qv, ar, hq, har, hle⟩
  · rcases srcEvalDC_ctor_over_inv9 hc hle h with h' | h' | h'
    · exact hnβ h'
    · exact hncg h'
    · exact hrule h'
  · rcases srcEvalDC_quot_over_inv7 hq har hle h with h' | h' | h'
    · exact hnβ h'
    · exact hncg h'
    · exact hrule h'


/-- **`AppSpineBVarC9` from its case without over-applied constructor and quotient spines.** -/
theorem appSpineBVarC9_of_NC9 (hN : AppSpineBVarNC9 E B lps Rule σ C L K) :
    AppSpineBVarC9 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hbv hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ
    hncg hspine hrule
  by_cases hover : ∃ (c' : Name) (us : List Level) (as : List Lean.Expr),
      instL γ f = mkAppN (.const c' us) as.toArray ∧
      ((∃ cv, findDecl σ.decls c' = some (.ctorInfo cv) ∧
          cv.numParams + cv.numFields ≤ as.length) ∨
        ∃ qv ar, findDecl σ.decls c' = some (.quotInfo qv) ∧ quotEvalArity qv.kind = some ar ∧
          ar ≤ as.length)
  · obtain ⟨c', us, as, hF, hov⟩ := hover
    exact (appSpine_over_false9 hF hov hv hnβ hncg hrule).elim
  · exact hN hbv hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hncg
      hover hspine hrule


/-- **Witness**: `AppSpineBVarNC9` holds in the evaluation environment without declarations. -/
theorem appSpineBVarNC9_empty : AppSpineBVarNC9 E B lps Rule emptyEvalEnv7 C L K := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hspine
  obtain ⟨c', _, _, _, har | ⟨ci, _, hci, _⟩⟩ := hspine
  · simp [emptyEvalEnv7_specialArity] at har
  · simp [findDecl, emptyEvalEnv7] at hci


/-- **The runs of an application whose function has a constant head without a saturating arity**:
β, `appCong`, the head rule, or `deltaRec` at exactly the compiled pre-definition's arity (the
head then no atom). -/
theorem srcEvalDC_app_nonspecial_inv9 {F A v : Lean.Expr} {m : Nat} {c : Name} {us : List Level}
    (hF : F.getAppFn = .const c us) (hsa : specialArity σ c = none)
    (h : SrcEvalDC Rule σ C m (.app F A) v) :
    (∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      m = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 F (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 A a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) ∨
    (∃ (c1 c2 : Nat) (f' a' : Lean.Expr), m = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 F f' ∧ ¬ BlocksCong σ f' ∧ SrcEvalDC Rule σ C c2 A a') ∨
    (∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.app F A) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1) ∨
    ∃ (as : List Lean.Expr) (ci : ConstantInfo) (pre : Lean.Expr),
      Lean.Expr.app F A = mkAppN (.const c us) as.toArray ∧ findDecl σ.decls c = some ci ∧
      σ.recPre? ci = some pre ∧ as.length = lamArity pre ∧ σ.isAtom c = false := by
  have hhd : ∀ {c0 : Name} {us0 : List Level} {as : List Lean.Expr},
      Lean.Expr.app F A = mkAppN (.const c0 us0) as.toArray → c0 = c ∧ us0 = us := by
    intro c0 us0 as hx
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp only [Lean.Expr.getAppFn] at h1
    rw [hF] at h1
    cases h1
    exact ⟨rfl, rfl⟩
  have hns : ∀ {c0 : Name} {us0 : List Level} {as : List Lean.Expr},
      Lean.Expr.app F A = mkAppN (.const c0 us0) as.toArray → (specialArity σ c0).isSome →
      False := by
    intro c0 us0 as hx hs
    obtain ⟨rfl, -⟩ := hhd hx
    rw [hsa] at hs
    cases hs
  generalize hx : Lean.Expr.app F A = x at h
  cases h with
  | beta _ h1 h2 h3 => cases hx; exact .inl ⟨_, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | appCong _ h1 hnb h2 => cases hx; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h1, hnb, h2⟩)
  | head hr hp => subst hx; exact .inr (.inr (.inl ⟨_, _, hr, hp, rfl⟩))
  | zeta | proj | projProp | lit | mdata | delta | constAtom => cases hx
  | atom ha => subst hx; simp [SrcAtom] at ha
  | deltaRec hfd _ _ hat _ hrp _ hlen =>
    obtain ⟨rfl, rfl⟩ := hhd hx
    exact .inr (.inr (.inr ⟨_, _, _, rfl, hfd, hrp, hlen, hat⟩))
  | eta he =>
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    exact (hns hx (by rw [har]; rfl)).elim
  | ctor hq =>
    exact (hns hx (by unfold specialArity; rw [hq]; rfl)).elim
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    exact (hns hx (by unfold specialArity; rw [hd]; simp [hcs'])).elim
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    exact (hns hx (by unfold specialArity; rw [hq]; rfl)).elim
  | quotMk hq hk | quotLift hq hk =>
    exact (hns hx (by unfold specialArity; simp [hq, hk, quotEvalArity])).elim


/-- Instantiation keeps a constant head. -/
theorem inst_getAppFn_of_const9 {x : Lean.Expr} {d : Nat} {c : Name} {us : List Level} :
    ∀ {f : Lean.Expr}, f.getAppFn = .const c us → (f.instantiate1' x d).getAppFn = .const c us
  | .app f a, h => by
    simp only [Lean.Expr.getAppFn, Lean.Expr.instantiate1'] at h ⊢
    exact inst_getAppFn_of_const9 h
  | .const .., h => by simpa [Lean.Expr.instantiate1', Lean.Expr.getAppFn] using h
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .lam .., h | .forallE .., h | .letE .., h
  | .lit _, h | .mdata .., h | .proj .., h => by simp [Lean.Expr.getAppFn] at h

/-- Iterated instantiation keeps a constant head. -/
theorem instL_getAppFn_of_const9 {c : Name} {us : List Level} :
    ∀ (γ : List Lean.Expr) {f : Lean.Expr}, f.getAppFn = .const c us →
      (instL γ f).getAppFn = .const c us := by
  intro γ
  induction γ with
  | nil => intro f h; simpa [instL] using h
  | cons x γ ih => intro f h; exact ih (inst_getAppFn_of_const9 h)

/-- **`AppDeltaRecC9` from its case at the runs by `deltaRec`.** -/
theorem appDeltaRecC9_of_Ex9 (hX : AppDeltaRecExC9 E B lps Rule σ C L K) :
    AppDeltaRecC9 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab c' us ci pre hfc hci hpre hna hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR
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
    exact hX hfc hci hpre hna hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ
      hncg ⟨as, heq, hlen⟩ hrule

/-- **Witness**: `AppDeltaRecExC9` holds in the evaluation environment without declarations. -/
theorem appDeltaRecExC9_empty : AppDeltaRecExC9 E B lps Rule emptyEvalEnv7 C L K := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hci
  simp [findDecl, emptyEvalEnv7] at hci

end

end EraseProof.Partial
