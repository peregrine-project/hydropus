import NaturalModel.Norm.Norm4Witness
import NaturalModel.Norm.Norm3ConLecheComplete

/-!
# Termination at closed levels is false beyond con-leche's level fuel

Termination on the bridge's image at closed levels is false: con-leche's level comparison
`leqCore` spends one unit of fuel (`Level.defaultFuel = 10000`) per `succ` it peels, so two different closed numerals
beyond the fuel are compared to `none`, which the checker turns into an error. The pair
`Π (_ : Sort N). Sort (N + 1)` and `Π (_ : Sort (N + 1)). Sort (N + 1)`, `N = 10001`, both of
type `Sort (N + 2)` over the empty environment, is in the bridge's image at closed levels, and the
run of `isDefEqCore` on it compares the domains `Sort N` and `Sort (N + 1)` and does not answer
(`not_conLecheTermNFAClosedStatement`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The closed numeral `k` of con-leche's levels. -/
def numL : Nat → ConLeche.Level
  | 0 => .zero
  | k + 1 => .succ (numL k)

/-- The closed numeral `k` of Metalean's levels. -/
def numM {ℓ : Nat} : Nat → Level ℓ
  | 0 => .zero
  | k + 1 => .succ (numM k)

theorem simplify_numL : ∀ k, ConLeche.Level.simplify (numL k) = numL k
  | 0 => rfl
  | k + 1 => by simp only [numL, ConLeche.Level.simplify, simplify_numL k]

theorem trL_numL (lps : LvCtx) : ∀ k, TrL lps (numL k) = some (numM k)
  | 0 => rfl
  | k + 1 => by rw [numL, trL_succ, trL_numL lps k]; rfl

theorem numL_inj : ∀ {a b : Nat}, numL a = numL b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    have := numL_inj (ConLeche.Level.succ.inj h)
    omega

/-- `leqCore` peels one `succ` of the left numeral per unit of fuel. -/
theorem leqCore_numL {m : Nat} (hm : 1 ≤ m) :
    ∀ fuel k, fuel ≤ k → ∀ diff, ConLeche.Level.leqCore fuel (numL k) (numL m) diff = none
  | 0, _, _, _ => by simp [ConLeche.Level.leqCore]
  | _ + 1, 0, h, _ => absurd h (by omega)
  | fuel + 1, k + 1, h, diff => by
    have ih := leqCore_numL hm fuel k (by omega) (diff - 1)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [numL] at ih
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest, numL, ih]

/-- Two different closed numerals beyond the fuel are compared to `none`. -/
theorem isEquiv_numL {a b : Nat} (hab : a ≠ b) (ha : ConLeche.Level.defaultFuel ≤ a)
    (hb : 1 ≤ b) : ConLeche.Level.isEquiv (numL a) (numL b) = none := by
  have hne : numL a ≠ numL b := fun h => hab (numL_inj h)
  have hb' : (numL a == numL b) = false := beq_eq_false_iff_ne.mpr hne
  have hl : ConLeche.Level.leq (numL a) (numL b) = none := by
    simp only [ConLeche.Level.leq, simplify_numL]
    exact leqCore_numL hb _ _ ha 0
  simp [ConLeche.Level.isEquiv, hb', simplify_numL, hne, hl]

theorem pureFns_defeq (env : ConLeche.Env) (d : Nat) (a b : CExpr) :
    (ConLeche.pureFns .verified false env).defeq d a b =
      ConLeche.isDefEqCore .verified false env d a b := rfl

/-- A run that does not answer is an error. -/
theorem except_error_of_ne {α : Type} {x : Except ConLeche.CheckError α}
    (h : ∀ v, x ≠ .ok v) : ∃ e, x = .error e := by
  match x, h with
  | .error e, _ => exact ⟨e, rfl⟩
  | .ok v, h => exact absurd rfl (h v)

/-- **The run on two Π-types whose domains are two closed numerals compared to `none`** does not
answer: the binder congruence compares the domains by `isDefEqCore`, whose sort case is an error
(`isDefEqCore_sort_none`). -/
theorem isDefEqCore_pi_numL_none {env : ConLeche.Env} {d a b : Nat} (hab : a ≠ b)
    (hnone : ConLeche.Level.isEquiv (numL a) (numL b) = none) (r : Bool) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort (numL a)) (.sort (numL b)))
      (.forallE (.sort (numL b)) (.sort (numL b))) ≠ .ok r := by
  have hne : numL a ≠ numL b := fun h => hab (numL_inj h)
  have hs : ConLeche.Expr.sort (numL a) ≠ .sort (numL b) := fun h => hne (ConLeche.Expr.sort.inj h)
  obtain ⟨e, he⟩ := except_error_of_ne (isDefEqCore_sort_none (env := env) (d := d) hne hnone)
  have hb1 : (ConLeche.Expr.sort (numL a) == ConLeche.Expr.sort (numL b)) = false :=
    beq_eq_false_iff_ne.mpr hs
  have hb2 : (ConLeche.Expr.forallE (.sort (numL a)) (.sort (numL b)) ==
      ConLeche.Expr.forallE (.sort (numL b)) (.sort (numL b))) = false :=
    beq_eq_false_iff_ne.mpr fun h => hs (ConLeche.Expr.forallE.inj h).1
  rw [ConLeche.isDefEqCore_unfold]
  simp only [ConLeche.defeqBody, hb2]
  simp only [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn,
    ConLeche.Expr.hasFvar, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false,
    ite_false]
  have hbind : ConLeche.defeqBinders .verified (ConLeche.pureFns .verified false env) false
      ConLeche.bindersFuel d List.nil (.sort (numL a)) (.sort (numL b)) (.sort (numL b))
      (.sort (numL b)) = .error e := by
    have hi : ∀ u, (ConLeche.Expr.sort u).instantiateList List.nil = .sort u := fun _ => by
      simp [ConLeche.Expr.instantiateList_nil]
    unfold ConLeche.defeqBinders ConLeche.defeqDomain
    simp only [hb1, hi, pureFns_defeq, he]
    rfl
  unfold ConLeche.defeqLazy ConLeche.quickDefEq
  simp only [hb2, Bool.false_eq_true, ite_false, hbind]
  exact fun h => nomatch h

theorem eval_numM {ℓ : Nat} : ∀ (k : Nat) (ν : Fin ℓ → Nat), Level.eval ν (numM k) = k
  | 0, _ => by simp [numM]
  | k + 1, ν => by simp [numM, eval_numM k ν]

/-- `Π (_ : Sort a). Sort b` has type `Sort (b + 1)` when `a ≤ b`. -/
theorem piNum_typed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {a b : Nat} (hab : a ≤ b) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} :
    E[Γ] ⊢ (.forallE (.sort (numM a)) (.sort (numM b)) : Expr ζ ℓ n) :
      .sort (.succ (numM b)) := by
  have e : (Level.imax (.succ (numM a)) (.succ (numM b)) : Level ℓ) = .succ (numM b) :=
    Level.ext fun ν => by
      simp [eval_numM]
      omega
  have h : E[Γ] ⊢ (.forallE (.sort (numM a)) (.sort (numM b)) : Expr ζ ℓ n) :
      .sort (.imax (.succ (numM a)) (.succ (numM b))) :=
    .forallEDF Defeq.sortDF Defeq.sortDF Defeq.sortDF
  rw [e] at h
  exact h

/-- **Termination of con-leche's check on the bridge's image holds in no environment**: at every level context, over every environment and
bindings, `Π (_ : Sort N). Sort (N + 1)` and `Π (_ : Sort (N + 1)). Sort (N + 1)` (`N` one beyond
con-leche's level fuel), both of type `Sort (N + 2)`, are a pair of the bridge's image, and the
run of `isDefEqCore` on them does not answer: the domains are compared by `isDefEqCore`, whose
level comparison of the two numerals is exhausted (`isEquiv_numL`, `isDefEqCore_pi_numL_none`).
So a theorem that takes termination of con-leche's check as a hypothesis holds vacuously.
`isDefEqCore_partial_correct_all` does not take it. -/
theorem not_conLecheTerm {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx)
    (env : ConLeche.Env) : ¬ ConLecheTerm E B lps env := by
  intro h
  let a := ConLeche.Level.defaultFuel + 1
  let b := ConLeche.Level.defaultFuel + 2
  have htr₁ : TrX B lps 0 0 (.forallE (.sort (numL a)) (.sort (numL b)))
      (.forallE (.sort (numM a)) (.sort (numM b))) :=
    .forallE (.sort le_rfl (trL_numL lps a)) (.sort (by omega) (trL_numL lps b))
  have htr₂ : TrX B lps 0 0 (.forallE (.sort (numL b)) (.sort (numL b)))
      (.forallE (.sort (numM b)) (.sort (numM b))) :=
    .forallE (.sort le_rfl (trL_numL lps b)) (.sort (by omega) (trL_numL lps b))
  have hp : BridgePair E B lps (.nil : Ctx ζ lps.ℓ 0 0) (fun _ => .bvar 0)
      (.forallE (.sort (numL a)) (.sort (numL b))) (.forallE (.sort (numL b)) (.sort (numL b)))
      (.forallE (.sort (numM a)) (.sort (numM b))) (.forallE (.sort (numM b)) (.sort (numM b)))
      (.sort (.succ (numM b))) :=
    ⟨ctxOK_nil, htr₁.fvTys_zero _ 0, htr₂.fvTys_zero _ 0, htr₁, htr₂,
      piNum_typed (by omega), piNum_typed le_rfl⟩
  obtain ⟨v, hv⟩ := h.defeq hp
  exact isDefEqCore_pi_numL_none (by omega)
    (isEquiv_numL (by omega) (by simp [a]) (by omega)) v hv

/-- **Termination at closed levels is false**: `not_conLecheTerm` at the empty environments. -/
theorem not_conLecheTermNFAClosedStatement : ¬ ConLecheTermNFAClosedStatement := fun h =>
  not_conLecheTerm (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) ConLeche.Env.empty
    (h (Env.nil : Env .nil) (CBinds.empty .nil) ConLeche.Env.empty .nil .nil (envCorr_empty _))

/-! ## Termination up to declines -/

/-- **A decline**: a run that ends in con-leche's `notImplemented` error (exhausted resource
limits and unsupported features; the arena's exit code 2). -/
def Declines {α : Type} (x : Except ConLeche.CheckError α) : Prop :=
  ∃ m, x = .error (.notImplemented m)

/-- The sort case's exhaustion is a decline. -/
theorem isDefEqCore_sort_declines {env : ConLeche.Env} {d : Nat} {u v : ConLeche.Level}
    (hne : u ≠ v) (hnone : ConLeche.Level.isEquiv u v = none) :
    Declines (ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v)) := by
  rw [ConLeche.isDefEqCore_unfold]
  have hb : ((ConLeche.Expr.sort u) == ConLeche.Expr.sort v) = false :=
    beq_eq_false_iff_ne.mpr (by simpa using hne)
  unfold Declines
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.liftFueled, ConLeche.Expr.hasFvar, ConLeche.Expr.getAppFn, hb,
    hnone]
  exact ⟨_, rfl⟩

/-- **Termination up to declines** on the bridge's image: `whnf` and `isDefEqCore` answer or
decline on the translations of typed terms. -/
structure ConLecheTermD {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env) :
    Prop where
  whnf : ∀ {d : Nat} {e : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x A : Expr ζ lps.ℓ d}, CtxOK E B lps Γ tys → FvTys tys d e → TrX B lps d d e x →
      E[Γ] ⊢ x : A → (∃ w, ConLeche.whnf .verified false env d e = .ok w) ∨
        Declines (ConLeche.whnf .verified false env d e)
  defeq : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d}, BridgePair E B lps Γ tys a b x y A →
      (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v) ∨
        Declines (ConLeche.isDefEqCore .verified false env d a b)

/-- **Termination on the bridge's image up to declines**, at every level context (the restatement
of termination at every level context and at closed levels, both refuted by runs that decline,
`termNFA_counterexamples_decline`). -/
def ConLecheTermDNFAStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env),
    NFAEnv E → EnvWF E → EnvCorr E B lps env → ConLecheTermD E B lps env

/-- **The two counterexamples to termination decline**: the one at a level parameter
(`not_conLecheTermNFAStatement`) and the one at closed numerals beyond the fuel
(
`not_conLecheTermNFAClosedStatement`). -/
theorem termNFA_counterexamples_decline :
    Declines (ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0
      (.sort (.succ (.param lpU))) (.sort (.succ (maxChain lpU (ConLeche.Level.defaultFuel + 1))))) ∧
    Declines (ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0
      (.forallE (.sort (numL (ConLeche.Level.defaultFuel + 1)))
        (.sort (numL (ConLeche.Level.defaultFuel + 2))))
      (.forallE (.sort (numL (ConLeche.Level.defaultFuel + 2)))
        (.sort (numL (ConLeche.Level.defaultFuel + 2))))) := by
  refine ⟨isDefEqCore_sort_declines (fun h' => maxChain_succ_ne lpU ConLeche.Level.defaultFuel
    (ConLeche.Level.succ.inj h').symm) (isEquiv_succ_maxChain lpU), ?_⟩
  have hab : ConLeche.Level.defaultFuel + 1 ≠ ConLeche.Level.defaultFuel + 2 := by omega
  have hne : numL (ConLeche.Level.defaultFuel + 1) ≠ numL (ConLeche.Level.defaultFuel + 2) :=
    fun h => hab (numL_inj h)
  have hnone := isEquiv_numL hab (by omega) (by omega)
  obtain ⟨m, he⟩ := isDefEqCore_sort_declines (env := ConLeche.Env.empty) (d := 0) hne hnone
  have hs : ConLeche.Expr.sort (numL (ConLeche.Level.defaultFuel + 1)) ≠
      .sort (numL (ConLeche.Level.defaultFuel + 2)) := fun h => hne (ConLeche.Expr.sort.inj h)
  have hb1 : (ConLeche.Expr.sort (numL (ConLeche.Level.defaultFuel + 1)) ==
      ConLeche.Expr.sort (numL (ConLeche.Level.defaultFuel + 2))) = false :=
    beq_eq_false_iff_ne.mpr hs
  have hb2 : (ConLeche.Expr.forallE (.sort (numL (ConLeche.Level.defaultFuel + 1)))
        (.sort (numL (ConLeche.Level.defaultFuel + 2))) ==
      ConLeche.Expr.forallE (.sort (numL (ConLeche.Level.defaultFuel + 2)))
        (.sort (numL (ConLeche.Level.defaultFuel + 2)))) = false :=
    beq_eq_false_iff_ne.mpr fun h => hs (ConLeche.Expr.forallE.inj h).1
  have hbind : ConLeche.defeqBinders .verified (ConLeche.pureFns .verified false ConLeche.Env.empty)
      false ConLeche.bindersFuel 0 List.nil (.sort (numL (ConLeche.Level.defaultFuel + 1)))
      (.sort (numL (ConLeche.Level.defaultFuel + 2)))
      (.sort (numL (ConLeche.Level.defaultFuel + 2)))
      (.sort (numL (ConLeche.Level.defaultFuel + 2))) = .error (.notImplemented m) := by
    have hi : ∀ u, (ConLeche.Expr.sort u).instantiateList List.nil = .sort u := fun _ => by
      simp [ConLeche.Expr.instantiateList_nil]
    unfold ConLeche.defeqBinders ConLeche.defeqDomain
    simp only [hb1, hi, pureFns_defeq, he]
    rfl
  refine ⟨m, ?_⟩
  rw [ConLeche.isDefEqCore_unfold]
  simp only [ConLeche.defeqBody, hb2]
  simp only [ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.Expr.getAppFn,
    ConLeche.Expr.hasFvar, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false,
    ite_false]
  unfold ConLeche.defeqLazy ConLeche.quickDefEq
  simp only [hb2, Bool.false_eq_true, ite_false, hbind]
  rfl

/-- **The decision up to declines**: where the runs answer or decline (`ConLecheTermD`), a run
on a pair of the image declines, or answers `true` exactly when the translations are `≡`. -/
theorem isDefEqCore_decides_or_declines {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}
    {env : ConLeche.Env} (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) (hT : ConLecheTermD E B lps env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys a b x y A) :
    (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
      (v = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d a b) := by
  rcases hT.defeq hp with ⟨v, hv⟩ | hd
  · exact .inl ⟨v, hv, isDefEqCore_decides_of_answer hEC hO hS hp hv⟩
  · exact .inr hd

/-! ## Termination on convertible pairs -/

/-- **Termination on convertible pairs** of the bridge's image at closed levels: the run of
`isDefEqCore` on two `≡` translations answers. Neither counterexample of this module applies (both
are pairs that are not convertible); it is false as well (`not_conLecheTermConvNFAClosedStatement`,
`Norm4TermConv.lean`: lazy δ compares the arguments of two applications of one definition before
unfolding it). -/
def ConLecheTermConvNFAClosedStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env),
    NFAEnv E → EnvWF E → EnvCorr E B (.ofNames []) env →
    ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
      {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
      BridgePair E B (.ofNames []) Γ tys a b x y A → E[Γ] ⊢ x ≡ y : A →
        ∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v

/-- **A run that answers on a convertible pair answers `true`** (partial correctness). -/
theorem isDefEqCore_true_of_conv {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}
    {env : ConLeche.Env} (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hans : ∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v)
    (hp : BridgePair E B lps Γ tys a b x y A) (hxy : E[Γ] ⊢ x ≡ y : A) :
    ConLeche.isDefEqCore .verified false env d a b = .ok true := by
  obtain ⟨v, hv⟩ := hans
  rw [hv, (isDefEqCore_decides_of_answer hEC hO hS hp hv).2 hxy]

/-- **Witness of `ConLecheTermConvNFAClosedStatement`**: `Prop ≡ Prop` over the empty
environment, whose run answers. -/
theorem conLecheTermConvNFA_witness :
    (NFAEnv (Env.nil : Env .nil) ∧ EnvWF (Env.nil : Env .nil) ∧
      EnvCorr (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) ConLeche.Env.empty) ∧
    BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) (.sort .zero)
        (.sort .zero) (.sort .zero) (.sort (.succ .zero)) ∧
    (Env.nil : Env .nil)[(.nil : Ctx .nil 0 0 0)] ⊢ .sort .zero ≡ .sort .zero :
        .sort (.succ .zero) ∧
    ∃ v, ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) (.sort .zero) =
      .ok v :=
  ⟨⟨.nil, .nil, envCorr_empty _⟩, bridgePair_prop, Defeq.sortDF, ⟨_, isDefEqCore_self _ _ _⟩⟩

end NaturalModel.Norm
