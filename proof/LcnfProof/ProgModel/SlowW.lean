import LcnfProof.ProgModel.SlowF
import MetaleanExt.Compat.Typing.Quot
import MetaleanExt.Compat.Typing.Inductive

/-!
# The checker `SlowF` with a bound on work

`SlowF.recF k` ties the knot of the checker `k` times: `k` bounds the depth of the recursive calls,
not their number. A conversion that fails explores every alternative of `isDefEq` at every depth
below `k`, so its cost grows exponentially with `k`.

`SlowW` is the same checker in the state monad `M := EStateM Failure Nat`: the state is the number
of calls left, and every call through the record (`RecS.step`) spends one (`tick`); at zero the call
fails with `Failure.internal`. `recW W : SlowF.Rec E ℓ` runs each top-level call with the budget
`W`, so every function of the program model and the front hypotheses that takes a `SlowF.Rec` (`checkDef`,
`checkInductiveF`, `trTL`, `convCheck`, …) runs with at most `W` calls per top-level call. Results
carry their derivations as in `SlowF`, so no soundness proof is needed.

The bodies are `SlowF`'s, with `M` replaced by `M`; the matches on the results of
recursive calls go through `attempt` (a failing call is caught, its spent calls stay spent).
-/

open Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel.SlowW

open EraseProof.ProgModel.SlowF (deq? deqR? lsEq? seqM seqLtM ctxWF_nil etaStruct)

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- The checker's monad: failures, and the number of calls left. -/
abbrev M := EStateM Failure Nat

/-- A pure check in the monad. -/
def liftE {α : Type} (x : Except Failure α) : M α :=
  match x with
  | .ok a => pure a
  | .error e => throw e

/-- The result of a call, or `none` if it fails. -/
def attempt {α : Type} (x : M α) : M (Option α) :=
  tryCatch (some <$> x) (fun _ => pure none)

/-- One call: fails when no call is left. -/
def tick : M Unit := do
  let n ← get
  if n = 0 then throw .internal else set (n - 1)

/-- A call that spends one unit of the budget. -/
def tickThen {α : Type} (x : M α) : M α := do
  tick
  x

/-- The recursive calls of the checker: one field per function of `Metalean.Checker.Slow`. -/
structure RecS (E : Env ζ) (ℓ : Nat) where
  whnfCore : {n : Nat} → (e₁ : Expr ζ ℓ n) → M {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  whnfType : {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hE : EnvWF E) → (hΓ : E[Γ] ⊢ ok) → (t₁ : Expr ζ ℓ n) → (ht : E[Γ] ⊢ t₁ typ) → M {t₂ : Expr ζ ℓ n // E[Γ] ⊢ t₁ ≡ t₂ typ}
  ensureSort : {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hE : EnvWF E) → (hΓ : E[Γ] ⊢ ok) → {e t : Expr ζ ℓ n} → (hty : E[Γ] ⊢ e : t) → M {l : Level ℓ // E[Γ] ⊢ e : .sort l}
  ensureForall : {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hE : EnvWF E) → (hΓ : E[Γ] ⊢ ok) → {e t : Expr ζ ℓ n} → (hty : E[Γ] ⊢ e : t) → M ((t₁ : Expr ζ ℓ n) × {t' : Expr ζ ℓ (n + 1) // E[Γ] ⊢ e : .forallE t₁ t'})
  infer : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e : Expr ζ ℓ n) → M {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  checkIsType : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t : Expr ζ ℓ n) → M {l : Level ℓ // E[Γ] ⊢ t : .sort l}
  checkAgainst : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e t₁ : Expr ζ ℓ n) → (ht : E[Γ] ⊢ t₁ typ) → M (PLift (E[Γ] ⊢ e : t₁))
  inferTyped : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → M {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  sortOf : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t : Expr ζ ℓ n) → (ht : E[Γ] ⊢ t typ) → M {l : Level ℓ // E[Γ] ⊢ t : .sort l}
  checkTyped : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e t₁ : Expr ζ ℓ n) → (he : ∃ t, E[Γ] ⊢ e : t) → (ht : E[Γ] ⊢ t₁ typ) → M (PLift (E[Γ] ⊢ e : t₁))
  isDefEqTyped : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t e₁ e₂ : Expr ζ ℓ n) → (he₁ : E[Γ] ⊢ e₁ : t) → (he₂ : ∃ t, E[Γ] ⊢ e₂ : t) → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  checkTypeEq : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t t₁ : Expr ζ ℓ n) → (ht : E[Γ] ⊢ t typ) → (ht₁ : E[Γ] ⊢ t₁ typ) → M (PLift (E[Γ] ⊢ t ≡ t₁ typ))
  isForallEq : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t₁ t₂ : Expr ζ ℓ n) → (t₁' t₂' : Expr ζ ℓ (n + 1)) → (ht₁ : E[Γ] ⊢ t₁ typ ∧ E[Γ.snoc t₁] ⊢ t₁' typ) → (ht₂ : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ t₂' typ) → M (PLift (E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ))
  isDefEq : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t e₁ e₂ : Expr ζ ℓ n) → (he₁ : E[Γ] ⊢ e₁ : t) → (he₂ : E[Γ] ⊢ e₂ : t) → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  whnf : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e₁ : Expr ζ ℓ n) → (he : ∃ t, E[Γ] ⊢ e₁ : t) → M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  whnfStep : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  isDefEqStruct : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t e₂ : Expr ζ ℓ n) → (he₂ : E[Γ] ⊢ e₂ : t) → (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  isDefEqEta : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t e₂ : Expr ζ ℓ n) → (he₂ : E[Γ] ⊢ e₂ : t) → (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  isDefEqUnitLike : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t e₁ e₂ : Expr ζ ℓ n) → (he₁ : E[Γ] ⊢ e₁ : t) → (he₂ : E[Γ] ⊢ e₂ : t) → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  kLikeStep : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  isDefEqCore : (hE : EnvWF E) → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (hΓ : E[Γ] ⊢ ok) → (t : Expr ζ ℓ n) → (e e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e : t → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e ≡ e₁ : t))

/-- `Metalean.Checker.Slow.whnfCore` (β, ζ, δ, ι and the quotient rules at the head), one level. -/
def whnfCoreStep (R : RecS E ℓ) {n : Nat} :
    (e₁ : Expr ζ ℓ n) → M {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | .app f₁ a => do
    match ← R.whnfCore f₁ with
    | ⟨.lam _ e', hred₁⟩ => do
      let ⟨e₂, hred₂⟩ ← R.whnfCore (e'.inst a)
      pure ⟨e₂, (WHRedS.frame (.app a) hred₁).trans ((Relation.ReflTransGen.single .beta).trans hred₂)⟩
    | ⟨f₂, hred₁⟩ => pure ⟨.app f₂ a, WHRedS.frame (.app a) hred₁⟩
  | .const (kind := .def) η ls => do
    let ⟨e₂, hred⟩ ← R.whnfCore (E.get η).defValue{ls}.wkClosed
    pure ⟨e₂, (Relation.ReflTransGen.single .delta).trans hred⟩
  | .recr η s ls l ps ms mins is maj₁ => do
    let ⟨maj₂, hred₁⟩ ← R.whnfCore maj₁
    match iotaStep E η s ls l ps ms mins is maj₂ with
    | .ok ⟨e₂, hiota⟩ => do
      let ⟨e₃, hred₂⟩ ← R.whnfCore e₂
      pure ⟨e₃, (WHRedS.frame (.recr η s ls l ps ms mins is) hred₁).trans
        ((Relation.ReflTransGen.single hiota).trans hred₂)⟩
    | .error _ =>
      pure ⟨.recr η s ls l ps ms mins is maj₂, WHRedS.frame (.recr η s ls l ps ms mins is) hred₁⟩
  | .letE _ v e' => do
    let ⟨e₂, hred⟩ ← R.whnfCore (e'.inst v)
    pure ⟨e₂, (Relation.ReflTransGen.single .zeta).trans hred⟩
  | .quotLift η l₁ l₂ α r β f h a₁ => do
    let ⟨a₂, hred₁⟩ ← R.whnfCore a₁
    match quotIotaStep E η l₁ l₂ α r β f h a₂ with
    | .ok ⟨e₂, hiota⟩ => do
      let ⟨e₃, hred₂⟩ ← R.whnfCore e₂
      pure ⟨e₃, (WHRedS.frame (.quotLift η l₁ l₂ α r β f h) hred₁).trans
        ((Relation.ReflTransGen.single hiota).trans hred₂)⟩
    | .error _ =>
      pure ⟨.quotLift η l₁ l₂ α r β f h a₂, WHRedS.frame (.quotLift η l₁ l₂ α r β f h) hred₁⟩
  | .quotInd η l α r β f a₁ => do
    let ⟨a₂, hred₁⟩ ← R.whnfCore a₁
    match quotIndIotaStep E η l α r β f a₂ with
    | .ok ⟨e₂, hiota⟩ => do
      let ⟨e₃, hred₂⟩ ← R.whnfCore e₂
      pure ⟨e₃, (WHRedS.frame (.quotInd η l α r β f) hred₁).trans
        ((Relation.ReflTransGen.single hiota).trans hred₂)⟩
    | .error _ =>
      pure ⟨.quotInd η l α r β f a₂, WHRedS.frame (.quotInd η l α r β f) hred₁⟩
  | e₁ => pure ⟨e₁, .refl⟩


def whnfType (R : RecS E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t₁ typ) :
    M {t₂ : Expr ζ ℓ n // E[Γ] ⊢ t₁ ≡ t₂ typ} := do
  let ⟨t₂, hred⟩ ← R.whnf hE hΓ t₁ (have ⟨_, htu⟩ := ht; ⟨_, htu⟩)
  pure ⟨t₂, have ⟨_, htu⟩ := ht; .ofDefEq (hred htu)⟩

def ensureSort (R : RecS E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (hty : E[Γ] ⊢ e : t) :
    M {l : Level ℓ // E[Γ] ⊢ e : .sort l} := do
  let ⟨.sort l, hred⟩ ← R.whnfType hE hΓ t hty.regular | throw (.reject .notSort)
  pure ⟨l, hred.conv hty⟩

def ensureForall (R : RecS E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (hty : E[Γ] ⊢ e : t) :
    M ((t₁ : Expr ζ ℓ n) × {t' : Expr ζ ℓ (n + 1) // E[Γ] ⊢ e : .forallE t₁ t'}) := do
  let ⟨.forallE t₁ t', hred⟩ ← R.whnfType hE hΓ t hty.regular | throw (.reject .notForall)
  pure ⟨t₁, t', hred.conv hty⟩

def infer (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → M {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .var v => pure ⟨Γ.get v, hΓ.var v⟩
  | .sort l => pure ⟨.sort (.succ l), .sortDF⟩
  | .const η ls =>
    pure ⟨(E.get η).constType{ls}.wkClosed,
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype⟩
  | .ind η s ls ps is => do
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← seqLtM fun p hlt =>
      R.checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨his⟩ ← seqLtM fun i hlt =>
      R.checkAgainst hE hΓ (is i) ((E.get η).block.indexType ls s ps is i)
        (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
    pure ⟨.sort (E.get η).block.level{ls},
      .indDF hps his⟩
  | .ctor η s c ls ps fds recFds => do
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← seqLtM fun p hlt =>
      R.checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨hfds⟩ ← seqLtM fun f hlt =>
      R.checkAgainst hE hΓ (fds f)
        (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)
        ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps hlt).left⟩
    let ⟨hrecFds⟩ ← seqM fun f =>
      R.checkAgainst hE hΓ (recFds f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f)
        ((hB.ctors s c).recursiveFieldExpr rfl f hΓ hps hfds)
    pure ⟨.ind η s ls ps fun index => ((E.get η).block.ctors s c).targetIndex ls ps fds index,
      .ctorDF hps hfds hrecFds
        (fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hfds g))
        (fun f => ((hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hfds).choose_spec)
        ((hE.entryWF η).ctorType s c hps hfds)⟩
  | .recr η s ls l ps ms mins is maj => do
    let ⟨hrec⟩ ← guardProofOr ((E.get η).block.RecAllowed l) (.reject .recursorLevel)
    have hB := (hE.entryWF η).block
    let ⟨hps⟩ ← seqLtM fun p hlt =>
      R.checkAgainst hE hΓ (ps p) ((E.get η).block.paramType ls ps p)
        (Inductive.paramType_isType hB p hlt)
    let ⟨hms⟩ ← seqM fun t =>
      R.checkAgainst hE hΓ (ms t) ((E.get η).block.motiveType η ls ps l t)
        (Inductive.motiveType_congr hB hps).left
    let ⟨hmins⟩ ← seqM fun t => seqM fun c =>
      R.checkAgainst hE hΓ (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)
        (Inductive.caseFnType_congr hB hps hms).left
    let ⟨his⟩ ← seqLtM fun i hlt =>
      R.checkAgainst hE hΓ (is i) ((E.get η).block.indexType ls s ps is i)
        (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
    let ⟨hmaj⟩ ← R.checkAgainst hE hΓ maj (.ind η s ls ps is) ⟨_, .indDF hps his⟩
    pure ⟨Inductive.motiveResult (ms s) is maj,
      .recrDF hrec hps hms hmins his hmaj
        (hB.motiveResult_congr hΓ hps hms his hmaj)⟩
  | .quot _ l α r => do
    let ⟨hα⟩ ← R.checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← R.checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    pure ⟨.sort (.max .one l), .quotDF hα hr⟩
  | .quotMk η l α r e => do
    let ⟨hα⟩ ← R.checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← R.checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨he⟩ ← R.checkAgainst hE hΓ e α ⟨_, hα⟩
    pure ⟨.quot η l α r, .quotMkDF hα hr he⟩
  | .quotLift η l₁ l₂ α r β f h a => do
    let ⟨hα⟩ ← R.checkAgainst hE hΓ α (.sort l₁) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← R.checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨hβ⟩ ← R.checkAgainst hE hΓ β (.sort l₂) ⟨_, .sortDF⟩
    have hβwk : E[Γ.snoc α] ⊢ β.wk : .sort l₂ := hβ.wk α
    let ⟨hf⟩ ← R.checkAgainst hE hΓ f (.forallE α β.wk) ⟨_, .forallEDF hα hβwk hβwk⟩
    let ⟨hcompat⟩ ← R.checkAgainst hE hΓ h (Quot.compatType (E.get η).eqHead l₂ α r β f)
      (Quot.compatType_isType (hE.eqBlock η) hα hr hβ hf)
    let ⟨ha⟩ ← R.checkAgainst hE hΓ a (.quot η l₁ α r) ⟨_, .quotDF hα hr⟩
    pure ⟨β, .quotLiftDF hα hr hβ hf hcompat ha⟩
  | .quotInd η l α r β f e => do
    let ⟨hα⟩ ← R.checkAgainst hE hΓ α (.sort l) ⟨_, .sortDF⟩
    let ⟨hr⟩ ← R.checkAgainst hE hΓ r (Quot.relType α) ⟨_, Quot.relType_congr hα⟩
    let ⟨hβ⟩ ← R.checkAgainst hE hΓ β (Quot.motiveType η l α r) (Quot.motiveType_isType hα hr)
    let ⟨hf⟩ ← R.checkAgainst hE hΓ f (Quot.minorType η l α r β)
      (Quot.minorType_isType hα hr hβ)
    let ⟨he⟩ ← R.checkAgainst hE hΓ e (.quot η l α r) ⟨_, .quotDF hα hr⟩
    pure ⟨.app β e, .quotIndDF hα hr hβ hf he
      (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩
  | .app e e₁ => do
    let ⟨_, hfn⟩ ← R.infer hE hΓ e
    let ⟨t, t', hpi⟩ ← R.ensureForall hE hΓ hfn
    let ⟨t₁, harg⟩ ← R.infer hE hΓ e₁
    have hinv : E[Γ] ⊢ t typ ∧ E[Γ.snoc t] ⊢ t' typ :=
      have ⟨_, hty⟩ := hpi.regular
      hty.forallE_inv
    let ⟨hconv⟩ ← R.checkTypeEq hE hΓ t₁ t harg.regular hinv.1
    pure ⟨t'.inst e₁, (by
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hinv
      exact .appDF ht ht' hpi (hconv.conv harg) (ht'.inst_congr (hconv.conv harg)))⟩
  | .lam t e' => do
    let ⟨l, ht⟩ ← R.checkIsType hE hΓ t
    let ⟨t', he'⟩ ← R.infer hE (hΓ.snoc ⟨l, ht⟩) e'
    pure ⟨.forallE t t',
      have ⟨_, ht'⟩ := he'.regular
      .lamDF ht ht' ht' he' he'⟩
  | .forallE t t' => do
    let ⟨l, ht⟩ ← R.checkIsType hE hΓ t
    let ⟨l₁, ht'⟩ ← R.checkIsType hE (hΓ.snoc ⟨l, ht⟩) t'
    pure ⟨.sort (.imax l l₁), .forallEDF ht ht' ht'⟩
  | .letE t v e' => do
    let ⟨l, ht⟩ ← R.checkIsType hE hΓ t
    let ⟨hv⟩ ← R.checkAgainst hE hΓ v t ⟨l, ht⟩
    let ⟨r, hb⟩ ← R.infer hE hΓ (e'.inst v)
    pure ⟨r,
      have ⟨_, hr⟩ := hb.regular
      (Defeq.zeta ht hv hr hb).left⟩

def checkIsType (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    M {l : Level ℓ // E[Γ] ⊢ t : .sort l} := do
  let ⟨_, hts⟩ ← R.infer hE hΓ t
  R.ensureSort hE hΓ hts

def checkAgainst (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t₁ typ) :
    M (PLift (E[Γ] ⊢ e : t₁)) := do
  let ⟨t₂, he⟩ ← R.infer hE hΓ e
  let ⟨hconv⟩ ← R.checkTypeEq hE hΓ t₂ t₁ he.regular ht
  pure ⟨hconv.conv he⟩

def inferTyped (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → M {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .var v => fun _ => pure ⟨Γ.get v, hΓ.var v⟩
  | .sort l => fun _ => pure ⟨.sort (.succ l), .sortDF⟩
  | .const η ls => fun _ =>
    pure ⟨(E.get η).constType{ls}.wkClosed,
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      .constDF htype⟩
  | .ind η _ ls _ _ => fun he => pure ⟨.sort (E.get η).block.level{ls}, UniqTyFrom.typed UniqTyFrom.ind he⟩
  | .ctor η s c ls ps fds _ => fun he =>
    pure ⟨.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds), UniqTyFrom.typed UniqTyFrom.ctor he⟩
  | .recr _ s _ _ _ ms _ is maj => fun he =>
    pure ⟨Inductive.motiveResult (ms s) is maj, UniqTyFrom.typed UniqTyFrom.recr he⟩
  | .quot _ l _ _ => fun he => pure ⟨.sort (.max .one l), UniqTyFrom.typed UniqTyFrom.quot he⟩
  | .quotMk η l α r _ => fun he => pure ⟨.quot η l α r, UniqTyFrom.typed UniqTyFrom.quotMk he⟩
  | .quotLift _ _ _ _ _ β _ _ _ => fun he => pure ⟨β, UniqTyFrom.typed UniqTyFrom.quotLift he⟩
  | .quotInd _ _ _ _ β _ a => fun he => pure ⟨.app β a, UniqTyFrom.typed UniqTyFrom.quotInd he⟩
  | .app f a => fun he => do
    let ⟨_, hf⟩ ← R.inferTyped hE hΓ f
      (have ⟨_, h⟩ := he; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    let ⟨_, t', hpi⟩ ← R.ensureForall hE hΓ hf
    pure ⟨t'.inst a, by
      have ⟨_, h⟩ := he
      have ⟨_, _, hf', ha, _⟩ := h.app_inv
      have ⟨hdom, _, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' hpi)
      exact UniqTyFrom.typed (UniqTyFrom.app rfl hE hΓ (fun h => Defeq.uniqTy hE hΓ hpi h)
        (hdom.conv ha)) he⟩
  | .lam t b => fun he => do
    have ht : E[Γ] ⊢ t typ :=
      have ⟨_, h⟩ := he
      have ⟨_, _, _, hT⟩ := h.lam_inv
      have ⟨_, hpi⟩ := hT.right
      hpi.forallE_inv.1
    let ⟨tb, hb⟩ ← R.inferTyped hE (hΓ.snoc ht) b
      (have ⟨_, h⟩ := he; have ⟨_, _, hb, _⟩ := h.lam_inv; ⟨_, hb⟩)
    pure ⟨.forallE t tb, by
      have ⟨_, ht⟩ := ht
      have ⟨_, htb⟩ := hb.regular
      exact .lamDF ht htb htb hb hb⟩
  | .forallE t t' => fun he => do
    let ⟨l, ht⟩ ← R.sortOf hE hΓ t
      (have ⟨_, h⟩ := he; have ⟨_, _, ht, _⟩ := h.forallE_ty_inv; ⟨_, ht⟩)
    let ⟨l₁, ht'⟩ ← R.sortOf hE (hΓ.snoc ⟨l, ht⟩) t'
      (have ⟨_, h⟩ := he; have ⟨_, _, _, ht', _⟩ := h.forallE_ty_inv; ⟨_, ht'⟩)
    pure ⟨.sort (.imax l l₁), .forallEDF ht ht' ht'⟩
  | .letE _ v b => fun he => do
    let ⟨r, hb⟩ ← R.inferTyped hE hΓ (b.inst v)
      (have ⟨_, h⟩ := he; have ⟨_, _, _, hb, _⟩ := h.letE_inv; ⟨_, hb⟩)
    pure ⟨r, by
      have ⟨_, h⟩ := he
      have ⟨_, ⟨_, ht⟩, hv, _, _⟩ := h.letE_inv
      have ⟨_, hr⟩ := hb.regular
      exact (Defeq.zeta ht hv hr hb).left⟩

def sortOf (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    M {l : Level ℓ // E[Γ] ⊢ t : .sort l} := do
  let ⟨_, hts⟩ ← R.inferTyped hE hΓ t (have ⟨_, h⟩ := ht; ⟨_, h⟩)
  R.ensureSort hE hΓ hts

def checkTyped (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e t₁ : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e : t) (ht : E[Γ] ⊢ t₁ typ) :
    M (PLift (E[Γ] ⊢ e : t₁)) := do
  let ⟨t₂, h⟩ ← R.inferTyped hE hΓ e he
  let ⟨hconv⟩ ← R.checkTypeEq hE hΓ t₂ t₁ h.regular ht
  pure ⟨hconv.conv h⟩

def isDefEqTyped (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : ∃ t, E[Γ] ⊢ e₂ : t) :
    M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  if let .ok ⟨heq⟩ := deq? e₁ e₂ then return ⟨heq ▸ he₁⟩
  let ⟨h₂⟩ ← R.checkTyped hE hΓ e₂ t he₂ he₁.regular
  R.isDefEq hE hΓ t e₁ e₂ he₁ h₂

def checkTypeEq (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (ht₁ : E[Γ] ⊢ t₁ typ) :
    M (PLift (E[Γ] ⊢ t ≡ t₁ typ)) :=
  match deq? t t₁ with
  | .ok ⟨he⟩ =>
    pure ⟨have ⟨_, htu⟩ := ht; he ▸ .ofDefEq htu⟩
  | .error _ =>
    do
    let r₀ ← attempt (R.whnfType hE hΓ t ht)
    let r₁ ← attempt (R.whnfType hE hΓ t₁ ht₁)
    match r₀, r₁ with
    | some ⟨.sort l, hred⟩, some ⟨.sort l₁, hred₁⟩ => do
      let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
      pure ⟨by subst hl; exact hred.trans hred₁.symm⟩
    | some ⟨.forallE t₂ t₂', hred⟩, some ⟨.forallE t₃ t₃', hred₁⟩ => do
      have hinv : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ t₂' typ :=
        have ⟨_, hpi⟩ := hred.right
        hpi.forallE_inv
      have hinv₁ : E[Γ] ⊢ t₃ typ ∧ E[Γ.snoc t₃] ⊢ t₃' typ :=
        have ⟨_, hpi⟩ := hred₁.right
        hpi.forallE_inv
      let ⟨hpi⟩ ← R.isForallEq hE hΓ t₂ t₃ t₂' t₃' hinv hinv₁
      pure ⟨hred.trans (hpi.trans hred₁.symm)⟩
    | _, _ => do
      let ⟨l, htl⟩ ← R.sortOf hE hΓ t ht
      let ⟨l₁, htl₁⟩ ← R.sortOf hE hΓ t₁ ht₁
      let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
      let ⟨hc⟩ ← R.isDefEq hE hΓ (.sort l) t t₁ htl (hl ▸ htl₁)
      pure ⟨.ofDefEq hc⟩

def isForallEq (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n) (t₁' t₂' : Expr ζ ℓ (n + 1)) (ht₁ : E[Γ] ⊢ t₁ typ ∧ E[Γ.snoc t₁] ⊢ t₁' typ) (ht₂ : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ t₂' typ) :
    M (PLift (E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ)) := do
  let ⟨hdom⟩ ← R.checkTypeEq hE hΓ t₁ t₂ ht₁.1 ht₂.1
  have hcod₂ : E[Γ.snoc t₁] ⊢ t₂' typ :=
    have ⟨u, hcl⟩ := ht₂.2
    ⟨u, Defeq.snocConvTy hdom.symm hcl⟩
  let ⟨hcod⟩ ← R.checkTypeEq hE (hΓ.snoc ht₁.1) t₁' t₂' ht₁.2 hcod₂
  pure ⟨TypeEq.forallE_congr hdom hcod⟩

def isDefEq (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  if let .ok ⟨heq⟩ := deq? e₁ e₂ then return ⟨heq ▸ he₁⟩
  let ⟨l, ht⟩ ← R.sortOf hE hΓ t he₁.regular
  if hzero : l = .zero then
    return ⟨by
      subst hzero
      exact .proofIrrel ht he₁ he₂⟩
  let ⟨e₃, hstep₁⟩ ← R.whnf hE hΓ e₁ ⟨_, he₁⟩
  let ⟨e₄, hstep₂⟩ ← R.whnf hE hΓ e₂ ⟨_, he₂⟩
  have he₃ := (hstep₁ he₁).right
  have he₄ := (hstep₂ he₂).right
  let ⟨hc⟩ ←
    (do let ⟨h⟩ ← liftE <| deq? e₃ e₄; pure ⟨h ▸ he₃⟩) <|>
    R.isDefEqCore hE hΓ t e₃ e₄ he₃ he₄ <|>
    R.isDefEqEta hE hΓ t e₄ he₄ e₃ he₃ <|>
    (do let ⟨h⟩ ← R.isDefEqEta hE hΓ t e₃ he₃ e₄ he₄; pure ⟨h.symm⟩) <|>
    R.isDefEqStruct hE hΓ t e₄ he₄ e₃ he₃ <|>
    (do let ⟨h⟩ ← R.isDefEqStruct hE hΓ t e₃ he₃ e₄ he₄; pure ⟨h.symm⟩) <|>
    R.isDefEqUnitLike hE hΓ t e₃ e₄ he₃ he₄ <|>
    (do let ⟨h⟩ ← liftE <| deqR? e₃ e₄; pure ⟨h ▸ he₃⟩)
  pure ⟨(hstep₁ he₁).trans (hc.trans (hstep₂ he₂).symm)⟩

def whnf (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e₁ : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e₁ : t) :
    M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t} := do
  let ⟨e₂, hr₁⟩ ← R.whnfCore e₁
  have h₁ {t} (h : E[Γ] ⊢ e₁ : t) : E[Γ] ⊢ e₁ ≡ e₂ : t := WHRedS.defeq hE hΓ hr₁ h
  have he₂ : ∃ t, E[Γ] ⊢ e₂ : t := have ⟨_, h⟩ := he; ⟨_, (h₁ h).right⟩
  let some ⟨e₃, h₂⟩ ← attempt (R.whnfStep hE hΓ e₂ he₂)
    | return ⟨e₂, h₁⟩
  let ⟨e₄, hr₂⟩ ← R.whnfCore e₃
  have h₃ {t} (h : E[Γ] ⊢ e₂ : t) : E[Γ] ⊢ e₂ ≡ e₄ : t :=
    (h₂ h).trans (WHRedS.defeq hE hΓ hr₂ (h₂ h).right)
  if deqR? e₂ e₄ matches .ok _ then return ⟨e₂, h₁⟩
  let ⟨e₅, h₄⟩ ← R.whnf hE hΓ e₄ (have ⟨_, h⟩ := he₂; ⟨_, (h₃ h).right⟩)
  pure ⟨e₅, fun h => (h₁ h).trans ((h₃ (h₁ h).right).trans (h₄ (h₃ (h₁ h).right).right))⟩

def whnfStep (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  | .app f₁ a => fun he => do
    let ⟨f₂, hr⟩ ← R.whnf hE hΓ f₁
      (have ⟨_, h⟩ := he; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    if deqR? f₁ f₂ matches .ok _ then throw (.reject .notDefEq)
    pure ⟨.app f₂ a, fun h => (Frame.app a).plug_defeq hr h⟩
  | .recr η s ls l ps ms mins is maj₁ => fun he =>
    R.kLikeStep hE hΓ (.recr η s ls l ps ms mins is maj₁) he <|> do
      have hmaj : E[Γ] ⊢ maj₁ : .ind η s ls ps is :=
        have ⟨_, h⟩ := he
        (Defeq.recr_typed hE h).2.2.2.2.2
      let ⟨maj₂, hm⟩ ← R.whnf hE hΓ maj₁ ⟨_, hmaj⟩
      let ⟨maj₃, hη⟩ ←
        (do
          if (E.get η).block.level{ls} = .zero then throw (.reject .notDefEq)
          liftE <| etaStruct hE hΓ η s ls ps is maj₂ (hm hmaj).right) <|>
        pure ⟨maj₂, (hm hmaj).right⟩
      if deqR? maj₁ maj₃ matches .ok _ then throw (.reject .notDefEq)
      have hmajor := (hm hmaj).trans hη
      pure ⟨.recr η s ls l ps ms mins is maj₃,
        fun h => (Frame.recr η s ls l ps ms mins is).plug_defeq (hmajor.retype hE hΓ) h⟩
  | .quotLift η l₁ l₂ α r β f h a₁ => fun he => do
    let ⟨a₂, hr⟩ ← R.whnf hE hΓ a₁
      (have ⟨_, hq⟩ := he
       have ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := hq.quotLift_prem
       ⟨_, ha.right⟩)
    if deq? a₁ a₂ matches .ok _ then throw (.reject .notDefEq)
    pure ⟨.quotLift η l₁ l₂ α r β f h a₂,
      fun hq => (Frame.quotLift η l₁ l₂ α r β f h).plug_defeq hr hq⟩
  | .quotInd η l α r β f a₁ => fun he => do
    let ⟨a₂, hr⟩ ← R.whnf hE hΓ a₁
      (have ⟨_, hq⟩ := he
       have ⟨_, _, _, _, _, _, _, _, _, ha, _, _⟩ := hq.quotInd_prem
       ⟨_, ha.right⟩)
    if deq? a₁ a₂ matches .ok _ then throw (.reject .notDefEq)
    pure ⟨.quotInd η l α r β f a₂,
      fun hq => (Frame.quotInd η l α r β f).plug_defeq hr hq⟩
  | _ => fun _ => throw (.reject .notDefEq)

def isDefEqStruct (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₂ : Expr ζ ℓ n) (he₂ : E[Γ] ⊢ e₂ : t) :
    (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  | .ctor η s c ls ps fds recFds => fun he₁ => do
    have hT := UniqTyFrom.ctor he₁
    let ⟨e₃, hη⟩ ← liftE <| etaStruct hE hΓ η s ls ps _ e₂ (hT.symm.conv he₂)
    let ⟨hc⟩ ← R.isDefEqCore hE hΓ t (.ctor η s c ls ps fds recFds) e₃ he₁ (hT.conv hη.right)
    pure ⟨hc.trans (hT.conv hη).symm⟩
  | _ => fun _ => throw (.reject .notDefEq)

def isDefEqEta (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₂ : Expr ζ ℓ n) (he₂ : E[Γ] ⊢ e₂ : t) :
    (e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  | .lam t₂ b => fun he₁ => do
    if e₂ matches .lam .. then throw (.reject .notDefEq)
    let ⟨_, hfn⟩ ← R.inferTyped hE hΓ e₂ ⟨_, he₂⟩
    let ⟨t₃, t₃', hpi⟩ ← R.ensureForall hE hΓ hfn
    have heta : E[Γ] ⊢ .lam t₃ (.app e₂.wk (.var (Fin.last n))) ≡ e₂ : .forallE t₃ t₃' := by
      have ⟨_, htype⟩ := hpi.regular
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := htype.forallE_inv
      exact Defeq.eta ht ht' (by simpa [Expr.wk] using ht.wk t₃)
        (by simpa [Expr.wk] using hpi.wk t₃) hpi
    have hT := Defeq.uniqTy hE hΓ he₂ hpi
    let ⟨hlam⟩ ← R.isDefEq hE hΓ (.forallE t₃ t₃') (.lam t₂ b)
      (.lam t₃ (.app e₂.wk (.var (Fin.last n)))) (hT.conv he₁) heta.left
    pure ⟨hT.symm.conv (hlam.trans heta)⟩
  | _ => fun _ => throw (.reject .notDefEq)

def isDefEqUnitLike (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  let ⟨.ind (ι := ι) η s ls ps is, ht⟩ ← R.whnfType hE hΓ t he₁.regular
    | throw (.reject .notDefEq)
  let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
  let c : Fin (ι.nctors s) := ⟨0, by omega⟩
  let ⟨hs⟩ ← guardProofOr ((E.get η).block.IsStructure s c) (.reject .notDefEq)
  let ⟨hf⟩ ← guardProofOr ((ι.ctors s c).nfields = 0) (.reject .notDefEq)
  have hfields : IsEmpty (Fin (ι.ctors s c).nfields) := by
    rw [hf]
    infer_instance
  pure ⟨have ⟨_, hind⟩ := ht.right
    ht.symm.conv (unit_like_eta hs hfields hE hΓ (Defeq.ind_typed hE hind).1
      (ht.conv he₁) (ht.conv he₂))⟩

def kLikeStep (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → M {e₂ : Expr ζ ℓ n // ∀ {t}, E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t}
  | .recr (ι := ι) η s ls l ps ms mins is maj => fun he => do
    unless ι.nsorts = 1 do throw (.reject .notDefEq)
    let ⟨hp⟩ ← guardProofOr ((E.get η).block.level = .zero) (.reject .notDefEq)
    let ⟨hc⟩ ← guardProofOr (ι.nctors s = 1) (.reject .notDefEq)
    let c : Fin (ι.nctors s) := ⟨0, by omega⟩
    let ⟨hf⟩ ← guardProofOr ((ι.ctors s c).nfields = 0) (.reject .notDefEq)
    let ⟨hr⟩ ← guardProofOr ((ι.ctors s c).nrecFields = 0) (.reject .notDefEq)
    let fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n := fun f => by omega
    let recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n := fun f => by omega
    have hrecr := have ⟨_, h⟩ := he; Defeq.recr_typed hE h
    have ⟨_, hps, _, _, his, hmaj⟩ := hrecr
    have hfields : IsEmpty (Fin (ι.ctors s c).nfields) := by
      rw [hf]
      infer_instance
    have hrecFields : IsEmpty (Fin (ι.ctors s c).nrecFields) := by
      rw [hr]
      infer_instance
    have hctor : E[Γ] ⊢ .ctor η s c ls ps fds recFds :
        .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i :=
      Defeq.nullaryCtor (hE.entryWF η).block hfields hrecFields hps
    let ⟨hidx⟩ ← R.checkTypeEq hE hΓ
      (.ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i)
      (.ind η s ls ps is) hctor.regular ⟨_, .indDF hps his⟩
    have hprop : E[Γ] ⊢ .ind η s ls ps is : .prop := by
      have hind := Defeq.indDF hps his
      rwa [hp] at hind
    pure ⟨_, fun h => WHRed.klike_defeq hE hΓ hprop hmaj (hidx.conv hctor) h⟩
  | _ => fun _ => throw (.reject .notDefEq)

def isDefEqCore (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    (e e₁ : Expr ζ ℓ n) → E[Γ] ⊢ e : t → E[Γ] ⊢ e₁ : t → M (PLift (E[Γ] ⊢ e ≡ e₁ : t))
  | .sort l₁, .sort l₂ => fun he _ => do
    let ⟨hl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    pure ⟨by subst hl; exact Defeq.retype hE hΓ .sortDF he⟩
  | .forallE t₂ t₂', .forallE t₃ t₃' => fun he he₁ => do
    let ⟨hpi⟩ ← R.isForallEq hE hΓ t₂ t₃ t₂' t₃' he.forallE_inv he₁.forallE_inv
    pure ⟨by
      have ⟨_, hpi⟩ := hpi.sort_uniq hE hΓ
      exact Defeq.retype hE hΓ hpi he⟩
  | .lam t₂ b, .lam t₃ b₁ => fun he he₁ => do
    have ht₂ : E[Γ] ⊢ t₂ typ :=
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    have ht₃ : E[Γ] ⊢ t₃ typ :=
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he₁
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    let ⟨hdom⟩ ← R.checkTypeEq hE hΓ t₂ t₃ ht₂ ht₃
    let ⟨tb, hb⟩ ← R.inferTyped hE (hΓ.snoc ht₂) b
      (have ⟨_, _, hb, _⟩ := Defeq.lam_inv he; ⟨_, hb⟩)
    let ⟨hbEq⟩ ← R.isDefEqTyped hE (hΓ.snoc ht₂) tb b b₁ hb
      (have ⟨_, _, hb₁, _⟩ := Defeq.lam_inv he₁; ⟨_, Defeq.snocConvTy hdom.symm hb₁⟩)
    pure ⟨by
      have ⟨_, hdom_sort⟩ := hdom.sort_uniq hE hΓ
      have ⟨_, htb⟩ := hb.regular
      exact Defeq.retype hE hΓ
        (.lamDF hdom_sort htb (hdom_sort.snocConv htb) hbEq (hdom_sort.snocConv hbEq)) he⟩
  | .const (kind := kind) (nlevels := nlevels) η ls,
      .const (kind := kind₁) (nlevels := nlevels₁) η₁ ls₁ => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (kind = kind₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (nlevels = nlevels₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    let ⟨hls⟩ ← liftE <| lsEq? ls ls₁
    pure ⟨by subst hls; exact he⟩
  | .ind η s ls ps is, .ind η₁ s₁ ls₁ ps₁ is₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← liftE (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨hls⟩ ← liftE <| lsEq? ls ls₁
    have he₁' : E[Γ] ⊢ .ind η s ls ps₁ is₁ : t := by subst hls; exact he₁
    have ⟨hpsl, hisl⟩ := Defeq.ind_typed hE he
    have ⟨hpsr, hisr⟩ := Defeq.ind_typed hE he₁'
    let ⟨hps⟩ ← seqM fun p =>
      R.isDefEqTyped hE hΓ ((E.get η).block.paramType ls ps p) (ps p) (ps₁ p)
        (hpsl p) ⟨_, hpsr p⟩
    let ⟨his⟩ ← seqM fun i =>
      R.isDefEqTyped hE hΓ ((E.get η).block.indexType ls s ps is i) (is i) (is₁ i)
        (hisl i) ⟨_, hisr i⟩
    pure ⟨by subst hls; exact Defeq.retype hE hΓ (.indDF hps his) he⟩
  | .ctor η s c ls ps fds recFds, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← liftE (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (c = c₁) (.reject .notDefEq)
    let ⟨hls⟩ ← liftE <| lsEq? ls ls₁
    have he₁' : E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ : t := by subst hls; exact he₁
    have ⟨hpsl, hfdsl, hrecFdsl⟩ := Defeq.ctor_typed hE he
    have ⟨hpsr, hfdsr, hrecFdsr⟩ := Defeq.ctor_typed hE he₁'
    let ⟨hps⟩ ← seqM fun p =>
      R.isDefEqTyped hE hΓ ((E.get η).block.paramType ls ps p) (ps p) (ps₁ p)
        (hpsl p) ⟨_, hpsr p⟩
    let ⟨hfds⟩ ← seqM fun f =>
      R.isDefEqTyped hE hΓ
        (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)
        (fds f) (fds₁ f) (hfdsl f) ⟨_, hfdsr f⟩
    let ⟨hrecFds⟩ ← seqM fun f =>
      R.isDefEqTyped hE hΓ
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f)
        (recFds f) (recFds₁ f) (hrecFdsl f) ⟨_, hrecFdsr f⟩
    pure ⟨by
      subst hls
      have hi := (hE.entryWF η).block
      exact Defeq.retype hE hΓ
        (.ctorDF hps hfds hrecFds
          (fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hps (fun g _ => hfds g))
          (fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hps hfds).choose_spec)
          ((hE.entryWF η).ctorType s c hps hfds)) he⟩
  | .recr η s ls l ps ms mins is maj, .recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← liftE (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨hls⟩ ← liftE <| lsEq? ls ls₁
    have he₁' : E[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ : t := by subst hl hls; exact he₁
    have ⟨hrec, hpsl, hmsl, hminsl, hisl, hmajl⟩ := Defeq.recr_typed hE he
    have ⟨_, hpsr, hmsr, hminsr, hisr, hmajr⟩ := Defeq.recr_typed hE he₁'
    let ⟨hps⟩ ← seqM fun p =>
      R.isDefEqTyped hE hΓ ((E.get η).block.paramType ls ps p) (ps p) (ps₁ p)
        (hpsl p) ⟨_, hpsr p⟩
    let ⟨hms⟩ ← seqM fun t =>
      R.isDefEqTyped hE hΓ ((E.get η).block.motiveType η ls ps l t) (ms t) (ms₁ t)
        (hmsl t) ⟨_, hmsr t⟩
    let ⟨hmins⟩ ← seqM fun t => seqM fun c =>
      R.isDefEqTyped hE hΓ ((E.get η).block.caseFnType η ls ps ms t c)
        (mins t c) (mins₁ t c) (hminsl t c) ⟨_, hminsr t c⟩
    let ⟨his⟩ ← seqM fun i =>
      R.isDefEqTyped hE hΓ ((E.get η).block.indexType ls s ps is i) (is i) (is₁ i)
        (hisl i) ⟨_, hisr i⟩
    let ⟨hmaj⟩ ← R.isDefEqTyped hE hΓ (.ind η s ls ps is) maj maj₁ hmajl ⟨_, hmajr⟩
    pure ⟨by
      subst hl hls
      exact Defeq.retype hE hΓ
        (.recrDF hrec hps hms hmins his hmaj
          ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hmaj)) he⟩
  | .quot η l₁ α r, .quot η₁ l₂ α₁ r₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have ⟨hαl, hrl⟩ := Defeq.quot_formation_inv he
    have ⟨hαr, hrr⟩ := Defeq.quot_formation_inv he₁
    let ⟨hα⟩ ← R.isDefEqTyped hE hΓ (.sort l₁) α α₁ hαl ⟨_, hαr⟩
    let ⟨hr⟩ ← R.isDefEqTyped hE hΓ (Quot.relType α) r r₁ hrl ⟨_, hrr⟩
    pure ⟨Defeq.retype hE hΓ (.quotDF hα hr) he⟩
  | .quotMk η l₁ α r a, .quotMk η₁ l₂ α₁ r₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have ⟨hαl, hrl, hal⟩ := Defeq.quotMk_typed he
    have ⟨hαr, hrr, har⟩ := Defeq.quotMk_typed he₁
    let ⟨hα⟩ ← R.isDefEqTyped hE hΓ (.sort l₁) α α₁ hαl ⟨_, hαr⟩
    let ⟨hr⟩ ← R.isDefEqTyped hE hΓ (Quot.relType α) r r₁ hrl ⟨_, hrr⟩
    let ⟨ha⟩ ← R.isDefEqTyped hE hΓ α a a₁ hal ⟨_, har⟩
    pure ⟨Defeq.retype hE hΓ (.quotMkDF hα hr ha) he⟩
  | .quotLift η l₁ l₂ α r β f h a, .quotLift η₁ l₁' l₂' α₁ r₁ β₁ f₁ h₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l₁ = l₁') (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (l₂ = l₂') (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have ⟨hαl, hrl, hβl, hfl, hhl, hal⟩ := Defeq.quotLift_typed (EnvWF.eqBlock η hE) he
    have ⟨hαr, hrr, hβr, hfr, hhr, har⟩ := Defeq.quotLift_typed (EnvWF.eqBlock η hE) he₁
    let ⟨hα⟩ ← R.isDefEqTyped hE hΓ (.sort l₁) α α₁ hαl ⟨_, hαr⟩
    let ⟨hr⟩ ← R.isDefEqTyped hE hΓ (Quot.relType α) r r₁ hrl ⟨_, hrr⟩
    let ⟨hβ⟩ ← R.isDefEqTyped hE hΓ (.sort l₂) β β₁ hβl ⟨_, hβr⟩
    let ⟨hf⟩ ← R.isDefEqTyped hE hΓ (.forallE α β.wk) f f₁ hfl ⟨_, hfr⟩
    let ⟨hh⟩ ← R.checkTyped hE hΓ h (Quot.compatType (E.get η).eqHead l₂ α r β f) ⟨_, hhl⟩
      (Quot.compatType_isType (hE.eqBlock η) hαl hrl hβl hfl)
    let ⟨hcompat⟩ ← R.isDefEqTyped hE hΓ (Quot.compatType (E.get η).eqHead l₂ α r β f) h h₁
      hh ⟨_, hhr⟩
    let ⟨ha⟩ ← R.isDefEqTyped hE hΓ (.quot η l₁ α r) a a₁ hal ⟨_, har⟩
    pure ⟨Defeq.retype hE hΓ (.quotLiftDF hα hr hβ hf hcompat ha) he⟩
  | .quotInd η l₁ α r β f a, .quotInd η₁ l₂ α₁ r₁ β₁ f₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have ⟨hαl, hrl, hβl, hfl, hal⟩ := Defeq.quotInd_typed he
    have ⟨hαr, hrr, hβr, hfr, har⟩ := Defeq.quotInd_typed he₁
    let ⟨hα⟩ ← R.isDefEqTyped hE hΓ (.sort l₁) α α₁ hαl ⟨_, hαr⟩
    let ⟨hr⟩ ← R.isDefEqTyped hE hΓ (Quot.relType α) r r₁ hrl ⟨_, hrr⟩
    let ⟨hβ⟩ ← R.isDefEqTyped hE hΓ (Quot.motiveType η l₁ α r) β β₁ hβl ⟨_, hβr⟩
    let ⟨hfm⟩ ← R.checkTyped hE hΓ f (Quot.minorType η l₁ α r β) ⟨_, hfl⟩
      (Quot.minorType_isType hαl hrl hβl)
    let ⟨hf⟩ ← R.isDefEqTyped hE hΓ (Quot.minorType η l₁ α r β) f f₁ hfm ⟨_, hfr⟩
    let ⟨ha⟩ ← R.isDefEqTyped hE hΓ (.quot η l₁ α r) a a₁ hal ⟨_, har⟩
    pure ⟨Defeq.retype hE hΓ
      (.quotIndDF hα hr hβ hf ha
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ ha .sortDF)) he⟩
  | .app f a, .app f₁ a₁ => fun he he₁ => do
    let ⟨_, hfn⟩ ← R.inferTyped hE hΓ f
      (have ⟨_, _, hf, _⟩ := he.app_inv; ⟨_, hf⟩)
    let ⟨t₂, t₂', hpi⟩ ← R.ensureForall hE hΓ hfn
    let ⟨hfeq⟩ ← R.isDefEqTyped hE hΓ (.forallE t₂ t₂') f f₁ hpi
      (have ⟨_, _, hf, _⟩ := he₁.app_inv; ⟨_, hf⟩)
    have ha : E[Γ] ⊢ a : t₂ :=
      have ⟨_, _, hf, ha, _⟩ := he.app_inv
      have ⟨hdom, _, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf hpi)
      hdom.conv ha
    let ⟨haeq⟩ ← R.isDefEqTyped hE hΓ t₂ a a₁ ha
      (have ⟨_, _, _, ha, _⟩ := he₁.app_inv; ⟨_, ha⟩)
    pure ⟨by
      have ⟨_, hty⟩ := hpi.regular
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
      exact Defeq.retype hE hΓ (.appDF ht ht' hfeq haeq (ht'.inst_congr haeq)) he⟩
  | _, _ => fun _ _ => throw (.reject .notDefEq)

/-- One unfolding of the recursive calls; each call spends one unit of the budget. The calls
below are a function of `()`, so that `recS k` is built one level at a time. -/
def RecS.step (R : Unit → RecS E ℓ) : RecS E ℓ where
  whnfCore := fun {_n} e₁ => tickThen (EraseProof.ProgModel.SlowW.whnfCoreStep (R ()) e₁)
  whnfType := fun {_n _Γ} hE hΓ t₁ ht => tickThen (EraseProof.ProgModel.SlowW.whnfType (R ()) hE hΓ t₁ ht)
  ensureSort := fun {_n _Γ} hE hΓ {e t} hty => tickThen (EraseProof.ProgModel.SlowW.ensureSort (R ()) hE hΓ hty)
  ensureForall := fun {_n _Γ} hE hΓ {e t} hty => tickThen (EraseProof.ProgModel.SlowW.ensureForall (R ()) hE hΓ hty)
  infer := fun hE {_n _Γ} hΓ e => tickThen (EraseProof.ProgModel.SlowW.infer (R ()) hE hΓ e)
  checkIsType := fun hE {_n _Γ} hΓ t => tickThen (EraseProof.ProgModel.SlowW.checkIsType (R ()) hE hΓ t)
  checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => tickThen (EraseProof.ProgModel.SlowW.checkAgainst (R ()) hE hΓ e t₁ ht)
  inferTyped := fun hE {_n _Γ} hΓ e he => tickThen (EraseProof.ProgModel.SlowW.inferTyped (R ()) hE hΓ e he)
  sortOf := fun hE {_n _Γ} hΓ t ht => tickThen (EraseProof.ProgModel.SlowW.sortOf (R ()) hE hΓ t ht)
  checkTyped := fun hE {_n _Γ} hΓ e t₁ he ht => tickThen (EraseProof.ProgModel.SlowW.checkTyped (R ()) hE hΓ e t₁ he ht)
  isDefEqTyped := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => tickThen (EraseProof.ProgModel.SlowW.isDefEqTyped (R ()) hE hΓ t e₁ e₂ he₁ he₂)
  checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => tickThen (EraseProof.ProgModel.SlowW.checkTypeEq (R ()) hE hΓ t t₁ ht ht₁)
  isForallEq := fun hE {_n _Γ} hΓ t₁ t₂ t₁' t₂' ht₁ ht₂ => tickThen (EraseProof.ProgModel.SlowW.isForallEq (R ()) hE hΓ t₁ t₂ t₁' t₂' ht₁ ht₂)
  isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => tickThen (EraseProof.ProgModel.SlowW.isDefEq (R ()) hE hΓ t e₁ e₂ he₁ he₂)
  whnf := fun hE {_n _Γ} hΓ e₁ he => tickThen (EraseProof.ProgModel.SlowW.whnf (R ()) hE hΓ e₁ he)
  whnfStep := fun hE {_n _Γ} hΓ e₁ h => tickThen (EraseProof.ProgModel.SlowW.whnfStep (R ()) hE hΓ e₁ h)
  isDefEqStruct := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => tickThen (EraseProof.ProgModel.SlowW.isDefEqStruct (R ()) hE hΓ t e₂ he₂ e₁ h)
  isDefEqEta := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => tickThen (EraseProof.ProgModel.SlowW.isDefEqEta (R ()) hE hΓ t e₂ he₂ e₁ h)
  isDefEqUnitLike := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => tickThen (EraseProof.ProgModel.SlowW.isDefEqUnitLike (R ()) hE hΓ t e₁ e₂ he₁ he₂)
  kLikeStep := fun hE {_n _Γ} hΓ e₁ h => tickThen (EraseProof.ProgModel.SlowW.kLikeStep (R ()) hE hΓ e₁ h)
  isDefEqCore := fun hE {_n _Γ} hΓ t e e₁ h h₁ => tickThen (EraseProof.ProgModel.SlowW.isDefEqCore (R ()) hE hΓ t e e₁ h h₁)

/-- The record that fails everywhere. -/
def RecS.bot : RecS E ℓ := by
  constructor <;> intros <;> exact throw .internal

/-- The stateful checker with `k` levels of recursive calls. -/
def recS : Nat → RecS E ℓ
  | 0 => RecS.bot
  | k + 1 => RecS.step fun _ => recS k

/-- A run with the budget `W`. -/
def run {α : Type} (W : Nat) (x : M α) : Except Failure α :=
  match EStateM.run x W with
  | EStateM.Result.ok a _ => Except.ok a
  | EStateM.Result.error e _ => Except.error e

/-- **The checker with the budget `W` per top-level call** and `d` levels of recursive calls, as a
record of `SlowF`. -/
def recW (W d : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ where
  whnfCore := fun {_n} e₁ => run W ((recS d).whnfCore e₁)
  whnfType := fun {_n _Γ} hE hΓ t₁ ht => run W ((recS d).whnfType hE hΓ t₁ ht)
  ensureSort := fun {_n _Γ} hE hΓ {e t} hty => run W ((recS d).ensureSort hE hΓ hty)
  ensureForall := fun {_n _Γ} hE hΓ {e t} hty => run W ((recS d).ensureForall hE hΓ hty)
  infer := fun hE {_n _Γ} hΓ e => run W ((recS d).infer hE hΓ e)
  checkIsType := fun hE {_n _Γ} hΓ t => run W ((recS d).checkIsType hE hΓ t)
  checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => run W ((recS d).checkAgainst hE hΓ e t₁ ht)
  inferTyped := fun hE {_n _Γ} hΓ e he => run W ((recS d).inferTyped hE hΓ e he)
  sortOf := fun hE {_n _Γ} hΓ t ht => run W ((recS d).sortOf hE hΓ t ht)
  checkTyped := fun hE {_n _Γ} hΓ e t₁ he ht => run W ((recS d).checkTyped hE hΓ e t₁ he ht)
  isDefEqTyped := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recS d).isDefEqTyped hE hΓ t e₁ e₂ he₁ he₂)
  checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => run W ((recS d).checkTypeEq hE hΓ t t₁ ht ht₁)
  isForallEq := fun hE {_n _Γ} hΓ t₁ t₂ t₁' t₂' ht₁ ht₂ => run W ((recS d).isForallEq hE hΓ t₁ t₂ t₁' t₂' ht₁ ht₂)
  isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recS d).isDefEq hE hΓ t e₁ e₂ he₁ he₂)
  whnf := fun hE {_n _Γ} hΓ e₁ he => run W ((recS d).whnf hE hΓ e₁ he)
  whnfStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recS d).whnfStep hE hΓ e₁ h)
  isDefEqStruct := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recS d).isDefEqStruct hE hΓ t e₂ he₂ e₁ h)
  isDefEqEta := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recS d).isDefEqEta hE hΓ t e₂ he₂ e₁ h)
  isDefEqUnitLike := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recS d).isDefEqUnitLike hE hΓ t e₁ e₂ he₁ he₂)
  kLikeStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recS d).kLikeStep hE hΓ e₁ h)
  isDefEqCore := fun hE {_n _Γ} hΓ t e e₁ h h₁ => run W ((recS d).isDefEqCore hE hΓ t e e₁ h h₁)

/-- A definition's entry: its type is a type and its value has that type. -/
def checkDef (R : RecS E ℓ) (hE : EnvWF E) (t v : Expr ζ ℓ 0) :
    M (PLift (E[.nil] ⊢ t typ ∧ E[.nil] ⊢ v : t)) := do
  let ⟨l, ht⟩ ← R.checkIsType hE ctxWF_nil t
  let ⟨hv⟩ ← R.checkAgainst hE ctxWF_nil v t ⟨l, ht⟩
  pure ⟨⟨l, ht⟩, hv⟩

/-- An axiom's entry (and an opaque one's type): its type is a type. -/
def checkTy (R : RecS E ℓ) (hE : EnvWF E) (t : Expr ζ ℓ 0) :
    M (PLift (E[.nil] ⊢ t typ)) := do
  let ⟨l, ht⟩ ← R.checkIsType hE ctxWF_nil t
  pure ⟨⟨l, ht⟩⟩

/-- A term is a type in `Γ`. -/
def checkIsTypeP (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) : M (PLift (E[Γ] ⊢ t typ)) := do
  let ⟨l, ht⟩ ← R.checkIsType hE hΓ t
  pure ⟨⟨l, ht⟩⟩

/-- A term has a given type (itself checked to be a type) in `Γ`. -/
def checkTypedP (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (e t : Expr ζ ℓ n) : M (PLift (E[Γ] ⊢ e : t)) := do
  let ⟨l, ht⟩ ← R.checkIsType hE hΓ t
  R.checkAgainst hE hΓ e t ⟨l, ht⟩

/-- A closed term has a type. -/
def inferClosed (R : RecS E ℓ) (hE : EnvWF E) (e : Expr ζ ℓ 0) :
    M (PLift (∃ T, E[.nil] ⊢ e : T)) := do
  let ⟨T, h⟩ ← R.infer hE ctxWF_nil e
  pure ⟨⟨T, h⟩⟩

/-- The budget of a top-level call at the parameter `k` of the checks: `30 · k` calls. -/
def workOf (k : Nat) : Nat := 30 * k

/-- `SlowW` with `k` levels of recursive calls, as `SlowF.recF k`, and the budget `workOf k` per
top-level call. -/
def recK (k : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ := recW (workOf k) k

/-- The offset of the parameter that selects the work-bounded checker. -/
def wOff : Nat := 2 ^ 20

end EraseProof.ProgModel.SlowW
