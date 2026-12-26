import LcnfProof.ProgModel.EnvBuild

/-!
# A conversion step by an equation table

The kernel runs of `buildEnv` over `divS`'s program (`DivRepl.lean`, `DivR0`–`DivR3`) cost most
on theorems whose checks need `Nat.beq (succ a) (succ b) ≡ Nat.beq a b` or
`Nat.ble (succ a) (succ b) ≡ Nat.ble a b` on variables: the checker `SlowF` unfolds `Nat.beq`,
`Nat.ble` (compiled by `Nat.brecOn`, a `_f` function and a matcher) on both sides and compares the
stuck terms. The checker that the runs evaluate is
`EraseProof.ProgModel.SlowW.recSel k` (`LcnfProof/ProgModel/SlowLit.lean:213`), at `k = 300`
the knot `SlowF.recF 300` (`LcnfProof/ProgModel/SlowF.lean:754`) of `SlowF.Rec.step`; its
conversion is `SlowF.isDefEq` (`LcnfProof/ProgModel/SlowF.lean:407`).

Here:

* `Eqn E ℓ`: a definitional equality `E[Γ₀] ⊢ lhs ≡ rhs : T` with pattern variables `Γ₀`;
  `Eqn.map`: its transport along a prefix of environments (`Defeq.map`).
* `useEqn`: an instance of an equation at a term `e₁` of `Γ`: an assignment of the pattern
  variables read off `e₁` (`assign`, a heuristic), the syntactic check `lhs[σ] = e₁`, the check
  of `σ` against `Γ₀` by the checker, and `Defeq.substitution`.
* `stepX tbl`: `SlowF.Rec.step` with the conversion `isDefEqX tbl`: an equation of `tbl` that
  applies to one side rewrites it, and the conversion continues with the rewritten side; otherwise
  `SlowF.isDefEq`. `recFX tbl k`: the knot.
* `mkEqn2`: an equation of arity 2 from two closed terms `fun x y => l`, `fun x y => r`
  (translated by `trAny`), checked once by the checker `SlowW.recSel k` in the context
  `x : A, y : B` (the soundness of every table entry is its derivation `Eqn.h`).

Results carry their derivations, as in `SlowF`: acceptance by the extended checker gives the
typing judgements directly (no comparison with `SlowF` is needed).

Counterpart: the Lean kernel's `Nat` extensions of lean4#14977 (`Nat.beq`, `Nat.ble` on literals
by GMP) are the closest; this step works on variables, by equations checked once. Metalean: none.
-/

open Lean Metalean Metalean.Checker.Slow

namespace EraseProof.MachineEnv.EqnStep

open EraseProof.ProgModel.SlowF EraseProof.ProgModel.Gen

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-! ## Equations -/

/-- **A definitional equality with pattern variables** `Γ₀`. -/
structure Eqn (E : Env ζ) (ℓ : Nat) where
  m : Nat
  Γ₀ : Ctx ζ ℓ 0 m
  lhs : Expr ζ ℓ m
  rhs : Expr ζ ℓ m
  T : Expr ζ ℓ m
  h : E[Γ₀] ⊢ lhs ≡ rhs : T

/-- The transport of an equation along a prefix of environments. -/
def Eqn.map {ζ₂ : Sigs} {E₂ : Env ζ₂} (pre : E.as ⟶ E₂.as) (q : Eqn E ℓ) : Eqn E₂ ℓ :=
  ⟨q.m, q.Γ₀.map pre.sigs, q.lhs.map pre.sigs, q.rhs.map pre.sigs, q.T.map pre.sigs,
    q.h.map pre⟩

/-- The pairs (pattern variable, subterm) read off a term along a pattern: through applications
and constructor fields; elsewhere nothing. A heuristic: `useEqn` checks the result. -/
def collect {m n : Nat} : Expr ζ ℓ m → Expr ζ ℓ n → List (Var m × Expr ζ ℓ n)
  | .var v, e => [(v, e)]
  | .app f a, .app f' a' => collect f f' ++ collect a a'
  | .ctor (ι := ι) _ s c _ _ fds recFds, .ctor (ι := ι') _ s' c' _ _ fds' recFds' =>
    (List.finRange (ι.ctors s c).nfields).flatMap (fun i =>
      if h : i.val < (ι'.ctors s' c').nfields then collect (fds i) (fds' ⟨i.val, h⟩) else []) ++
    (List.finRange (ι.ctors s c).nrecFields).flatMap (fun i =>
      if h : i.val < (ι'.ctors s' c').nrecFields then
        collect (recFds i) (recFds' ⟨i.val, h⟩) else [])
  | _, _ => []

/-- The value of a pattern variable in the pairs. -/
def lookupV {m n : Nat} (L : List (Var m × Expr ζ ℓ n)) (v : Var m) : Option (Expr ζ ℓ n) :=
  (L.find? (fun p => p.1 == v)).map (·.2)

/-- An assignment of all pattern variables, read off `e` along the pattern `p`. -/
def assign {m n : Nat} (p : Expr ζ ℓ m) (e : Expr ζ ℓ n) : Option (Subst ζ ℓ m n) :=
  let L := collect p e
  if h : ∀ v : Var m, (lookupV L v).isSome = true then
    some fun v => (lookupV L v).get (h v)
  else none

/-- **An instance of an equation at `e₁`**: `e₁ ≡ rhs[σ]` at `e₁`'s type `t`. -/
def useEqn (R : Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (q : Eqn E ℓ) (t e₁ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) :
    Except Frontend.Failure {e' : Expr ζ ℓ n // E[Γ] ⊢ e₁ ≡ e' : t} := do
  let some σ := assign q.lhs e₁ | throw (.reject .notDefEq)
  let ⟨heq⟩ ← deq? (q.lhs.subst σ) e₁
  let ⟨hσ⟩ ← seqM (P := fun v => E[Γ] ⊢ σ v : (q.Γ₀.get v).subst σ)
    fun v => checkTypedP R hE hΓ (σ v) ((q.Γ₀.get v).subst σ)
  have h : E[Γ] ⊢ e₁ ≡ q.rhs.subst σ : q.T.subst σ := heq ▸ q.h.substitution hσ
  pure ⟨q.rhs.subst σ, Defeq.retype hE hΓ h he₁⟩

/-- The first equation of the table that applies to `e₁`. -/
def useTbl (R : Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t e₁ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) :
    List (Eqn E ℓ) → Except Frontend.Failure {e' : Expr ζ ℓ n // E[Γ] ⊢ e₁ ≡ e' : t}
  | [] => throw (.reject .notDefEq)
  | q :: tbl =>
    match useEqn R hE hΓ q t e₁ he₁ with
    | .ok r => .ok r
    | .error _ => useTbl R hE hΓ t e₁ he₁ tbl

/-! ## The extended conversion -/

/-- One β-step at the head of an application spine. -/
def betaStep : {n : Nat} → (e : Expr ζ ℓ n) → Option {e' : Expr ζ ℓ n // E ⊢ e ⤳* e'}
  | _, .app (.lam _ b) a => some ⟨b.inst a, Relation.ReflTransGen.single .beta⟩
  | _, .app f a =>
    match betaStep f with
    | some ⟨f', h⟩ => some ⟨.app f' a, WHRedS.frame (.app a) h⟩
    | none => none
  | _, _ => none

/-- **The conversion with the table**: after `SlowF.isDefEq`'s syntactic and proof-irrelevance
checks, an equation that applies to `e₁` (else to `e₂`) rewrites it and the conversion continues
with the rewritten side; else a β-step at the head of `e₁` (else of `e₂`), and the conversion
continues; else, for two recursor applications, first the congruence `SlowF.isDefEqCore` without
reduction (so that an equation applies to the major premises before `whnf` unfolds them); then
`SlowF.isDefEq`. -/
def isDefEqX (tbl : List (Eqn E ℓ)) (R : Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n) (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Except Frontend.Failure (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  if let .ok ⟨heq⟩ := deq? e₁ e₂ then return ⟨heq ▸ he₁⟩
  let ⟨l, ht⟩ ← R.sortOf hE hΓ t he₁.regular
  if hzero : l = .zero then
    return ⟨by
      subst hzero
      exact .proofIrrel ht he₁ he₂⟩
  match useTbl R hE hΓ t e₁ he₁ tbl with
  | .ok ⟨e', h⟩ => do
    let ⟨h'⟩ ← R.isDefEq hE hΓ t e' e₂ h.right he₂
    pure ⟨h.trans h'⟩
  | .error _ =>
    match useTbl R hE hΓ t e₂ he₂ tbl with
    | .ok ⟨e', h⟩ => do
      let ⟨h'⟩ ← R.isDefEq hE hΓ t e₁ e' he₁ h.right
      pure ⟨h'.trans h.symm⟩
    | .error _ =>
      match betaStep (E := E) e₁ with
      | some ⟨e', hr⟩ => do
        have h := WHRedS.defeq hE hΓ hr he₁
        let ⟨h'⟩ ← R.isDefEq hE hΓ t e' e₂ h.right he₂
        pure ⟨h.trans h'⟩
      | none =>
        match betaStep (E := E) e₂ with
        | some ⟨e', hr⟩ => do
          have h := WHRedS.defeq hE hΓ hr he₂
          let ⟨h'⟩ ← R.isDefEq hE hΓ t e₁ e' he₁ h.right
          pure ⟨h'.trans h.symm⟩
        | none =>
          if e₁ matches .recr .. then
            if e₂ matches .recr .. then
              EraseProof.ProgModel.SlowF.isDefEqCore R hE hΓ t e₁ e₂ he₁ he₂ <|>
                EraseProof.ProgModel.SlowF.isDefEq R hE hΓ t e₁ e₂ he₁ he₂
            else EraseProof.ProgModel.SlowF.isDefEq R hE hΓ t e₁ e₂ he₁ he₂
          else EraseProof.ProgModel.SlowF.isDefEq R hE hΓ t e₁ e₂ he₁ he₂

/-- β-steps at the head, at most `k`. -/
def betaN (E : Env ζ) (k : Nat) {n : Nat} (e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  match k with
  | 0 => e
  | k + 1 =>
    match betaStep (E := E) e with
    | some ⟨e', _⟩ => betaN E k e'
    | none => e

/-- Whether a term is a sort or a Π-type. -/
def sortOrPi {n : Nat} : Expr ζ ℓ n → Bool
  | .sort _ | .forallE _ _ => true
  | _ => false

/-- **The type comparison with the table**: when neither side is a sort or a Π-type after
β-steps at the head, the conversion `R.isDefEq` at their common sort first (without `whnf`, so
that `isDefEqX` sees them); otherwise, or when it fails, `SlowF.checkTypeEq`. -/
def checkTypeEqX (R : Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (t t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (ht₁ : E[Γ] ⊢ t₁ typ) :
    Except Frontend.Failure (PLift (E[Γ] ⊢ t ≡ t₁ typ)) :=
  if sortOrPi (betaN E 8 t) || sortOrPi (betaN E 8 t₁) then
    EraseProof.ProgModel.SlowF.checkTypeEq R hE hΓ t t₁ ht ht₁
  else
    (do
      let ⟨l, htl⟩ ← R.sortOf hE hΓ t ht
      let ⟨l₁, htl₁⟩ ← R.sortOf hE hΓ t₁ ht₁
      let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
      let ⟨hc⟩ ← R.isDefEq hE hΓ (.sort l) t t₁ htl (hl ▸ htl₁)
      pure ⟨.ofDefEq hc⟩) <|>
    EraseProof.ProgModel.SlowF.checkTypeEq R hE hΓ t t₁ ht ht₁

/-- `SlowF.Rec.step` with the conversion `isDefEqX tbl`. -/
def stepX (tbl : List (Eqn E ℓ)) (R : Rec E ℓ) : Rec E ℓ :=
  { R.step with isDefEq := isDefEqX tbl R, checkTypeEq := checkTypeEqX R }

/-- The checker with `k` levels of recursive calls and the table `tbl`. -/
def recFX (tbl : List (Eqn E ℓ)) : Nat → Rec E ℓ
  | 0 => Rec.bot
  | k + 1 => stepX tbl (recFX tbl k)

/-! ## Equations of arity 2, checked once -/

/-- The bodies of a closed term `fun (x : A) (y : B) => b`. -/
def lam2? : Expr ζ ℓ 0 → Option (Expr ζ ℓ 0 × Expr ζ ℓ 1 × Expr ζ ℓ 2)
  | .lam A (.lam B b) => some (A, B, b)
  | _ => none

/-- **An equation of arity 2**, from the closed terms `fun x y => l` and `fun x y => r` (same
binder types): checked by the checker `R` in the context `x : A, y : B`. -/
def mkEqn2 (R : Rec E ℓ) (hE : EnvWF E) (L R' : Expr ζ ℓ 0) : Except Frontend.Failure (Eqn E ℓ) := do
  let some (A, B, l) := lam2? L | throw (.reject .notDefEq)
  let some (A', B', r) := lam2? R' | throw (.reject .notDefEq)
  let ⟨_⟩ ← deq? A A'
  let ⟨_⟩ ← deq? B B'
  let ⟨_, hA⟩ ← R.checkIsType hE ctxWF_nil A
  have hΓ1 : E[(Ctx.nil : Ctx ζ ℓ 0 0).snoc A] ⊢ ok := (ctxWF_nil (E := E) (ℓ := ℓ)).snoc ⟨_, hA⟩
  let ⟨_, hB⟩ ← R.checkIsType hE hΓ1 B
  have hΓ2 : E[((Ctx.nil : Ctx ζ ℓ 0 0).snoc A).snoc B] ⊢ ok := hΓ1.snoc ⟨_, hB⟩
  let ⟨T, hl⟩ ← R.infer hE hΓ2 l
  let ⟨_, hr⟩ ← R.infer hE hΓ2 r
  let ⟨h⟩ ← R.isDefEqTyped hE hΓ2 T l r hl ⟨_, hr⟩
  pure ⟨2, ((Ctx.nil : Ctx ζ ℓ 0 0).snoc A).snoc B, l, r, T, h⟩

end EraseProof.MachineEnv.EqnStep
