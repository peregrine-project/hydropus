import LcnfProof.ProgModel.SlowW
import EraseProof.Spec

/-!
# The checkers with a rule for unary literals

Metalean's translation of a Nat literal `k` is the unary term `natLitM ηNat k` (`Nat.succ`
applied `k` times to `Nat.zero`), and the checkers `SlowF` and `SlowW` type it by `k` nested
recursive calls (the constructor case of `infer` checks its recursive field through the record of
the next level). With these checkers the fuel of a declaration that holds a literal must grow with
the literal.

`natFast? e` recognizes a term that is syntactically `natLitM ηNat k`, for the head `ηNat` of `e`
when its signature is `natSig`, and types it by `natLitM_typedL` (induction on `k`, `ctorDF` along
the chain); the recognition is one syntactic comparison (`exprEqB`), with no recursive call of the
checker. The conversion of two terms that hold the same literal (the type `OfNat Nat 5000` of
`instOfNatNat 5000` against the expected one) needs the same: `SlowF`'s syntactic test `deq?`
compares to depth `1000`, so `typeEqFast?` and `defEqFast?` compare to depth `eqFuel = 2^20`
first. `stepL` and `RecS.stepL` are `SlowF.Rec.step` and `SlowW.RecS.step` with these rules in front
of `infer`, `checkTypeEq` and `isDefEq`; `recFL k` and `recSL k` tie their knots as `recF k` and `recS k`. The results carry
their derivations, so no soundness proof is needed beyond `natLitM_typedL`.

`recSel` selects the checker by the parameter: `SlowF.recF k` for
`k < wOff`, `SlowW.recK (k - wOff)` for `wOff ≤ k < lOff`, and their literal versions at the same
offsets above `lOff`.
-/

open Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel.SlowW

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- The unary literal is typed at its inductive type (`ctorDF` along the chain), at every level
count. -/
theorem natLitM_typedL {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (ηNat : Metalean.Head ζ (.inductive natSig)) :
    ∀ k, E[Γ] ⊢ natLitM ηNat k : .ind ηNat 0 ![] ![] ![] := by
  have hind : E[Γ] ⊢ (.ind ηNat 0 ![] ![] ![] : Metalean.Expr ζ ℓ n) :
      .sort ((E.get ηNat).block.level{![]}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  intro k
  induction k with
  | zero =>
    have h := Defeq.ctorDF (η := ηNat) (s := 0) (c := 0) (ls := ![]) (ps₁ := ![]) (ps₂ := ![])
      (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![])
      (fieldLevels := fun f => f.elim0) (recFieldLevels := fun f => f.elim0) (Γ := Γ)
      (fun p => p.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
      (fun f => f.elim0) (by convert hind using 2)
    convert h using 2 <;> rfl
  | succ k ih =>
    have hr : ((E.get ηNat).block.ctors 0 1).recursiveFieldExpr ηNat ![] ![] ![] 0 =
        (.ind ηNat 0 ![] ![] ![] : Metalean.Expr ζ ℓ n) := by
      simp only [Metalean.Ctor.recursiveFieldExpr, Metalean.RecField.instantiatedType,
        Metalean.RecField.instantiatedTelescope]
      change Metalean.Expr.ind ηNat 0 ![] _ _ = _
      congr 1
      funext i
      exact i.elim0
    have h := Defeq.ctorDF (E := E) (η := ηNat) (s := 0) (c := 1) (ls := ![]) (ps₁ := ![]) (ps₂ := ![])
      (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![natLitM ηNat k]) (recFds₂ := ![natLitM ηNat k])
      (fieldLevels := fun f => f.elim0)
      (recFieldLevels := fun _ => (E.get ηNat).block.level{![]}) (Γ := Γ)
      (fun p => p.elim0) (fun f => f.elim0)
      (fun f => by
        obtain rfl : f = 0 := Subsingleton.elim _ _
        rw [hr]; exact ih)
      (fun f => f.elim0)
      (fun f => by
        obtain rfl : f = 0 := Subsingleton.elim _ _
        rw [hr]; exact hind)
      (by convert hind using 2)
    convert h using 2 <;> rfl

/-- The head of a successor term whose inductive has the signature `natSig`. The comparison
`ι = natSig` (derived `DecidableEq`, which compares the signatures' function fields) comes after
checks of numbers: no level, no parameter, one sort, a constructor with no field and one recursive
field. The kernel reduces these directly; the derived comparison of two signatures that agree on
their counts (`Bool` against `Nat`) it does not reduce, so the checks keep such terms away from
it. -/
def natHead? {n : Nat} : Metalean.Expr ζ ℓ n → Option (Metalean.Head ζ (.inductive natSig))
  | .ctor (ι := ι) η s c _ _ _ _ =>
    if ι.nlevels = 0 ∧ ι.nparams = 0 ∧ ι.nsorts = 1 ∧ (ι.ctors s c).nfields = 0 ∧
        (ι.ctors s c).nrecFields = 1 then
      if h : ι = natSig then some (h ▸ η) else none
    else none
  | _ => none

/-- The number of constructors along the first recursive field (a guess for the literal; the
comparison of `natFast?` decides). -/
def chainLen {n : Nat} : Metalean.Expr ζ ℓ n → Nat
  | .ctor (ι := ι) _ s c _ _ _ recFds =>
    if h : 0 < (ι.ctors s c).nrecFields then chainLen (recFds ⟨0, h⟩) + 1 else 0
  | _ => 0

/-- **The rule for unary literals**: a term that is syntactically `natLitM ηNat k` is typed at
`ηNat`'s type, with no recursive call of the checker. -/
def natFast? {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (e : Metalean.Expr ζ ℓ n) :
    Option {t : Metalean.Expr ζ ℓ n // E[Γ] ⊢ e : t} :=
  match natHead? e with
  | some ηN =>
    let k := chainLen e
    if he : EraseProof.ProgModel.exprEqB (k + 2) e (natLitM ηN k) = true then
      some ⟨_, by rw [EraseProof.ProgModel.exprEqB_sound _ he]; exact natLitM_typedL ηN k⟩
    else none
  | none => none

/-- The fuel of the syntactic comparisons of `stepL` (a bound on the depth of the compared terms,
independent of the program: `2^20`; `SlowF`'s `deq?` uses `1000`, below the depth of a unary
literal `5000`). -/
def eqFuel : Nat := 2 ^ 20

/-- Syntactic equality of two types, as `SlowF.checkTypeEq`'s first rule, at `eqFuel`. -/
def typeEqFast? {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (t t₁ : Metalean.Expr ζ ℓ n)
    (ht : E[Γ] ⊢ t typ) : Option (PLift (E[Γ] ⊢ t ≡ t₁ typ)) :=
  if h : EraseProof.ProgModel.exprEqB eqFuel t t₁ = true then
    some ⟨have ⟨_, htu⟩ := ht; (EraseProof.ProgModel.exprEqB_sound _ h) ▸ .ofDefEq htu⟩
  else none

/-- Syntactic equality of two terms, as `SlowF.isDefEq`'s first rule, at `eqFuel`. -/
def defEqFast? {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (t e₁ e₂ : Metalean.Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) : Option (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) :=
  if h : EraseProof.ProgModel.exprEqB eqFuel e₁ e₂ = true then
    some ⟨(EraseProof.ProgModel.exprEqB_sound _ h) ▸ he₁⟩
  else none

/-! ## `SlowF` with the rule -/

/-- `SlowF.Rec.step` with the rule for unary literals in front of `infer`. -/
def stepL (R : EraseProof.ProgModel.SlowF.Rec E ℓ) : EraseProof.ProgModel.SlowF.Rec E ℓ :=
  { R.step with
    infer := fun hE {_n Γ} hΓ e =>
      match natFast? (E := E) (Γ := Γ) e with
      | some r => .ok r
      | none => EraseProof.ProgModel.SlowF.infer R hE hΓ e
    checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ =>
      match typeEqFast? (E := E) t t₁ ht with
      | some r => .ok r
      | none => EraseProof.ProgModel.SlowF.checkTypeEq R hE hΓ t t₁ ht ht₁
    isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ =>
      match defEqFast? (E := E) t e₁ e₂ he₁ with
      | some r => .ok r
      | none => EraseProof.ProgModel.SlowF.isDefEq R hE hΓ t e₁ e₂ he₁ he₂ }

/-- `SlowF.recF` with the rule for unary literals. -/
def recFL : Nat → EraseProof.ProgModel.SlowF.Rec E ℓ
  | 0 => EraseProof.ProgModel.SlowF.Rec.bot
  | k + 1 => stepL (recFL k)

/-! ## `SlowW` with the rule -/

/-- `RecS.step` with the rule for unary literals in front of `infer` (the rule spends one call). -/
def RecS.stepL (R : Unit → RecS E ℓ) : RecS E ℓ :=
  { RecS.step R with
    infer := fun hE {_n Γ} hΓ e =>
      match natFast? (E := E) (Γ := Γ) e with
      | some r => tickThen (pure r)
      | none => tickThen (EraseProof.ProgModel.SlowW.infer (R ()) hE hΓ e)
    checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ =>
      match typeEqFast? (E := E) t t₁ ht with
      | some r => tickThen (pure r)
      | none => tickThen (EraseProof.ProgModel.SlowW.checkTypeEq (R ()) hE hΓ t t₁ ht ht₁)
    isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ =>
      match defEqFast? (E := E) t e₁ e₂ he₁ with
      | some r => tickThen (pure r)
      | none => tickThen (EraseProof.ProgModel.SlowW.isDefEq (R ()) hE hΓ t e₁ e₂ he₁ he₂) }

/-- `recS` with the rule for unary literals. -/
def recSL : Nat → RecS E ℓ
  | 0 => RecS.bot
  | k + 1 => RecS.stepL fun _ => recSL k

/-- `recW` over `recSL`. -/
def recWL (W d : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ where
  whnfCore := fun {_n} e₁ => run W ((recSL d).whnfCore e₁)
  whnfType := fun {_n _Γ} hE hΓ t₁ ht => run W ((recSL d).whnfType hE hΓ t₁ ht)
  ensureSort := fun {_n _Γ} hE hΓ {e t} hty => run W ((recSL d).ensureSort hE hΓ hty)
  ensureForall := fun {_n _Γ} hE hΓ {e t} hty => run W ((recSL d).ensureForall hE hΓ hty)
  infer := fun hE {_n _Γ} hΓ e => run W ((recSL d).infer hE hΓ e)
  checkIsType := fun hE {_n _Γ} hΓ t => run W ((recSL d).checkIsType hE hΓ t)
  checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => run W ((recSL d).checkAgainst hE hΓ e t₁ ht)
  inferTyped := fun hE {_n _Γ} hΓ e he => run W ((recSL d).inferTyped hE hΓ e he)
  sortOf := fun hE {_n _Γ} hΓ t ht => run W ((recSL d).sortOf hE hΓ t ht)
  checkTyped := fun hE {_n _Γ} hΓ e t₁ he ht => run W ((recSL d).checkTyped hE hΓ e t₁ he ht)
  isDefEqTyped := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSL d).isDefEqTyped hE hΓ t e₁ e₂ he₁ he₂)
  checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => run W ((recSL d).checkTypeEq hE hΓ t t₁ ht ht₁)
  isForallEq := fun hE {_n _Γ} hΓ t₁ t₂ t₁' t₂' ht₁ ht₂ => run W ((recSL d).isForallEq hE hΓ t₁ t₂ t₁' t₂' ht₁ ht₂)
  isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSL d).isDefEq hE hΓ t e₁ e₂ he₁ he₂)
  whnf := fun hE {_n _Γ} hΓ e₁ he => run W ((recSL d).whnf hE hΓ e₁ he)
  whnfStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recSL d).whnfStep hE hΓ e₁ h)
  isDefEqStruct := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recSL d).isDefEqStruct hE hΓ t e₂ he₂ e₁ h)
  isDefEqEta := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recSL d).isDefEqEta hE hΓ t e₂ he₂ e₁ h)
  isDefEqUnitLike := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSL d).isDefEqUnitLike hE hΓ t e₁ e₂ he₁ he₂)
  kLikeStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recSL d).kLikeStep hE hΓ e₁ h)
  isDefEqCore := fun hE {_n _Γ} hΓ t e e₁ h h₁ => run W ((recSL d).isDefEqCore hE hΓ t e e₁ h h₁)

/-- `recK` with the rule for unary literals. -/
def recKL (k : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ := recWL (workOf k) k

/-! ## The selection -/

/-- The offset of the parameter that selects the checkers with the rule for unary literals. -/
def lOff : Nat := 2 ^ 21

/-- **The checker of the front checks at the parameter `k`**: `SlowF.recF k` for `k < wOff`; the
work-bounded `recK (k - wOff)` for `wOff ≤ k < lOff`; `recFL (k - lOff)` and
`recKL (k - lOff - wOff)` at the same offsets above `lOff`. For evaluation in
the kernel `k < wOff` is preferable where the fuel suffices: the kernel shares the repeated calls of
`SlowF`, not those of `SlowW`, whose state differs at each call. -/
def recSel (k : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ :=
  if k < wOff then EraseProof.ProgModel.SlowF.recF k
  else if k < lOff then recK (k - wOff)
  else if k - lOff < wOff then recFL (k - lOff)
  else recKL (k - lOff - wOff)

end EraseProof.ProgModel.SlowW
