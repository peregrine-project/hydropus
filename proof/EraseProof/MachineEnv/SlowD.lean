import LcnfProof.ProgModel.SlowLit

/-!
# The checker with lazy unfolding

`SlowF` and `SlowW` compare two terms by their full weak head normal forms: `isDefEq` unfolds every definition at the head of
both sides, also where the two sides are the same function at convertible arguments. For `(x - y) / y` against
`Nat.div (x - y) y` this unfolds `Nat.div` down to a stuck recursor on both sides, and the comparison of the two recursors
starts the same work for each part (`Nat.div_eq_ite`: not decided with a budget of 90000 calls).

`isDefEqD` puts the two rules of Lean's kernel in front (`lazy_delta_reduction`):

* two terms with the same head and the same number of arguments are compared argument by argument first (`sameHead`);
* otherwise the definition that is newer in the environment is unfolded, by one δ step and the β, ζ and ι steps after it
  (`unfold?`), and the comparison goes on. A definition mentions only older ones, so the position in the environment orders the
  definitions as the kernel's heights do.

Where neither side has a definition at its head, the comparison is `SlowW.isDefEq`. The functions return derivations, as in
`SlowF`, so there is no soundness proof. `recD k` is the checker with `k` levels of calls and the budget `workOf k`.

Counterpart: Lean's kernel, `type_checker::lazy_delta_reduction`.
-/

open Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel.SlowD

open EraseProof.ProgModel.SlowF (deqR?)
open EraseProof.ProgModel.SlowW

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- The position of the definition at the head of an application (`0`: the newest). -/
def defHead? {n : Nat} : Expr ζ ℓ n → Option Nat
  | .app f _ => defHead? f
  | .const (kind := .def) η _ => some (hidx η)
  | _ => none

/-- The two terms have the same head, a constant, an inductive type, a constructor or a recursor, and as many arguments. -/
def sameHead {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .app f _, .app g _ => sameHead f g
  | .const η ls, .const η' ls' => hidx η == hidx η' && decide (List.ofFn ls = List.ofFn ls')
  | .ind η _ _ _ _, .ind η' _ _ _ _ => hidx η == hidx η'
  | .ctor η _ c _ _ _ _, .ctor η' _ c' _ _ _ _ => hidx η == hidx η' && c.val == c'.val
  | .recr η _ _ _ _ _ _ _ _, .recr η' _ _ _ _ _ _ _ _ => hidx η == hidx η'
  | _, _ => false

/-- β, ζ and ι steps at the head, without unfolding a definition. -/
def whnfB : Nat → {n : Nat} → (e₁ : Expr ζ ℓ n) → {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | 0, _, e => ⟨e, .refl⟩
  | k + 1, _, .app f a =>
    match whnfB k f with
    | ⟨.lam _ b, h⟩ =>
      let ⟨e₂, h₂⟩ := whnfB k (b.inst a)
      ⟨e₂, (WHRedS.frame (.app a) h).trans ((Relation.ReflTransGen.single .beta).trans h₂)⟩
    | ⟨f₂, h⟩ => ⟨.app f₂ a, WHRedS.frame (.app a) h⟩
  | k + 1, _, .letE _ v b =>
    let ⟨e₂, h₂⟩ := whnfB k (b.inst v)
    ⟨e₂, (Relation.ReflTransGen.single .zeta).trans h₂⟩
  | k + 1, _, .recr η s ls l ps ms mins is maj =>
    let ⟨maj₂, h⟩ := whnfB k maj
    match iotaStep E η s ls l ps ms mins is maj₂ with
    | .ok ⟨e₂, hi⟩ =>
      let ⟨e₃, h₃⟩ := whnfB k e₂
      ⟨e₃, (WHRedS.frame (.recr η s ls l ps ms mins is) h).trans ((Relation.ReflTransGen.single hi).trans h₃)⟩
    | .error _ => ⟨.recr η s ls l ps ms mins is maj, .refl⟩
  | _ + 1, _, e => ⟨e, .refl⟩

/-- One δ step at the head. -/
def delta? {n : Nat} : (e₁ : Expr ζ ℓ n) → Option {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | .app f a =>
    match delta? f with
    | some ⟨f₂, h⟩ => some ⟨.app f₂ a, WHRedS.frame (.app a) h⟩
    | none => none
  | .const (kind := .def) η ls => some ⟨(E.get η).defValue{ls}.wkClosed, .single .delta⟩
  | _ => none

/-- The depth of the β, ζ and ι steps after one unfolding. -/
def stepDepth : Nat := 256

/-- The definition at the head unfolded, with the β, ζ and ι steps after it. -/
def unfold? {n : Nat} (e₁ : Expr ζ ℓ n) : Option {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂} :=
  match delta? (E := E) e₁ with
  | some ⟨e₂, h⟩ =>
    let ⟨e₃, h₃⟩ := whnfB (E := E) stepDepth e₂
    some ⟨e₃, h.trans h₃⟩
  | none => none

/-! ## Unary literals

The unary numeral of a literal is read in a loop, one constructor at a time, so a numeral of a million constructors, which
`LitLazy` builds on demand, needs no stack. `litTyped?` types it (`natLitM_typedL`), `litCmp?` compares two of them by their
numbers. They stand in front of `infer` and `isDefEq`: a literal under a definition that is unfolded is a unary numeral also
where the literals of the declaration itself are variables. -/

/-- A numeral above this number is not read. `UInt32.size` is the literal `4294967296`: the reading is no call of the checker, so no budget ends it. The
bound is above `1114112`, the number of the code points. -/
def litReadMax : Nat := 2 ^ 21

/-- `acc` plus the number of the numeral `e` over the head with the index `i`, if it is one and at most `litReadMax`. -/
def litRead (i : Nat) {n : Nat} : Expr ζ ℓ n → Nat → Option Nat
  | .ctor (ι := ι) η' s c _ _ _ recFds, acc =>
    if litReadMax < acc then none else
    if hidx η' = i then
      if c.val = 0 then some acc
      else if h : 0 < (ι.ctors s c).nrecFields then litRead i (recFds ⟨0, h⟩) (acc + 1) else none
    else none
  | _, _ => none

theorem litRead_sound (η : Head ζ (.inductive natSig)) {n : Nat} (e : Expr ζ ℓ n) :
    ∀ {acc m : Nat}, litRead (hidx η) e acc = some m → ∃ k, m = acc + k ∧ e = natLitM η k := by
  induction e with
  | ctor η' s c ls ps fds recFds _ _ ih =>
    intro acc m h
    unfold litRead at h
    split at h
    · cases h
    split at h
    · rename_i hη
      obtain ⟨hsig, hh⟩ := hidx_inj η' η hη
      cases hsig
      cases eq_of_heq hh
      obtain rfl : s = 0 := Subsingleton.elim _ _
      split at h
      · rename_i hc
        obtain rfl : c = 0 := Fin.ext hc
        cases h
        refine ⟨0, rfl, ?_⟩
        unfold natLitM
        congr 1 <;> exact funext fun i => i.elim0
      · rename_i hc
        obtain rfl : c = 1 := Fin.ext (by have := c.isLt; change c.val < 2 at this; show c.val = 1; omega)
        split at h
        · obtain ⟨k, rfl, he⟩ := ih _ h
          refine ⟨k + 1, by omega, ?_⟩
          unfold natLitM
          congr 1
          · exact funext fun i => i.elim0
          · exact funext fun i => i.elim0
          · exact funext fun i => i.elim0
          · funext i
            obtain rfl : i = 0 := Subsingleton.elim _ _
            exact he
        · cases h
    · cases h
  | _ => intro acc m h; cases h

/-- The numeral that `e` is, if it is a successor. -/
def litOf? {n : Nat} (e : Expr ζ ℓ n) : Option {p : Head ζ (.inductive natSig) × Nat // e = natLitM p.1 p.2} :=
  match natHead? e with
  | none => none
  | some η =>
    match h : litRead (hidx η) e 0 with
    | none => none
    | some k => some ⟨(η, k), by
        obtain ⟨k', hk, he⟩ := litRead_sound η e h
        rw [Nat.zero_add] at hk
        exact hk ▸ he⟩

/-- A literal is typed at `Nat`. -/
def litTyped? {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e : Expr ζ ℓ n) : Option {t : Expr ζ ℓ n // E[Γ] ⊢ e : t} :=
  match litOf? e with
  | some ⟨(η, k), h⟩ => some ⟨_, h ▸ natLitM_typedL η k⟩
  | none => none

/-- Two literals: a proof that they are equal, or `none` if one is no literal or the numbers differ. -/
def litEq? {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Option (PLift (e₁ = e₂)) :=
  match natHead? e₁, natHead? e₂ with
  | some η, some _ =>
    let i := hidx η
    match h₁ : litRead i e₁ 0, h₂ : litRead i e₂ 0 with
    | some k₁, some k₂ =>
      if hk : k₁ = k₂ then
        some ⟨by
          obtain ⟨m₁, hm₁, he₁⟩ := litRead_sound η e₁ h₁
          obtain ⟨m₂, hm₂, he₂⟩ := litRead_sound η e₂ h₂
          obtain rfl : m₁ = m₂ := by omega
          rw [he₁, he₂]⟩
      else none
    | _, _ => none
  | _, _ => none

/-- `e` is a numeral over the head with the index `i` that `litRead` does not read to its end. -/
def litLongAt (i : Nat) {n : Nat} : Expr ζ ℓ n → Nat → Bool
  | .ctor (ι := ι) η' s c _ _ _ recFds, acc =>
    if litReadMax < acc then true else
    if hidx η' = i then
      if h : 0 < (ι.ctors s c).nrecFields then litLongAt i (recFds ⟨0, h⟩) (acc + 1) else false
    else false
  | _, _ => false

/-- A numeral of more than `litReadMax` constructors, such as that of `4294967296`. The checker takes a numeral apart one constructor at a time, far
fewer than these, so it neither types nor compares one. To see this at once matters: each part would be read again up to `litReadMax`, and the reading is
no call of the checker. -/
def litLong {n : Nat} (e : Expr ζ ℓ n) : Bool :=
  match natHead? e with
  | some η => litLongAt (hidx η) e 0
  | none => false

/-- The comparison of two terms that are successors is without hope: one is a numeral that is too long, or both are numerals, and `litEq?` has found
that their numbers differ. -/
def litClash {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Bool :=
  match natHead? e₁, natHead? e₂ with
  | some η, some _ => litLong e₁ || litLong e₂ || ((litRead (hidx η) e₁ 0).isSome && (litRead (hidx η) e₂ 0).isSome)
  | _, _ => false

/-- The unfolding steps of one comparison, with `k` of them at most; `last` compares two terms without a definition at the head.
The sort of the type is not computed again at each step. -/
def lazyD (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n)
    (last : (e₁ e₂ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₂ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))) :
    Nat → (e₁ e₂ : Expr ζ ℓ n) → E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₂ : t → M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t))
  | 0, e₁, e₂, he₁, he₂ => last e₁ e₂ he₁ he₂
  | k + 1, e₁, e₂, he₁, he₂ => do
    if let .ok ⟨heq⟩ := deqR? e₁ e₂ then return ⟨heq ▸ he₁⟩
    if sameHead e₁ e₂ then
      if let some h ← attempt (R.isDefEqCore hE hΓ t e₁ e₂ he₁ he₂) then return h
    let i := defHead? e₁
    let j := defHead? e₂
    -- the side that is unfolded: the newer definition, or both at the same definition
    let u₁ : {e : Expr ζ ℓ n // E ⊢ e₁ ⤳* e} := match i with
      | none => ⟨e₁, .refl⟩
      | some a => if j.all (a ≤ ·) then (unfold? (E := E) e₁).getD ⟨e₁, .refl⟩ else ⟨e₁, .refl⟩
    let u₂ : {e : Expr ζ ℓ n // E ⊢ e₂ ⤳* e} := match j with
      | none => ⟨e₂, .refl⟩
      | some b => if i.all (b ≤ ·) then (unfold? (E := E) e₂).getD ⟨e₂, .refl⟩ else ⟨e₂, .refl⟩
    if i.isNone && j.isNone then last e₁ e₂ he₁ he₂ else
    tick
    have h := WHRedS.defeq hE hΓ u₁.2 he₁
    have h' := WHRedS.defeq hE hΓ u₂.2 he₂
    let ⟨hc⟩ ← lazyD R hE hΓ t last k u₁.1 u₂.1 h.right h'.right
    pure ⟨h.trans (hc.trans h'.symm)⟩

/-- **`isDefEq` with congruence before unfolding, and the newer definition unfolded first.** -/
def isDefEqD (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) : M (PLift (E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  if let .ok ⟨heq⟩ := deqR? e₁ e₂ then return ⟨heq ▸ he₁⟩
  if let some ⟨heq⟩ := litEq? e₁ e₂ then return ⟨heq ▸ he₁⟩
  let ⟨l, ht⟩ ← R.sortOf hE hΓ t he₁.regular
  if hzero : l = .zero then
    return ⟨by
      subst hzero
      exact .proofIrrel ht he₁ he₂⟩
  lazyD R hE hΓ t (EraseProof.ProgModel.SlowW.isDefEq R hE hΓ t) stepDepth e₁ e₂ he₁ he₂

/-- `checkTypeEq`: two types with the same head are compared by `isDefEq` before their normal forms. -/
def checkTypeEqD (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t t₁ : Expr ζ ℓ n)
    (ht : E[Γ] ⊢ t typ) (ht₁ : E[Γ] ⊢ t₁ typ) : M (PLift (E[Γ] ⊢ t ≡ t₁ typ)) := do
  if let .ok ⟨he⟩ := deqR? t t₁ then
    return ⟨have ⟨_, htu⟩ := ht; he ▸ .ofDefEq htu⟩
  if sameHead t t₁ then
    let r ← attempt do
      let ⟨l, htl⟩ ← R.sortOf hE hΓ t ht
      let ⟨l₁, htl₁⟩ ← R.sortOf hE hΓ t₁ ht₁
      let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
      let ⟨hc⟩ ← R.isDefEqCore hE hΓ (.sort l) t t₁ htl (hl ▸ htl₁)
      return (⟨.ofDefEq hc⟩ : PLift (E[Γ] ⊢ t ≡ t₁ typ))
    if let some h := r then return h
  EraseProof.ProgModel.SlowW.checkTypeEq R hE hΓ t t₁ ht ht₁

/-- `RecS.step` with the two functions above, and the rule for literals in front of `infer`. -/
def stepD (R : Unit → RecS E ℓ) : RecS E ℓ :=
  { RecS.step R with
    infer := fun hE {_n _Γ} hΓ e =>
      match litTyped? e with
      | some r => tickThen (pure r)
      | none => tickThen (EraseProof.ProgModel.SlowW.infer (R ()) hE hΓ e)
    checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => tickThen (checkTypeEqD (R ()) hE hΓ t t₁ ht ht₁)
    isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => tickThen (isDefEqD (R ()) hE hΓ t e₁ e₂ he₁ he₂) }

/-- The checker with `k` levels of recursive calls. -/
def recSD : Nat → RecS E ℓ
  | 0 => RecS.bot
  | k + 1 => stepD fun _ => recSD k

/-- **The checker with lazy unfolding**, `k` levels of calls and the budget `W` per top-level call, as a record of `SlowF`. -/
def recD (W k : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ where
  whnfCore := fun {_n} e₁ => run W ((recSD k).whnfCore e₁)
  whnfType := fun {_n _Γ} hE hΓ t₁ ht => run W ((recSD k).whnfType hE hΓ t₁ ht)
  ensureSort := fun {_n _Γ} hE hΓ {_e _t} hty => run W ((recSD k).ensureSort hE hΓ hty)
  ensureForall := fun {_n _Γ} hE hΓ {_e _t} hty => run W ((recSD k).ensureForall hE hΓ hty)
  infer := fun hE {_n _Γ} hΓ e => run W ((recSD k).infer hE hΓ e)
  checkIsType := fun hE {_n _Γ} hΓ t => run W ((recSD k).checkIsType hE hΓ t)
  checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => run W ((recSD k).checkAgainst hE hΓ e t₁ ht)
  inferTyped := fun hE {_n _Γ} hΓ e he => run W ((recSD k).inferTyped hE hΓ e he)
  sortOf := fun hE {_n _Γ} hΓ t ht => run W ((recSD k).sortOf hE hΓ t ht)
  checkTyped := fun hE {_n _Γ} hΓ e t₁ he ht => run W ((recSD k).checkTyped hE hΓ e t₁ he ht)
  isDefEqTyped := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSD k).isDefEqTyped hE hΓ t e₁ e₂ he₁ he₂)
  checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => run W ((recSD k).checkTypeEq hE hΓ t t₁ ht ht₁)
  isForallEq := fun hE {_n _Γ} hΓ t₁ t₂ t₁' t₂' ht₁ ht₂ => run W ((recSD k).isForallEq hE hΓ t₁ t₂ t₁' t₂' ht₁ ht₂)
  isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSD k).isDefEq hE hΓ t e₁ e₂ he₁ he₂)
  whnf := fun hE {_n _Γ} hΓ e₁ he => run W ((recSD k).whnf hE hΓ e₁ he)
  whnfStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recSD k).whnfStep hE hΓ e₁ h)
  isDefEqStruct := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recSD k).isDefEqStruct hE hΓ t e₂ he₂ e₁ h)
  isDefEqEta := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W ((recSD k).isDefEqEta hE hΓ t e₂ he₂ e₁ h)
  isDefEqUnitLike := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W ((recSD k).isDefEqUnitLike hE hΓ t e₁ e₂ he₁ he₂)
  kLikeStep := fun hE {_n _Γ} hΓ e₁ h => run W ((recSD k).kLikeStep hE hΓ e₁ h)
  isDefEqCore := fun hE {_n _Γ} hΓ t e e₁ h h₁ => run W ((recSD k).isDefEqCore hE hΓ t e e₁ h h₁)

end EraseProof.ProgModel.SlowD
