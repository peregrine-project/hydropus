import EraseProof.MachineEnv.SlowD

/-!
# Heads compared by their address first

A head is a path into the signatures of the environment, and `hidx` counts its steps: for `Nat`, below 600 declarations, 12 µs. A walk over a term with the numeral
`2 ^ 64` needs it 800 times. The occurrences of a constant in a declaration share one head in memory, so the functions here look at the addresses first, by `withPtrEq` of
Lean's library, which asks for the proof that equal heads give `true`. It needs two heads of one signature, so the signatures are compared before, by their addresses also.

* `headEqI`, `headEqC`, `headEqQ`: heads of inductive types, of constants and of the quotient; equal to `hidx h₁ == hidx h₂` (`headEqI_eq`, …);
* `exprEqH`: `exprEqRB` with them (`exprEqH_eq`), and `deqH?`, the form with the proof;
* `litReadH η`: `litRead (hidx η)` with them (`litReadH_eq`).

Counterpart: Lean's kernel compares the addresses of names and terms first.
-/

open Metalean

namespace EraseProof.ProgModel

variable {ζ : Sigs} {ℓ : Nat}

theorem hidx_cast {s s' : Sig} (e : s = s') (h : Head ζ s) (p : Head ζ s = Head ζ s') : hidx (cast p h) = hidx h := by
  subst e; rfl

/-- `hidx` with the count as an argument, so that compiled code is a loop. -/
def hidxFrom : {ζ : Sigs} → {s : Sig} → Head ζ s → Nat → Nat
  | _, _, .here, k => k
  | _, _, .there h, k => hidxFrom h (k + 1)

theorem hidxFrom_eq : ∀ {ζ : Sigs} {s : Sig} (h : Head ζ s) (k : Nat), hidxFrom h k = hidx h + k
  | _, _, .here, k => (Nat.zero_add k).symm
  | _, _, .there h, k => (hidxFrom_eq h (k + 1)).trans (by rw [hidx]; omega)

def hidxL {ζ : Sigs} {s : Sig} (h : Head ζ s) : Nat := hidxFrom h 0

@[csimp] theorem hidx_eq_hidxL : @hidx = @hidxL := by
  funext ζ s h; exact (hidxFrom_eq h 0).symm

/-- Two paths side by side: the walk ends with the shorter one. -/
def headSame : {ζ : Sigs} → {s₁ s₂ : Sig} → Head ζ s₁ → Head ζ s₂ → Bool
  | _, _, _, .here, .here => true
  | _, _, _, .here, .there _ => false
  | _, _, _, .there _, .here => false
  | _, _, _, .there h₁, .there h₂ => headSame h₁ h₂

theorem headSame_eq : ∀ {ζ : Sigs} {s₁ s₂ : Sig} (h₁ : Head ζ s₁) (h₂ : Head ζ s₂), headSame h₁ h₂ = (hidx h₁ == hidx h₂)
  | _, _, _, .here, .here => rfl
  | _, _, _, .here, .there _ => rfl
  | _, _, _, .there _, .here => rfl
  | _, _, _, .there h₁, .there h₂ => (headSame_eq h₁ h₂).trans (by simp [hidx])

/-- The heads are equal, where `d` decides whether their signatures are. -/
@[inline] def headEqOf {s₁ s₂ : Sig} (d : Decidable (s₁ = s₂)) (h₁ : Head ζ s₁) (h₂ : Head ζ s₂) : Bool :=
  match d with
  | .isTrue e => withPtrEq (cast (congrArg (Head ζ) e) h₁) h₂ (fun _ => headSame h₁ h₂) fun h => by
      rw [headSame_eq, ← h, hidx_cast e]; exact beq_self_eq_true _
  | .isFalse _ => false

theorem headEqOf_eq {s₁ s₂ : Sig} (d : Decidable (s₁ = s₂)) (h₁ : Head ζ s₁) (h₂ : Head ζ s₂) : headEqOf d h₁ h₂ = (hidx h₁ == hidx h₂) := by
  match d with
  | .isTrue _ => exact headSame_eq h₁ h₂
  | .isFalse n =>
    show false = _
    refine (beq_eq_false_iff_ne.2 fun h => n (hidx_inj h₁ h₂ h).1).symm

/-! ### The two forms of each comparison

Lean's kernel evaluates the checker in the theorems of `Hydropus/IO/InstanceEnv.lean`. It has no addresses to compare, and to decide that two signatures are equal costs it much more
than to compare two numbers. So `headEqI`, `headEqC` and `headEqQ` compare the positions, and compiled code runs the forms with the addresses (`headEqIP`, …), by the equations
with `@[csimp]`. -/

/-- Two heads of inductive types. -/
def headEqI {ι₁ ι₂ : IndSig} (h₁ : Head ζ (.inductive ι₁)) (h₂ : Head ζ (.inductive ι₂)) : Bool := hidx h₁ == hidx h₂

theorem headEqI_eq {ι₁ ι₂ : IndSig} (h₁ : Head ζ (.inductive ι₁)) (h₂ : Head ζ (.inductive ι₂)) : headEqI h₁ h₂ = (hidx h₁ == hidx h₂) := rfl

/-- `headEqI` by the addresses first. -/
def headEqIP {ζ : Sigs} {ι₁ ι₂ : IndSig} (h₁ : Head ζ (.inductive ι₁)) (h₂ : Head ζ (.inductive ι₂)) : Bool :=
  if e : withPtrEq ι₁ ι₂ (fun _ => decide (ι₁ = ι₂)) (fun h => decide_eq_true h) = true then
    headEqOf (.isTrue (congrArg _ (of_decide_eq_true e))) h₁ h₂
  else false

@[csimp] theorem headEqI_eq_headEqIP : @headEqI = @headEqIP := by
  funext ζ ι₁ ι₂ h₁ h₂
  unfold headEqIP
  split
  · exact (headEqOf_eq _ h₁ h₂).symm
  · rename_i e
    exact beq_eq_false_iff_ne.2 fun h => e (decide_eq_true (Sig.inductive.inj (hidx_inj h₁ h₂ h).1))

/-- Two heads of constants. -/
def headEqC {k₁ k₂ : ConstKind} {n₁ n₂ : Nat} (h₁ : Head ζ (.const k₁ n₁)) (h₂ : Head ζ (.const k₂ n₂)) : Bool := hidx h₁ == hidx h₂

theorem headEqC_eq {k₁ k₂ : ConstKind} {n₁ n₂ : Nat} (h₁ : Head ζ (.const k₁ n₁)) (h₂ : Head ζ (.const k₂ n₂)) : headEqC h₁ h₂ = (hidx h₁ == hidx h₂) := rfl

/-- `headEqC` by the addresses first. -/
def headEqCP {ζ : Sigs} {k₁ k₂ : ConstKind} {n₁ n₂ : Nat} (h₁ : Head ζ (.const k₁ n₁)) (h₂ : Head ζ (.const k₂ n₂)) : Bool := headEqOf inferInstance h₁ h₂

@[csimp] theorem headEqC_eq_headEqCP : @headEqC = @headEqCP := by
  funext ζ k₁ k₂ n₁ n₂ h₁ h₂; exact (headEqOf_eq _ h₁ h₂).symm

/-- Two heads of the quotient. -/
def headEqQ (h₁ h₂ : Head ζ .quot) : Bool := hidx h₁ == hidx h₂

theorem headEqQ_eq (h₁ h₂ : Head ζ .quot) : headEqQ h₁ h₂ = (hidx h₁ == hidx h₂) := rfl

/-- `headEqQ` by the addresses first. -/
def headEqQP {ζ : Sigs} (h₁ h₂ : Head ζ .quot) : Bool := headEqOf (.isTrue rfl) h₁ h₂

@[csimp] theorem headEqQ_eq_headEqQP : @headEqQ = @headEqQP := by
  funext ζ h₁ h₂; exact (headEqOf_eq _ h₁ h₂).symm

/-- `exprEqRB` with the heads compared by address first. -/
def exprEqH : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | _ + 1, _, .var v₁, .var v₂ => decide (v₁ = v₂)
  | _ + 1, _, .sort l₁, .sort l₂ => decide (l₁ = l₂)
  | _ + 1, _, .const η₁ ls₁, .const η₂ ls₂ =>
    headEqC η₁ η₂ && decide (List.ofFn ls₁ = List.ofFn ls₂)
  | k + 1, _, .ind η₁ s₁ ls₁ ps₁ is₁, .ind η₂ s₂ ls₂ ps₂ is₂ =>
    headEqI η₁ η₂ && s₁.val == s₂.val && decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqH k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqH k) (List.ofFn is₁) (List.ofFn is₂)
  | k + 1, _, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rfs₁, .ctor η₂ s₂ c₂ ls₂ ps₂ fds₂ rfs₂ =>
    headEqI η₁ η₂ && s₁.val == s₂.val && c₁.val == c₂.val &&
      decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqH k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqH k) (List.ofFn fds₁) (List.ofFn fds₂) &&
      listEqWith (exprEqH k) (List.ofFn rfs₁) (List.ofFn rfs₂)
  | k + 1, _, .recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁,
      .recr η₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ =>
    headEqI η₁ η₂ && s₁.val == s₂.val && exprEqH k maj₁ maj₂ &&
      listEqWith (exprEqH k) (List.ofFn is₁) (List.ofFn is₂) &&
      listEqWith (exprEqH k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqH k) (List.ofFn ms₁) (List.ofFn ms₂) &&
      listEqWith (listEqWith (exprEqH k)) (List.ofFn fun t => List.ofFn (mins₁ t))
        (List.ofFn fun t => List.ofFn (mins₂ t)) &&
      decide (List.ofFn ls₁ = List.ofFn ls₂) && decide (l₁ = l₂)
  | k + 1, _, .app f₁ a₁, .app f₂ a₂ => exprEqH k f₁ f₂ && exprEqH k a₁ a₂
  | k + 1, _, .letE t₁ v₁ e₁, .letE t₂ v₂ e₂ =>
    exprEqH k t₁ t₂ && exprEqH k v₁ v₂ && exprEqH k e₁ e₂
  | k + 1, _, .lam t₁ e₁, .lam t₂ e₂ => exprEqH k t₁ t₂ && exprEqH k e₁ e₂
  | k + 1, _, .forallE t₁ e₁, .forallE t₂ e₂ => exprEqH k t₁ t₂ && exprEqH k e₁ e₂
  | k + 1, _, .quot η₁ l₁ α₁ r₁, .quot η₂ l₂ α₂ r₂ =>
    headEqQ η₁ η₂ && decide (l₁ = l₂) && exprEqH k α₁ α₂ && exprEqH k r₁ r₂
  | k + 1, _, .quotMk η₁ l₁ α₁ r₁ a₁, .quotMk η₂ l₂ α₂ r₂ a₂ =>
    headEqQ η₁ η₂ && decide (l₁ = l₂) && exprEqH k α₁ α₂ && exprEqH k r₁ r₂ && exprEqH k a₁ a₂
  | k + 1, _, .quotLift η₁ l₁ m₁ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift η₂ l₂ m₂ α₂ r₂ β₂ f₂ h₂ a₂ =>
    headEqQ η₁ η₂ && decide (l₁ = l₂) && decide (m₁ = m₂) && exprEqH k α₁ α₂ && exprEqH k r₁ r₂ && exprEqH k β₁ β₂ &&
      exprEqH k f₁ f₂ && exprEqH k h₁ h₂ && exprEqH k a₁ a₂
  | k + 1, _, .quotInd η₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd η₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
    headEqQ η₁ η₂ && decide (l₁ = l₂) && exprEqH k α₁ α₂ && exprEqH k r₁ r₂ && exprEqH k β₁ β₂ && exprEqH k f₁ f₂ &&
      exprEqH k a₁ a₂
  | _ + 1, _, _, _ => false

theorem exprEqH_eq (k : Nat) : ∀ {n : Nat} (a b : Expr ζ ℓ n), exprEqH k a b = exprEqRB k a b := by
  induction k with
  | zero => intro n a b; rfl
  | succ k ih =>
    intro n a b
    have e : ∀ {n : Nat}, (exprEqH k : Expr ζ ℓ n → Expr ζ ℓ n → Bool) = exprEqRB k := funext fun a => funext fun b => ih a b
    cases a <;> cases b <;> simp only [exprEqH, exprEqRB, headEqI_eq, headEqC_eq, headEqQ_eq, e]

/-- `deqR?` with the heads compared by address first. -/
def deqH? {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Except Metalean.Frontend.Failure (PLift (e₁ = e₂)) :=
  if h : exprEqH 1000 e₁ e₂ = true then .ok ⟨exprEqRB_sound 1000 (exprEqH_eq 1000 e₁ e₂ ▸ h)⟩ else .error (.reject .notDefEq)

end EraseProof.ProgModel

namespace EraseProof.ProgModel.SlowD

open EraseProof.ProgModel.SlowW

variable {ζ : Sigs} {ℓ : Nat}

/-- `litRead (hidx η)` with the heads compared by address first. -/
def litReadH {ι₀ : IndSig} (η : Head ζ (.inductive ι₀)) {n : Nat} : Expr ζ ℓ n → Nat → Option Nat
  | .ctor (ι := ι) η' s c _ _ _ recFds, acc =>
    if litReadMax < acc then none else
    if headEqI η' η then
      if c.val = 0 then some acc
      else if h : 0 < (ι.ctors s c).nrecFields then litReadH η (recFds ⟨0, h⟩) (acc + 1) else none
    else none
  | _, _ => none

theorem litReadH_eq {ι₀ : IndSig} (η : Head ζ (.inductive ι₀)) {n : Nat} (e : Expr ζ ℓ n) : ∀ acc, litReadH η e acc = litRead (hidx η) e acc := by
  induction e with
  | ctor η' s c ls ps fds recFds _ _ ih =>
    intro acc
    unfold litReadH litRead
    simp only [headEqI_eq, beq_iff_eq, ih]
  | _ => intro acc; rfl

/-- `litEq?` with the heads compared by address first. -/
def litEqH? {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Option (PLift (e₁ = e₂)) :=
  match natHead? e₁, natHead? e₂ with
  | some η, some _ =>
    match h₁ : litReadH η e₁ 0, h₂ : litReadH η e₂ 0 with
    | some k₁, some k₂ =>
      if hk : k₁ = k₂ then
        some ⟨by
          obtain ⟨m₁, hm₁, he₁⟩ := litRead_sound η e₁ (litReadH_eq η e₁ 0 ▸ h₁)
          obtain ⟨m₂, hm₂, he₂⟩ := litRead_sound η e₂ (litReadH_eq η e₂ 0 ▸ h₂)
          obtain rfl : m₁ = m₂ := by omega
          rw [he₁, he₂]⟩
      else none
    | _, _ => none
  | _, _ => none

/-- `litLongAt` with the heads compared by address first. -/
def litLongH {ι₀ : IndSig} (η : Head ζ (.inductive ι₀)) {n : Nat} : Expr ζ ℓ n → Nat → Bool
  | .ctor (ι := ι) η' s c _ _ _ recFds, acc =>
    if litReadMax < acc then true else
    if headEqI η' η then
      if h : 0 < (ι.ctors s c).nrecFields then litLongH η (recFds ⟨0, h⟩) (acc + 1) else false
    else false
  | _, _ => false

/-- `litClash` with the heads compared by address first. -/
def litClashH {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Bool :=
  match natHead? e₁, natHead? e₂ with
  | some η, some _ => litLongH η e₁ 0 || litLongH η e₂ 0 || ((litReadH η e₁ 0).isSome && (litReadH η e₂ 0).isSome)
  | _, _ => false

end EraseProof.ProgModel.SlowD
