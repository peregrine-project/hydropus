import LcnfProof.ProgModel.SlowLit

/-!
# The checker with a direct look-up of definitions

`Env.get E η` moves an entry through the later declarations one by one, and maps its terms at each of them. In Lean's kernel each node of a value
costs a step for each later declaration, so a check costs more in a longer program. `locate` finds the entry with the whole prefix, and `valueF`
and `typeF` map it once. They are the value and the type of `Env.get` (`valueF_eq`, `typeF_eq`).

`recG k` is the checker `SlowF.recF k` with this look-up at constants, and it is equal to `SlowF.recF k` (`recG_eq`).

Counterpart: none.
-/

open Metalean Metalean.Checker.Slow
namespace EraseProof.ProgModel.SlowG

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-! ## The look-up -/

/-- An entry over the older declarations `ζ₀`. -/
structure Loc (ζ : Sigs) (σ : Sig) where
  ζ₀ : Sigs
  en : Entry ζ₀ σ
  pre : ζ₀ ⟶ ζ

/-- The entry of a head, where it is declared. -/
def locate {σ : Sig} : {ζ : Sigs} → Env ζ → Head ζ σ → Loc ζ σ
  | _, .snoc _ en, .here => ⟨_, en, .step .refl⟩
  | _, .snoc E _, .there η => match locate E η with
    | ⟨ζ₀, en, p⟩ => ⟨ζ₀, en, .step p⟩

/-- The value of a definition. -/
def valueF {nl : Nat} (E : Env ζ) (η : Head ζ (.const .def nl)) : Expr ζ nl 0 :=
  match locate E η with
  | ⟨_, en, p⟩ => en.defValue.map p

/-- The type of a constant. -/
def typeF {nl : Nat} {kind : ConstKind} (E : Env ζ) (η : Head ζ (.const kind nl)) : Expr ζ nl 0 :=
  match locate E η with
  | ⟨_, en, p⟩ => en.constType.map p

theorem head_map_step {ζ₁ ζ₂ : Sigs} {σ σ' : Sig} (p : Sigs.Prefix ζ₁ ζ₂) (η : Head ζ₁ σ) :
    Head.map (ζ₂ := ζ₂.snoc σ') (Sigs.Prefix.step p) η = Head.map (ζ₂ := ζ₂.snoc σ') (Sigs.Prefix.step .refl) (Head.map p η) := rfl

theorem expr_map_step {ζ₁ ζ₂ : Sigs} {σ' : Sig} (p : Sigs.Prefix ζ₁ ζ₂) {n : Nat} (e : Expr ζ₁ ℓ n) :
    Expr.map (target := ζ₂.snoc σ') (Sigs.Prefix.step p) e =
      Expr.map (target := ζ₂.snoc σ') (Sigs.Prefix.step .refl) (Expr.map p e) := by
  induction e <;> simp_all [Expr.map, head_map_step p]

theorem defValue_map {ζ₁ ζ₂ : Sigs} {nl : Nat} (p : ζ₁ ⟶ ζ₂) (en : Entry ζ₁ (.const .def nl)) : (en.map p).defValue = en.defValue.map p := by
  cases en; rfl

theorem constType_map {ζ₁ ζ₂ : Sigs} {nl : Nat} {kind : ConstKind} (p : ζ₁ ⟶ ζ₂) (en : Entry ζ₁ (.const kind nl)) :
    (en.map p).constType = en.constType.map p := by
  cases en <;> rfl

theorem locate_value {nl : Nat} : {ζ : Sigs} → (E : Env ζ) → (η : Head ζ (.const .def nl)) →
    (locate E η).en.defValue.map (locate E η).pre = (E.get η).defValue
  | _, .snoc _ en, .here => (defValue_map _ en).symm
  | _, .snoc E _, .there η => by
    have h := locate_value E η
    show Expr.map (Sigs.Prefix.step (locate E η).pre) (locate E η).en.defValue = ((E.get η).map (Sigs.Prefix.step .refl)).defValue
    rw [defValue_map, ← h]
    exact expr_map_step _ _

theorem locate_type {nl : Nat} {kind : ConstKind} : {ζ : Sigs} → (E : Env ζ) → (η : Head ζ (.const kind nl)) →
    (locate E η).en.constType.map (locate E η).pre = (E.get η).constType
  | _, .snoc _ en, .here => (constType_map _ en).symm
  | _, .snoc E _, .there η => by
    have h := locate_type E η
    show Expr.map (Sigs.Prefix.step (locate E η).pre) (locate E η).en.constType = ((E.get η).map (Sigs.Prefix.step .refl)).constType
    rw [constType_map, ← h]
    exact expr_map_step _ _

theorem valueF_eq {nl : Nat} (E : Env ζ) (η : Head ζ (.const .def nl)) : valueF E η = (E.get η).defValue := locate_value E η

theorem typeF_eq {nl : Nat} {kind : ConstKind} (E : Env ζ) (η : Head ζ (.const kind nl)) : typeF E η = (E.get η).constType := locate_type E η

/-! ## The checker -/

/-- `SlowF.whnfCoreStep` with `valueF`. -/
def whnfCore (R : SlowF.Rec E ℓ) {n : Nat} : (e₁ : Expr ζ ℓ n) → Except Frontend.Failure {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | .const (kind := .def) η ls => do
    let ⟨e₂, hred⟩ ← R.whnfCore ((valueF E η){ls}).wkClosed
    pure ⟨e₂, (Relation.ReflTransGen.single (valueF_eq E η ▸ .delta)).trans hred⟩
  | e => SlowF.whnfCoreStep R e

/-- `SlowF.infer` with `typeF`. -/
def infer (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → Except Frontend.Failure {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .const η ls => pure ⟨((typeF E η){ls}).wkClosed, typeF_eq E η ▸ (have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls; .constDF htype)⟩
  | e => SlowF.infer R hE hΓ e

/-- `SlowF.inferTyped` with `typeF`. -/
def inferTyped (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → Except Frontend.Failure {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | .const η ls => fun _ =>
    pure ⟨((typeF E η){ls}).wkClosed, typeF_eq E η ▸ (have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls; .constDF htype)⟩
  | e => SlowF.inferTyped R hE hΓ e

/-- `SlowF.Rec.step` with the three functions above. -/
def step (R : SlowF.Rec E ℓ) : SlowF.Rec E ℓ :=
  { R.step with
    whnfCore := fun {_n} e => whnfCore R e
    infer := fun hE {_n _Γ} hΓ e => infer R hE hΓ e
    inferTyped := fun hE {_n _Γ} hΓ e he => inferTyped R hE hΓ e he }

/-- The checker with `k` levels of recursive calls. -/
def recG : Nat → SlowF.Rec E ℓ
  | 0 => SlowF.Rec.bot
  | k + 1 => step (recG k)

theorem whnfCore_eq (R : SlowF.Rec E ℓ) {n : Nat} (e : Expr ζ ℓ n) : whnfCore R e = SlowF.whnfCoreStep R e := by
  unfold whnfCore
  split
  · rename_i nl η ls
    have key : ∀ (v : Expr ζ nl 0) (hv : v = (E.get η).defValue) (h : E ⊢ (Expr.const η ls : Expr ζ ℓ n) ⤳ (v{ls}).wkClosed),
        (do let ⟨e₂, hred⟩ ← R.whnfCore (v{ls}).wkClosed
            pure ⟨e₂, (Relation.ReflTransGen.single h).trans hred⟩ : Except Frontend.Failure {e₂ : Expr ζ ℓ n // E ⊢ Expr.const η ls ⤳* e₂}) =
          SlowF.whnfCoreStep R (.const η ls) := by
      intro v hv h
      subst hv
      rfl
    exact key _ (valueF_eq E η) (by rw [valueF_eq]; exact .delta)
  · rfl

theorem infer_eq (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    infer R hE hΓ e = SlowF.infer R hE hΓ e := by
  unfold infer
  split
  · rename_i kind nl η ls
    have key : ∀ (t : Expr ζ nl 0) (ht : t = (E.get η).constType) (h : E[Γ] ⊢ (Expr.const η ls : Expr ζ ℓ n) : (t{ls}).wkClosed),
        (pure ⟨(t{ls}).wkClosed, h⟩ : Except Frontend.Failure {t : Expr ζ ℓ n // E[Γ] ⊢ Expr.const η ls : t}) = SlowF.infer R hE hΓ (.const η ls) := by
      intro t ht h
      subst ht
      rfl
    exact key _ (typeF_eq E η) _
  · rfl

theorem inferTyped_eq (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e : t) :
    inferTyped R hE hΓ e he = SlowF.inferTyped R hE hΓ e he := by
  unfold inferTyped
  split
  · rename_i kind nl η ls
    have key : ∀ (t : Expr ζ nl 0) (ht : t = (E.get η).constType) (h : E[Γ] ⊢ (Expr.const η ls : Expr ζ ℓ n) : (t{ls}).wkClosed),
        (pure ⟨(t{ls}).wkClosed, h⟩ : Except Frontend.Failure {t : Expr ζ ℓ n // E[Γ] ⊢ Expr.const η ls : t}) =
          SlowF.inferTyped R hE hΓ (.const η ls) he := by
      intro t ht h
      subst ht
      rfl
    exact key _ (typeF_eq E η) _
  · rfl

theorem step_eq (R : SlowF.Rec E ℓ) : step R = R.step := by
  have h₁ : (fun {n : Nat} (e : Expr ζ ℓ n) => whnfCore R e) = fun {n : Nat} (e : Expr ζ ℓ n) => SlowF.whnfCoreStep R e := by
    funext n e; exact whnfCore_eq R e
  have h₂ : (fun (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) => infer R hE hΓ e) =
      fun (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) => SlowF.infer R hE hΓ e := by
    funext hE n Γ hΓ e; exact infer_eq R hE hΓ e
  have h₃ : (fun (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e : t) =>
      inferTyped R hE hΓ e he) = fun (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) (he : ∃ t, E[Γ] ⊢ e : t) =>
      SlowF.inferTyped R hE hΓ e he := by
    funext hE n Γ hΓ e he; exact inferTyped_eq R hE hΓ e he
  unfold step
  rw [h₁, h₂, h₃]
  rfl

/-- **The two checkers are equal.** -/
theorem recG_eq (k : Nat) : (recG k : SlowF.Rec E ℓ) = SlowF.recF k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [recG, SlowF.recF, step_eq, ih]

/-- `recG k` is the checker of the front checks at a parameter below `wOff`. -/
theorem recG_eq_recSel {k : Nat} (h : k < SlowW.wOff) : (recG k : SlowF.Rec E ℓ) = SlowW.recSel k := by
  rw [recG_eq, SlowW.recSel, ite_eq_left h]

end EraseProof.ProgModel.SlowG
