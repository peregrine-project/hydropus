import CLAccept.G3.ThmLean

/-!
# Environments with convertible entries

The environment of a typed stream has the con-leche form of each type and value (`TrX`), `ProgEnv` the Lean form (`TrM`). The two terms
are convertible, not equal (`CLAccept/Ind/Adequacy.lean`). `EnvConv E₁ E₂`: the same blocks, and constants with convertible types and
values. `EnvConv.defeq`: what holds in `E₁` holds in `E₂`. So the environment of `ProgEnv` is made from the one of the stream, and
con-leche's soundness is not run a second time over it.
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF EntryWF Level Inductive IndSig Entry)

variable {ζ : Sigs}

/-- **The entries of `E₁` and `E₂` agree up to conversion in `E₂`**; the blocks and the head of `Eq` are the same. -/
structure EnvConv (E₁ E₂ : Env ζ) : Prop where
  block : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), (E₁.get η).block = (E₂.get η).block
  eqHead : ∀ η : Head ζ .quot, (E₁.get η).eqHead = (E₂.get η).eqHead
  type : ∀ {k : ConstKind} {nl : Nat} (η : Head ζ (.const k nl)),
    ∃ u, E₂[.nil] ⊢ (E₁.get η).constType ≡ (E₂.get η).constType : .sort u
  value : ∀ {nl : Nat} (η : Head ζ (.const .def nl)),
    E₂[.nil] ⊢ (E₁.get η).defValue ≡ (E₂.get η).defValue : (E₁.get η).constType

theorem EnvConv.type_at {E₁ E₂ : Env ζ} (h : EnvConv E₁ E₂) {k : ConstKind} {nl : Nat} (η : Head ζ (.const k nl)) {ℓ n : Nat}
    (ls : Fin nl → Level ℓ) (Γ : Ctx ζ ℓ 0 n) :
    ∃ w, E₂[Γ] ⊢ (Metalean.InstLevel.inst ls (E₁.get η).constType).wkClosed ≡
      (Metalean.InstLevel.inst ls (E₂.get η).constType).wkClosed : .sort w := by
  obtain ⟨u, hu⟩ := h.type η
  have h1 := (hu.instLevel ls).wkClosed (Γ := Γ)
  exact ⟨Metalean.InstLevel.inst ls u, by simpa [Expr.wkClosed] using h1⟩

/-- **Typing and conversion go along convertible entries.** -/
theorem EnvConv.defeq {E₁ E₂ : Env ζ} (h : EnvConv E₁ E₂) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}
    (d : E₁[Γ] ⊢ a ≡ b : t) : E₂[Γ] ⊢ a ≡ b : t := by
  induction d with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF _ _ _ Γ η ls l _ ih =>
    obtain ⟨w, h1⟩ := h.type_at η ls Γ
    exact .defeqDF h1.symm (.constDF (h1.symm.trans h1))
  | indDF _ _ ih₁ ih₂ => rw [h.block] at *; exact .indDF ih₁ ih₂
  | ctorDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => rw [h.block] at *; exact .ctorDF ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | recrDF ha _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => rw [h.block] at *; exact .recrDF ha ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | appDF _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .appDF ih₁ ih₂ ih₃ ih₄ ih₅
  | lamDF _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .lamDF ih₁ ih₂ ih₃ ih₄ ih₅
  | forallEDF _ _ _ ih₁ ih₂ ih₃ => exact .forallEDF ih₁ ih₂ ih₃
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .beta ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | zeta _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .zeta ih₁ ih₂ ih₃ ih₄
  | eta _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .eta ih₁ ih₂ ih₃ ih₄ ih₅
  | @etaStruct _ _ _ η _ _ _ _ _ _ hs d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
    have hb := h.block η
    clear d₁ d₂ d₃
    generalize (E₁.get η).block = I at *
    subst hb
    exact .etaStruct hs ih₁ ih₂ ih₃
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | iota ha _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ ih₇ ih₈ =>
    rw [h.block] at *; exact .iota ha ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ ih₇ ih₈
  | quotDF _ _ ih₁ ih₂ => exact .quotDF ih₁ ih₂
  | quotMkDF _ _ _ ih₁ ih₂ ih₃ => exact .quotMkDF ih₁ ih₂ ih₃
  | quotLiftDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => rw [h.eqHead] at *; exact .quotLiftDF ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | quotIndDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .quotIndDF ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | quotIota _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ ih₇ ih₈ =>
    rw [h.eqHead] at *; exact .quotIota ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ ih₇ ih₈
  | @delta _ _ Γ η ls u _ _ ih₁ ih₂ =>
    obtain ⟨w, h1⟩ := h.type_at η ls Γ
    have h2 := ((h.value η).instLevel ls).wkClosed (Γ := Γ)
    have h3 := Defeq.delta (η := η) (ls := ls) (h1.symm.trans h1) (.defeqDF h1 (h2.symm.trans h2))
    exact (Defeq.defeqDF h1.symm h3).trans h2.symm

theorem EnvConv.refl_nil : EnvConv (Env.nil) (Env.nil) where
  block η := by cases η
  eqHead η := by cases η
  type η := by cases η
  value η := by cases η

/-- Two entries that agree up to conversion in `E`. A block and a quotient entry are the same on both sides: `ProgEnv` relates them to
Lean's declarations up to conversion already (`ConstTyped`). -/
inductive EntryConv (E : Env ζ) : {sig : Sig} → Entry ζ sig → Entry ζ sig → Prop
  | ax {nl : Nat} {t₁ t₂ : Expr ζ nl 0} {u : Level nl} : E[.nil] ⊢ t₁ ≡ t₂ : .sort u → EntryConv E (.axiom t₁) (.axiom t₂)
  | opaq {nl : Nat} {t₁ t₂ : Expr ζ nl 0} {u : Level nl} : E[.nil] ⊢ t₁ ≡ t₂ : .sort u → EntryConv E (.opaque t₁) (.opaque t₂)
  | defn {nl : Nat} {t₁ t₂ e₁ e₂ : Expr ζ nl 0} {u : Level nl} : E[.nil] ⊢ t₁ ≡ t₂ : .sort u → E[.nil] ⊢ e₁ ≡ e₂ : t₁ →
      EntryConv E (.def t₁ e₁) (.def t₂ e₂)
  | block {ι : IndSig} (I : Inductive ζ ι) : EntryConv E (.inductive I) (.inductive I)
  | quot (η : Head ζ (.inductive Metalean.Eq.sig)) : EntryConv E (.quot η) (.quot η)

theorem constType_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {k : ConstKind} {nl : Nat} (e : Entry ζ (.const k nl)) :
    (e.map pre).constType = e.constType.map pre := by cases e <;> rfl

theorem defValue_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {nl : Nat} (e : Entry ζ (.const .def nl)) :
    (e.map pre).defValue = e.defValue.map pre := by cases e; rfl

theorem block_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} (e : Entry ζ (.inductive ι)) :
    (e.map pre).block = e.block.map pre := by cases e; rfl

theorem eqHead_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) (e : Entry ζ .quot) : (e.map pre).eqHead = e.eqHead.map pre := by cases e; rfl

/-- The next entry. -/
theorem EnvConv.snoc {E₁ E₂ : Env ζ} (h : EnvConv E₁ E₂) {sig : Sig} {a b : Entry ζ sig} (hab : EntryConv E₂ a b) :
    EnvConv (E₁.snoc a) (E₂.snoc b) where
  block η := by
    cases η with
    | here => cases hab; rfl
    | there η =>
      show ((E₁.get η).map _).block = ((E₂.get η).map _).block
      rw [block_map, block_map, h.block]
  eqHead η := by
    cases η with
    | here => cases hab; rfl
    | there η =>
      show ((E₁.get η).map _).eqHead = ((E₂.get η).map _).eqHead
      rw [eqHead_map, eqHead_map, h.eqHead]
  type η := by
    cases η with
    | here =>
      cases hab with
      | ax d | opaq d | defn d _ => exact ⟨_, Defeq.map (Env.Prefix.step (entry := _) .refl) d⟩
    | there η =>
      obtain ⟨u, d⟩ := h.type η
      refine ⟨u, ?_⟩
      show (E₂.snoc b)[.nil] ⊢ ((E₁.get η).map _).constType ≡ ((E₂.get η).map _).constType : .sort u
      rw [constType_map, constType_map]
      exact Defeq.map (Env.Prefix.step (entry := b) .refl) d
  value η := by
    cases η with
    | here =>
      cases hab with
      | defn _ d => exact Defeq.map (Env.Prefix.step (entry := _) .refl) d
    | there η =>
      show (E₂.snoc b)[.nil] ⊢ ((E₁.get η).map _).defValue ≡ ((E₂.get η).map _).defValue : ((E₁.get η).map _).constType
      rw [defValue_map, defValue_map, constType_map]
      exact Defeq.map (Env.Prefix.step (entry := b) .refl) (h.value η)

theorem teleWF_conv {E₁ E₂ : Env ζ} (h : EnvConv E₁ E₂) {ℓ n m : Nat} {p : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
    (d : Metalean.TeleWF E₁ p Γ Δ) : Metalean.TeleWF E₂ p Γ Δ := by
  unfold Metalean.TeleWF at *
  induction d with
  | nil => exact .nil
  | snoc _ hu ih => exact .snoc ih (hu.imp fun u hu => ⟨hu.1, h.defeq hu.2⟩)

/-- A well-formed block stays well-formed. -/
theorem inductiveWF_conv {E₁ E₂ : Env ζ} (h : EnvConv E₁ E₂) {ι : IndSig} {I : Inductive ζ ι} (d : Metalean.InductiveWF E₁ I) :
    Metalean.InductiveWF E₂ I where
  params := teleWF_conv h d.params
  indices s := teleWF_conv h (d.indices s)
  ctors s c :=
    have k := d.ctors s c
    { ordinary := fun f => ⟨h.defeq (k.ordinary f).typeExact, (k.ordinary f).levelOK⟩
      recursive := fun f => ⟨teleWF_conv h (k.recursive f).tele, fun i => h.defeq ((k.recursive f).indices i)⟩
      targetIndices := fun i => h.defeq (k.targetIndices i) }

end TypingLink
