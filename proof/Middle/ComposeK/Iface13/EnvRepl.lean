import Metalean.Typing.InstLevel
import Metalean.Typing.Context
import Metalean.Meta.InductionCases
import Metalean.Typing.Map
import Metalean.Typing.Env.Defs

/-!
# Replacing a definition's value by a definitionally equal one

The pass `etaSucc` changes the values of definitions. Where a changed definition is not the last
entry of the environment, later entries read it through Metalean's δ rule. The judgements of the
original environment hold in the passed one when the passed environment has the same
signatures, blocks, constant types and quotient heads, and every definition's original value is
definitionally equal, in the passed environment, to its passed value (`EnvRepl`): the δ rule of
the original environment is the passed δ rule followed by that equality; every other rule reads
only the blocks, the constant types and the quotient heads.

* `EnvRepl E₁ E₂`: the agreement.
* `defeq_envRepl`: every judgement of `E₁` holds in `E₂`.
* `ctxWF_envRepl`: well-formed contexts transfer.

Counterpart: none in Metalean (its `Defeq.map` transports along environment extensions, which keep
the values); MetaRocq's `extends`-weakening (`PCUICWeakeningEnv`) keeps the declarations as well.
-/

namespace Middle.ComposeK.Iface13

open Metalean

variable {ζ : Sigs}

/-- **Two environments that agree up to definitionally equal values**: the same blocks, constant
types and quotient heads at every head, and every definition's value in `E₁` is definitionally
equal, in `E₂`, to its value in `E₂`. Counterpart: none. -/
structure EnvRepl (E₁ E₂ : Env ζ) : Prop where
  block : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), (E₁.get η).block = (E₂.get η).block
  constType : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)),
    (E₁.get η).constType = (E₂.get η).constType
  eqHead : ∀ (η : Head ζ .quot), (E₁.get η).eqHead = (E₂.get η).eqHead
  defValue : ∀ {nl : Nat} (η : Head ζ (.const .def nl)),
    (E₁.get η).defValue = (E₂.get η).defValue ∨
      E₂[.nil] ⊢ (E₁.get η).defValue ≡ (E₂.get η).defValue : (E₂.get η).constType

/-- **The judgements of an environment hold in an environment that agrees with it up to
definitionally equal values.** Counterpart: none. -/
theorem defeq_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {a b t : Expr ζ ℓ n} : E₁[Γ] ⊢ a ≡ b : t → E₂[Γ] ⊢ a ≡ b : t := by
  intro h
  induction_cases h with c =>
    simp -failIfUnchanged [hR.block, hR.constType, hR.eqHead] at *
    apply c <;> assumption
  | @delta n nl Γ η ls u ht hv iht ihv =>
    rw [hR.constType] at iht ihv ⊢
    rcases hR.defValue η with hd | hd
    · rw [hd] at ihv ⊢
      exact Defeq.delta iht ihv
    · have hd := (hd.instLevel ls).wkClosed (Γ := Γ)
      exact (Defeq.delta iht hd.right).trans hd.symm

/-- **Replacing the value of the last definition by a definitionally equal one** gives an
environment that agrees with the original up to definitionally equal values. Counterpart: none
(Metalean's `Defeq.map` along the one-entry prefix carries the equality). -/
theorem envRepl_snoc_def {E : Env ζ} {ℓ : Nat} {T e e' : Expr ζ ℓ 0}
    (h : E[.nil] ⊢ e ≡ e' : T) : EnvRepl (E.snoc (.def T e)) (E.snoc (.def T e')) where
  block η := by
    cases η
    rfl
  constType η := by
    cases η <;> rfl
  eqHead η := by
    cases η
    rfl
  defValue η := by
    cases η with
    | here =>
      right
      have := h.map (Env.Prefix.step Env.Prefix.refl (entry := Entry.def T e'))
      exact this
    | there η => exact .inl rfl

/-- **The agreement extends along a common later entry**: entries after the changed definition
read it through δ, and the agreement survives them. Counterpart: none. -/
theorem envRepl_snoc {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {sig : Sig} (ent : Entry ζ sig) :
    EnvRepl (E₁.snoc ent) (E₂.snoc ent) where
  block η := by
    cases η with
    | here => rfl
    | there η =>
      show ((E₁.get η).map _).block = ((E₂.get η).map _).block
      rw [Entry.block_map, Entry.block_map, hR.block η]
  constType η := by
    cases η with
    | here => rfl
    | there η =>
      show ((E₁.get η).map _).constType = ((E₂.get η).map _).constType
      have h := hR.constType η
      generalize E₁.get η = x at h ⊢
      generalize E₂.get η = y at h ⊢
      cases x <;> cases y <;> simp_all [Entry.map, Entry.constType]
  eqHead η := by
    cases η with
    | here => rfl
    | there η =>
      show ((E₁.get η).map _).eqHead = ((E₂.get η).map _).eqHead
      have h := hR.eqHead η
      generalize E₁.get η = x at h ⊢
      generalize E₂.get η = y at h ⊢
      cases x; cases y; simp_all [Entry.map, Entry.eqHead]
  defValue η := by
    cases η with
    | here => exact .inl rfl
    | there η =>
      show ((E₁.get η).map _).defValue = ((E₂.get η).map _).defValue ∨
        (E₂.snoc ent)[.nil] ⊢ ((E₁.get η).map _).defValue ≡ ((E₂.get η).map _).defValue :
          ((E₂.get η).map _).constType
      rcases hR.defValue η with h | h
      · left
        generalize E₁.get η = x at h ⊢
        generalize E₂.get η = y at h ⊢
        cases x; cases y; simp_all [Entry.map, Entry.defValue]
      · right
        have h' := h.map (Env.Prefix.step Env.Prefix.refl (entry := ent))
        generalize E₁.get η = x at h' ⊢
        generalize E₂.get η = y at h' ⊢
        cases x; cases y
        exact h'

/-- **Well-formed contexts transfer** along the agreement. Counterpart: none. -/
theorem ctxWF_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    E₁[Γ] ⊢ ok → E₂[Γ] ⊢ ok := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, defeq_envRepl hR ht⟩

/-- An entry that is not an inductive block. -/
def NotInd {sig : Sig} : Entry ζ sig → Prop
  | .inductive _ => False
  | .axiom _ => True
  | .opaque _ => True
  | .def _ _ => True
  | .quot _ => True

/-- **The well-formedness of an entry that is not an inductive block transfers** along the
agreement. Counterpart: none. -/
theorem entryWF_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {sig : Sig} {ent : Entry ζ sig}
    (hn : NotInd ent) (h : EntryWF E₁ ent) : EntryWF E₂ ent := by
  cases h with
  | «axiom» ht => exact .axiom (let ⟨u, h⟩ := ht; ⟨u, defeq_envRepl hR h⟩)
  | «opaque» he ht => exact .opaque (defeq_envRepl hR he) (let ⟨u, h⟩ := ht; ⟨u, defeq_envRepl hR h⟩)
  | «def» ht he => exact .def (let ⟨u, h⟩ := ht; ⟨u, defeq_envRepl hR h⟩) (defeq_envRepl hR he)
  | quot hq => exact .quot (by rw [← hR.block]; exact hq)
  | «inductive» _ => exact hn.elim

/-- **A later entry keeps the passed environment well-formed and the agreement**: where a
definition's value below the last entry is replaced by a definitionally equal one, every later
entry that is not an inductive block is well-formed over the passed prefix, and the agreement
extends past it. Counterpart: none. -/
theorem envWF_snoc_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) (hE₂ : EnvWF E₂) {sig : Sig}
    {ent : Entry ζ sig} (hn : NotInd ent) (h : EnvWF (E₁.snoc ent)) :
    EnvWF (E₂.snoc ent) ∧ EnvRepl (E₁.snoc ent) (E₂.snoc ent) := by
  cases h with
  | snoc _ hent => exact ⟨.snoc hE₂ (entryWF_envRepl hR hn hent), envRepl_snoc hR ent⟩

end Middle.ComposeK.Iface13
