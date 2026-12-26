module

public import MetaleanExt.StructSemantics.EnvExt
public import MetaleanExt.StructSemantics.Soundness
public import Metalean.Typing.Env

/-!
# Constants

A constant `η` with type `T` (in the empty context, with `nl` level parameters) is valid in a head
semantics `H` when, at every valuation `us` of its level parameters, its value `H.const η us` is a
member of the value of `T` (`ConstValid`); a definition is valid when moreover its value is the
value of its body (`DefValid`). Validity gives the rules `constDF` (`sound_const`) and `delta`
(`sound_delta`), and it is stable under extension of the environment (`constValid_there`,
`defValid_there`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

/-- The value of a weakened closed term is its value in the empty context. -/
theorem den_wkClosed (hE : EnvWF E) {e t : Expr ζ ℓ 0} (he : E[.nil] ⊢ e : t) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ γ : Fin n → M.Obj,
      den E M H ν Γ e.wkClosed γ = den E M H ν .nil e Fin.elim0
  | 0, .nil, _, γ => by
    rw [show γ = Fin.elim0 from funext fun i => i.elim0]; rfl
  | _ + 1, .snoc Γ s, .snoc hΓ hs, γ => by
    have h := den_wk (M := M) (H := H) (ν := ν) hE hΓ hs (he.wkClosed (Γ := Γ)) (Fin.init γ)
      (γ (Fin.last _))
    rw [Fin.snoc_init_self] at h
    change den E M H ν (Γ.snoc s) e.wkClosed.wk γ = _
    rw [h, den_wkClosed hE he hΓ]

variable (E M H) in
/-- The value of a constant is a member of the value of its type, at every level valuation. -/
def ConstValid {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ us : Param nl → Nat,
    M.Mem (H.const η us) (M.decode (den E M H us .nil (E.get η).constType Fin.elim0))

variable (E M H) in
/-- The value of a definition is the value of its body, at every level valuation. -/
def DefValid {nl : Nat} (η : Head ζ (.const .def nl)) : Prop :=
  ∀ us : Param nl → Nat, H.const η us = den E M H us .nil (E.get η).defValue Fin.elim0

/-- The value of an instantiated, weakened closed term. -/
theorem den_closed_inst (hE : EnvWF E) {nl : Nat} {e t : Expr ζ nl 0} (he : E[.nil] ⊢ e : t)
    (ls : Fin nl → Level ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.Obj) :
    den E M H ν Γ e{ls}.wkClosed γ = den E M H (fun i => (ls i).eval ν) .nil e Fin.elim0 := by
  rw [den_wkClosed hE (he.instLevel ls) hΓ γ]
  exact den_instLevel M H ls ν hE .nil he Fin.elim0

theorem sound_const (hE : EnvWF E) {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)}
    (hv : ConstValid E M H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ls : Fin nl → Level ℓ) :
    Sound E M H ν Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  intro γ _
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  refine ⟨rfl, ?_⟩
  rw [den_closed_inst hE hT ls hΓ γ, den_const]
  exact hv _

theorem sound_delta (hE : EnvWF E) {nl : Nat} {η : Head ζ (.const .def nl)}
    (hv : DefValid E M H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ls : Fin nl → Level ℓ)
    (ihv : Sound E M H ν Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed) :
    Sound E M H ν Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := by
  intro γ hγ
  have hV := (hE.entryWF η).value
  have heq : den E M H ν Γ (.const η ls) γ = den E M H ν Γ (E.get η).defValue{ls}.wkClosed γ := by
    rw [den_closed_inst hE hV ls hΓ γ, den_const]
    exact hv _
  exact ⟨heq, heq ▸ (ihv γ hγ).2⟩

/-! ## Extension of the environment -/

theorem Entry.constType_map' {ζ₁ ζ₂ : Sigs} {kind : ConstKind} {nl : Nat}
    (entry : Entry ζ₁ (.const kind nl)) (pre : ζ₁ ⟶ ζ₂) :
    (entry.map pre).constType = entry.constType.map pre := by
  cases entry <;> rfl

theorem Entry.defValue_map' {ζ₁ ζ₂ : Sigs} {nl : Nat} (entry : Entry ζ₁ (.const .def nl))
    (pre : ζ₁ ⟶ ζ₂) : (entry.map pre).defValue = entry.defValue.map pre := by
  cases entry; rfl

variable {sig : Sig} {entry : Entry ζ sig} {H₂ : HeadSem (ζ.snoc sig) M}

theorem envWF_of_snoc (hE₂ : EnvWF (E.snoc entry)) : EnvWF E := by
  cases hE₂; assumption

theorem entryWF_of_snoc (hE₂ : EnvWF (E.snoc entry)) : EntryWF E entry := by
  cases hE₂; assumption

/-- The value of a closed term typed in `E` is the same in `E.snoc entry`. -/
theorem den_snoc_closed (hE₂ : EnvWF (E.snoc entry)) (hX : H.Extends H₂) {nl : Nat}
    {e t : Expr ζ nl 0} (he : E[.nil] ⊢ e : t) (us : Param nl → Nat) :
    den (E.snoc entry) M H₂ us .nil (e.map stepP) Fin.elim0 = den E M H us .nil e Fin.elim0 :=
  den_snoc (Γ := .nil) hE₂ hX .nil he Fin.elim0

theorem constValid_there (hE₂ : EnvWF (E.snoc entry)) (hX : H.Extends H₂) {kind : ConstKind}
    {nl : Nat} {η : Head ζ (.const kind nl)} (hv : ConstValid E M H η) :
    ConstValid (E.snoc entry) M H₂ η.there := by
  intro us
  obtain ⟨u, hT⟩ := ((envWF_of_snoc hE₂).entryWF η).type
  change M.Mem (H₂.const η.there us)
    (M.decode (den (E.snoc entry) M H₂ us .nil ((E.get η).map stepP).constType Fin.elim0))
  rw [Entry.constType_map', den_snoc_closed hE₂ hX hT, hX.const]
  exact hv us

theorem defValid_there (hE₂ : EnvWF (E.snoc entry)) (hX : H.Extends H₂) {nl : Nat}
    {η : Head ζ (.const .def nl)} (hv : DefValid E M H η) :
    DefValid (E.snoc entry) M H₂ η.there := by
  intro us
  have hV := ((envWF_of_snoc hE₂).entryWF η).value
  change H₂.const η.there us =
    den (E.snoc entry) M H₂ us .nil ((E.get η).map stepP).defValue Fin.elim0
  rw [Entry.defValue_map', den_snoc_closed hE₂ hX hV, hX.const]
  exact hv us

/-! ## New constants -/

/-- The value of a new definition: the value of its body. -/
noncomputable def defSem (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {nl : Nat}
    (e : Expr ζ nl 0) : SigSem M (.const .def nl) :=
  fun us => den E M H us .nil e Fin.elim0

theorem defValid_here {nl : Nat} {t e : Expr ζ nl 0} (hE₂ : EnvWF (E.snoc (.def t e))) :
    DefValid (E.snoc (.def t e)) M (H.snoc (defSem E M H e)) .here := by
  intro us
  obtain ⟨-, he⟩ : E[.nil] ⊢ t typ ∧ E[.nil] ⊢ e : t := by
    cases entryWF_of_snoc hE₂ with | «def» ht he => exact ⟨ht, he⟩
  exact (den_snoc_closed hE₂ (H.extends_snoc _) he us).symm

/-- A new definition is valid when the environment before it is sound. -/
theorem constValid_here_def {nl : Nat} {t e : Expr ζ nl 0} (hE₂ : EnvWF (E.snoc (.def t e)))
    (HS : ∀ us : Param nl → Nat, HeadSound E M H us) :
    ConstValid (E.snoc (.def t e)) M (H.snoc (defSem E M H e)) .here := by
  intro us
  obtain ⟨⟨u, ht⟩, he⟩ : E[.nil] ⊢ t typ ∧ E[.nil] ⊢ e : t := by
    cases entryWF_of_snoc hE₂ with | «def» ht he => exact ⟨ht, he⟩
  change M.Mem (den E M H us .nil e Fin.elim0)
    (M.decode (den (E.snoc (.def t e)) M (H.snoc (defSem E M H e)) us .nil (t.map stepP) Fin.elim0))
  rw [den_snoc_closed hE₂ (H.extends_snoc _) ht]
  exact (soundness_env M H us (envWF_of_snoc hE₂) (HS us) he .nil Fin.elim0 trivial).2

/-- An axiom or an opaque constant is valid when its value, a valuation `val` chosen at every level
valuation, is a member of the value of its type. -/
theorem constValid_here_val {kind : ConstKind} {nl : Nat} {t : Expr ζ nl 0}
    {entry : Entry ζ (.const kind nl)} (hent : entry.constType = t)
    (hE₂ : EnvWF (E.snoc entry)) (val : SigSem M (.const kind nl))
    (hval : ∀ us, M.Mem (val us) (M.decode (den E M H us .nil t Fin.elim0))) :
    ConstValid (E.snoc entry) M (H.snoc val) .here := by
  intro us
  obtain ⟨u, ht⟩ := (entryWF_of_snoc hE₂).type
  rw [hent] at ht
  change M.Mem (val us)
    (M.decode (den (E.snoc entry) M (H.snoc val) us .nil (entry.map stepP).constType Fin.elim0))
  rw [Entry.constType_map', hent, den_snoc_closed hE₂ (H.extends_snoc _) ht]
  exact hval us

end Metalean.StructSemantics
