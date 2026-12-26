import NaturalModel.HRelStruct.InstLevel
import NaturalModel.HRelStruct.PropextAtom
import MetaleanExt.StructSemantics.Constants

/-!
# Constants, and the head rule of `propext`

Ports of Metalean's `den_wkClosed`, `den_closed_inst` and `sound_const`
(`StructSemantics/Constants.lean`) to `denH`:

* `denH_wkClosed`, `denH_closed_inst`;
* `ConstValidH`: the witness of a constant relates its two values at the relation of its type,
  at every level valuation; `hsound_const`: then the relational rule `constDF` holds at it, in
  every context (`HHeadSound.const` at that head).

`hsound_propext`: the relational rule of a constant whose type is `propext`'s, with witness `∅`
and value `none` in both models, under `propext_hvalid`'s hypotheses.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet ClassicalEnv

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

/-- The relational denotation of a weakened closed term is its relational denotation in the empty
context. -/
theorem denH_wkClosed (hE : EnvWF E) {e t : Expr ζ ℓ 0} (he : E[.nil] ⊢ e : t) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ (γ₁ : Fin n → M.M₁.Obj)
      (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w}),
      denH E M H₁ H₂ HR ν Γ e.wkClosed γ₁ γ₂ ρ =
        denH E M H₁ H₂ HR ν .nil e Fin.elim0 Fin.elim0 Fin.elim0
  | 0, .nil, _, γ₁, γ₂, ρ => by
    rw [show γ₁ = Fin.elim0 from funext fun i => i.elim0,
      show γ₂ = Fin.elim0 from funext fun i => i.elim0,
      show ρ = Fin.elim0 from funext fun i => i.elim0]
    rfl
  | _ + 1, .snoc Γ s, .snoc hΓ hs, γ₁, γ₂, ρ => by
    have h := denH_wk (M := M) (H₁ := H₁) (H₂ := H₂) (HR := HR) (ν := ν) hE hΓ hs
      (he.wkClosed (Γ := Γ)) (Fin.init γ₁) (Fin.init γ₂) (Fin.init ρ) (γ₁ (Fin.last _))
      (γ₂ (Fin.last _)) (ρ (Fin.last _))
    rw [Fin.snoc_init_self, Fin.snoc_init_self, Fin.snoc_init_self] at h
    change denH E M H₁ H₂ HR ν (Γ.snoc s) e.wkClosed.wk γ₁ γ₂ ρ = _
    rw [h, denH_wkClosed hE he hΓ]

/-- The relational denotation of an instantiated, weakened closed term. -/
theorem denH_closed_inst (hE : EnvWF E) {nl : Nat} {e t : Expr ζ nl 0} (he : E[.nil] ⊢ e : t)
    (ls : Fin nl → Level ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w}) :
    denH E M H₁ H₂ HR ν Γ e{ls}.wkClosed γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR (fun i => (ls i).eval ν) .nil e Fin.elim0 Fin.elim0 Fin.elim0 := by
  rw [denH_wkClosed hE (he.instLevel ls) hΓ γ₁ γ₂ ρ]
  exact denH_instLevel hE .nil he Fin.elim0 Fin.elim0 Fin.elim0

variable (E M H₁ H₂ HR) in
/-- The witness of a constant relates its two values at the relation of its type, at every level
valuation. -/
def ConstValidH {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ us : Param nl → Nat,
    HR.const η us ∈ M.witAt (denH E M H₁ H₂ HR us .nil (E.get η).constType Fin.elim0 Fin.elim0
      Fin.elim0) (H₁.const η us) (H₂.const η us)

/-- **The relational rule `constDF`** at a constant with `ConstValidH`, in every context. -/
theorem hsound_const (hE : EnvWF E) {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)}
    (hv : ConstValidH E M H₁ H₂ HR η) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ls : Fin nl → Level ℓ) :
    HSound E M H₁ H₂ HR ν Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ _ _ _
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  refine ⟨rfl, ?_⟩
  rw [denH_closed_inst hE hT ls hΓ γ₁ γ₂ ρ, denH_const, den_const, den_const]
  exact hv _

/-- **The relational rule of `propext`**: a constant whose type is `propext`'s, with witness `∅` and
value `none` in both models. -/
theorem hsound_propext (hE : EnvWF E) {ηeq : Head ζ (.inductive Eq.sig)}
    {ηiff : Head ζ (.inductive Iff.sig)} (heq : (E.get ηeq).block = Eq.block)
    (hiff : (E.get ηiff).block = Iff.block) (hEq₁ : EqValid H₁ ηeq) (hIff₁ : IffValid H₁ ηiff)
    (hEq₂ : EqValid H₂ ηeq) (hIff₂ : IffValid H₂ ηiff) (hD : PropDet M)
    (hEqR : EqValidH H₁ H₂ HR ηeq) (hIffR : IffValidH HR ηiff) {ηp : Head ζ (.const .axiom 0)}
    (hty : (E.get ηp).constType = propextType ηeq ηiff) (h₁ : ∀ us, H₁.const ηp us = none)
    (h₂ : ∀ us, H₂.const ηp us = none) (hR : ∀ us, HR.const ηp us = ∅) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ls : Fin 0 → Level ℓ) :
    HSound E M H₁ H₂ HR ν Γ (.const ηp ls) (.const ηp ls) (E.get ηp).constType{ls}.wkClosed := by
  refine hsound_const hE (fun us => ?_) hΓ ls
  rw [h₁, h₂, hR, hty]
  exact propext_hvalid hE heq hiff hEq₁ hIff₁ hEq₂ hIff₂ hD hEqR hIffR us

end NaturalModel.HRelStruct
