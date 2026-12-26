import NaturalModel.HRelAsm
import NaturalModel.AsmCor

open Metalean.OldSet

/-!
# Relational assemblies

A relational assembly over two assembly models with realizer parameters `rp₁`, `rp₂` (two λ□
environments) is a relation between the carriers of a code of `asmZ rp₁` and a code of
`asmZ rp₂`. The model of relational assemblies is the heterogeneous pair `parH` over the
two ZF-presented assembly models:

* `relAsmH rp₁ rp₂ := parH (asmZ rp₁) (asmZ rp₂)`: admissible relations at level `l` are all
  relations between the carriers with witness sets in `S_ l`; its laws `relAsmH_laws` are
  `parH_laws` with `small_asmZ` on both sides.
* `RelAsm`: the triple (code₁, code₂, relation) of a relational assembly, as a predicate on sets.
* `relAsm_fundamental`: for a typed term and related, realized environments, the two denotations
  are related (`hrelSoundness`) and each is realized by the value of the erasure in
  its λ□ environment (`asm_fundamental`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## The model -/

/-- **The model of relational assemblies** over the assembly models with realizer parameters
`rp₁` and `rp₂`. -/
noncomputable abbrev relAsmH (rp₁ rp₂ : RParams) : HModel.{u} :=
  parH (asmZ.{u} rp₁) (asmZ.{u} rp₂)

theorem relAsmH_laws (rp₁ rp₂ : RParams) : HLaws (relAsmH.{u} rp₁ rp₂) :=
  parH_laws (small_asmZ rp₁) (small_asmZ rp₂)

/-- A relational assembly of level `l`: an assembly `A₁` over `rp₁`, an assembly `A₂` over `rp₂`
(codes of level `l`) and an admissible relation `R` between their carriers. -/
def RelAsm (rp₁ rp₂ : RParams) (l : Nat) (A₁ A₂ R : ZFSet.{u}) : Prop :=
  A₁ ∈ (asmZ rp₁).car ((asmZ rp₁).sort l) ∧ A₂ ∈ (asmZ rp₂).car ((asmZ rp₂).sort l) ∧
    R ∈ (relAsmH rp₁ rp₂).U l A₁ A₂

/-- Two realized elements are related: `x₁` is realized by `w₁` in `A₁`, `x₂` by `w₂` in `A₂`,
and `R` relates `x₁` and `x₂` (has a witness). -/
def RelReal (A₁ A₂ R x₁ x₂ : ZFSet.{u}) (w₁ w₂ : LBTerm) : Prop :=
  RelZ A₁ x₁ w₁ ∧ RelZ A₂ x₂ w₂ ∧ ∃ r, r ∈ Aczel.app (Aczel.app R x₁) x₂

/-- The denotation of a type in the model of relational assemblies is a relational assembly. -/
theorem relAsm_of_typing {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {E : Env ζ}
    (hrule₁ : ZRules (asmZ rp₁) E ε₁ ![]) (hrule₂ : ZRules (asmZ rp₂) E ε₂ ![]) (hE : EnvWF E)
    (hA : HRelAtomRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {T : Expr ζ 0 n} {l : Level 0} (h : E[Γ] ⊢ T : .sort l)
    {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} (hγ₁ : ZCtx (asmZ rp₁) ε₁ ![] γ₁ Γ)
    (hγ₂ : ZCtx (asmZ rp₂) ε₂ ![] γ₂ Γ) (hρ : HRelCtx (relAsmH rp₁ rp₂) ε₁ ε₂ εR Γ γ₁ γ₂ ρ) :
    RelAsm rp₁ rp₂ (l.eval ![]) (aden rp₁ ε₁ γ₁ T) (aden rp₂ ε₂ γ₂ T)
      (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ T) := by
  have hR := (hrelSoundness (relAsmH rp₁ rp₂) ε₁ ε₂ (relAsmH_laws rp₁ rp₂) hrule₁ hrule₂ hE hA h
    γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have m₁ := (zsoundness (asmZ rp₁) hrule₁ hE h γ₁ hγ₁).mem
  have m₂ := (zsoundness (asmZ rp₂) hrule₂ hE h γ₂ hγ₂).mem
  refine ⟨m₁, m₂, ?_⟩
  have e : witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.sort l) (aden rp₁ ε₁ γ₁ T)
      (aden rp₂ ε₂ γ₂ T) = (relAsmH rp₁ rp₂).U (l.eval ![]) (aden rp₁ ε₁ γ₁ T)
      (aden rp₂ ε₂ γ₂ T) := by
    simp only [witH, tmH, HModel.uR]
    rw [Aczel.app_lam (show aden rp₁ ε₁ γ₁ T ∈ (relAsmH rp₁ rp₂).Z₁.car
        ((relAsmH rp₁ rp₂).Z₁.sort (l.eval ![])) from m₁),
      Aczel.app_lam (show aden rp₂ ε₂ γ₂ T ∈ (relAsmH rp₁ rp₂).Z₂.car
        ((relAsmH rp₁ rp₂).Z₂.sort (l.eval ![])) from m₂)]
  rw [← e]
  exact hR

/-! ## The abstraction theorem -/

section Fundamental

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {Ep₁ Ep₂ : ErParams ζ}
  {E : Env ζ}

/-- **The abstraction theorem for relational assemblies.** For a typed term `t : A` and
environments `γ₁`, `γ₂` related by `ρ` and realized by `σ₁` (in `rp₁`) and `σ₂` (in `rp₂`): the
two denotations of `t` are related by the relational denotation of `A`, and the erasure of `t`
under `Ep₁` evaluates in `rp₁` to realizers of the first denotation, under `Ep₂` in `rp₂` to
realizers of the second. -/
theorem relAsm_fundamental (hrule₁ : ZRules (asmZ rp₁) E ε₁ ![])
    (hrule₂ : ZRules (asmZ rp₂) E ε₂ ![]) (hE : EnvWF E)
    (hA : HRelAtomRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR E)
    (hc₁ : Ep₁.Closed) (hc₂ : Ep₂.Closed) (O₁ : AOpen rp₁ ε₁ Ep₁ E) (O₂ : AOpen rp₂ ε₂ Ep₂ E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A)
    {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} (hγ₁ : ZCtx (asmZ rp₁) ε₁ ![] γ₁ Γ)
    (hγ₂ : ZCtx (asmZ rp₂) ε₂ ![] γ₂ Γ) (hρ : HRelCtx (relAsmH rp₁ rp₂) ε₁ ε₂ εR Γ γ₁ γ₂ ρ)
    {σ₁ σ₂ : List LBTerm} (hσ₁ : CtxR rp₁ ε₁ Γ γ₁ σ₁) (hσ₂ : CtxR rp₂ ε₂ Γ γ₂ σ₂) :
    tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ t ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ A (aden rp₁ ε₁ γ₁ t) (aden rp₂ ε₂ γ₂ t) ∧
      CompF rp₁ (aden rp₁ ε₁ γ₁ A) (aden rp₁ ε₁ γ₁ t) (substl σ₁ (er Ep₁ t)) ∧
      CompF rp₂ (aden rp₂ ε₂ γ₂ A) (aden rp₂ ε₂ γ₂ t) (substl σ₂ (er Ep₂ t)) :=
  ⟨(hrelSoundness (relAsmH rp₁ rp₂) ε₁ ε₂ (relAsmH_laws rp₁ rp₂) hrule₁ hrule₂ hE hA h
      γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2,
    asm_fundamental_typing hrule₁ hE hc₁ O₁ h γ₁ hγ₁ σ₁ hσ₁,
    asm_fundamental_typing hrule₂ hE hc₂ O₂ h γ₂ hγ₂ σ₂ hσ₂⟩

/-- **Closed terms**: the two denotations of a closed `t : A` are related, and each erasure
evaluates in its λ□ environment to realizers of its denotation. -/
theorem relAsm_closed (hrule₁ : ZRules (asmZ rp₁) E ε₁ ![])
    (hrule₂ : ZRules (asmZ rp₂) E ε₂ ![]) (hE : EnvWF E)
    (hA : HRelAtomRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR E)
    (hc₁ : Ep₁.Closed) (hc₂ : Ep₂.Closed) (O₁ : AOpen rp₁ ε₁ Ep₁ E) (O₂ : AOpen rp₂ ε₂ Ep₂ E)
    {t A : Expr ζ 0 0} (h : E[.nil] ⊢ t : A) :
    tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR ![] ![] ![] t ∈
        witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR ![] ![] ![] A (aden rp₁ ε₁ ![] t) (aden rp₂ ε₂ ![] t) ∧
      CompF rp₁ (aden rp₁ ε₁ ![] A) (aden rp₁ ε₁ ![] t) (er Ep₁ t) ∧
      CompF rp₂ (aden rp₂ ε₂ ![] A) (aden rp₂ ε₂ ![] t) (er Ep₂ t) :=
  relAsm_fundamental hrule₁ hrule₂ hE hA hc₁ hc₂ O₁ O₂ h zctx_nil zctx_nil
    (fun v => v.elim0) ctxR_nil ctxR_nil

end Fundamental

/-! ## Representation transport at types with an identity relation -/

section Transport

variable {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {Ep₁ Ep₂ : ErParams ζ}
  {E : Env ζ}

/-- The realizers of two codes agree: an element realized by `w₁` in `T₁` and by `w₂` in `T₂` has
`w₁ = w₂` (for instance, both codes realize each boolean by its constructor value). -/
def SameReal (T₁ T₂ : ZFSet.{u}) : Prop :=
  ∀ z w₁ w₂, RelZ T₁ z w₁ → RelZ T₂ z w₂ → w₁ = w₂

/-- Codes with the same canonical realizer `code z` agree. -/
theorem sameReal_mkCode {C₁ C₂ : ZFSet.{u}} {P₁ P₂ : ZFSet.{u} → LBTerm → Prop}
    (code : ZFSet.{u} → LBTerm) (h₁ : ∀ z w, z ∈ C₁ → P₁ z w → w = code z)
    (h₂ : ∀ z w, z ∈ C₂ → P₂ z w → w = code z) : SameReal (mkCode C₁ P₁) (mkCode C₂ P₂) := by
  intro z w₁ w₂ r₁ r₂
  rw [relZ_mkCode] at r₁ r₂
  rw [h₁ z w₁ r₁.1 r₁.2, h₂ z w₂ r₂.1 r₂.2]

/-- **Representation transport.** Two models of an environment with related atoms (for
instance, operations replaced by related implementations with their own λ□ programs): a closed
term `t : A` whose type has an identity relation and realizers that agree has equal denotations,
both erasures evaluate, and every value of the first erasure in `rp₁` equals every value of the
second in `rp₂`. -/
theorem relAsm_transport (hrule₁ : ZRules (asmZ rp₁) E ε₁ ![])
    (hrule₂ : ZRules (asmZ rp₂) E ε₂ ![]) (hE : EnvWF E)
    (hA : HRelAtomRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR E)
    (hc₁ : Ep₁.Closed) (hc₂ : Ep₂.Closed) (O₁ : AOpen rp₁ ε₁ Ep₁ E) (O₂ : AOpen rp₂ ε₂ Ep₂ E)
    {t A : Expr ζ 0 0} (h : E[.nil] ⊢ t : A)
    (hid : HEqRel (fst (aden rp₁ ε₁ ![] A)) (fst (aden rp₂ ε₂ ![] A))
      (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR ![] ![] ![] A))
    (hreal : SameReal (aden rp₁ ε₁ ![] A) (aden rp₂ ε₂ ![] A)) :
    aden rp₁ ε₁ ![] t = aden rp₂ ε₂ ![] t ∧
      (∃ w, Ev rp₁ (er Ep₁ t) w) ∧ (∃ w, Ev rp₂ (er Ep₂ t) w) ∧
      ∀ w₁ w₂, Ev rp₁ (er Ep₁ t) w₁ → Ev rp₂ (er Ep₂ t) w₂ → w₁ = w₂ := by
  have heq : aden rp₁ ε₁ ![] t = aden rp₂ ε₂ ![] t :=
    hrel_closed_eq (relAsmH_laws rp₁ rp₂) hrule₁ hrule₂ hE hA h hid
  obtain ⟨-, C₁, C₂⟩ := relAsm_closed hrule₁ hrule₂ hE hA hc₁ hc₂ O₁ O₂ h
  refine ⟨heq, C₁.1, C₂.1, fun w₁ w₂ e₁ e₂ => ?_⟩
  have r₁ := (C₁.2 w₁ e₁).2.2
  have r₂ := (C₂.2 w₂ e₂).2.2
  rw [heq] at r₁
  exact hreal _ _ _ r₁ r₂

end Transport

end NaturalModel.Asm
