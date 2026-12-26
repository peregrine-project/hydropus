import NaturalModel.Struct3.FundThm

/-!
# Open cases for heads that a program does not use

The fields of `OpenCases` for a head that `A` does not allow hold in general: such a node is
used only where the oracle erases it, so it is a proof (`real_pf`); the other side of a
conversion (`δ`) is realised by the induction hypothesis of the rule's typing premise.
`openCases_restricted`: with no constant, recursor or quotient operation allowed, `OpenCases`
reduces to its field for constructors.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {A : Allow ζ}
  (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
include hE HS hpf

section

variable (hA : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ¬ A.const η)
include hA

theorem real_const_none {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {kind : ConstKind}
    {nl : Nat} {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {T : Expr ζ 0 n}
    (hd : E[Γ] ⊢ .const η ls : T) (hu : Uses pf A Γ (.const η ls)) :
    Real E H S Ep pf Γ (.const η ls) T := by
  rw [Uses] at hu
  rcases hu with hp | ha
  · exact real_pf hE HS hpf hΓ hd hp
  · exact absurd ha (hA η)

theorem oc_const_none {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ 0 0 n}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l) :
    FT E H S Ep pf A Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := fun hΓ =>
  ⟨real_const_none hE HS hpf hA hΓ (.constDF ht), real_const_none hE HS hpf hA hΓ (.constDF ht)⟩

theorem oc_delta_none {n nlevels : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const .def nlevels)}
    {ls : Fin nlevels → Level 0} {u : Level 0}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (ihv : FT E H S Ep pf A Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed) :
    FT E H S Ep pf A Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := fun hΓ =>
  ⟨real_const_none hE HS hpf hA hΓ (.constDF ht), (ihv hΓ).1⟩

end

section

variable (hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.recr η)
include hA

theorem oc_recr_none {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂} {T : Expr ζ 0 n}
    (hd : E[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : T) :
    FT E H S Ep pf A Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) T := by
  intro hΓ
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨ha, -⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact absurd ha (hA η)
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact absurd ha (hA η)

end

section

variable (hA : ∀ η : Head ζ .quot, ¬ A.quot η)
include hA

theorem oc_quotMk_none {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂}
    {T : Expr ζ 0 n} (hd : E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : T) :
    FT E H S Ep pf A Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) T := by
  intro hΓ
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨ha, -⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact absurd ha (hA η)
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact absurd ha (hA η)

theorem oc_quotLift_none {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂} {T : Expr ζ 0 n}
    (hd : E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : T) :
    FT E H S Ep pf A Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) T := by
  intro hΓ
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨ha, -⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact absurd ha (hA η)
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact absurd ha (hA η)

end

section

theorem oc_recr_none_at {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hA : ¬ A.recr η) {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂} {T : Expr ζ 0 n}
    (hd : E[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : T) :
    FT E H S Ep pf A Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) T := by
  intro hΓ
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨ha, -⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact absurd ha hA
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact absurd ha hA

theorem oc_ctor_none_at {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hA : ¬ A.ctor η) {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {T : Expr ζ 0 n}
    (hd : E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : T) :
    FT E H S Ep pf A Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂) T := by
  intro hΓ
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨ha, -⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact absurd ha hA
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact absurd ha hA

end

omit hE HS hpf in
/-- **`OpenCases` without constants, recursors and quotient operations**: only the fields for
constructors and structure `η` remain. -/
theorem openCases_restricted
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ¬ A.const η)
    (hr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.recr η)
    (hq : ∀ η : Head ζ .quot, ¬ A.quot η)
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hctor : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
      {fieldLevels : Fin (ι.ctors s c).nfields → Level 0}
      {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
      E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
        .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) →
      (∀ p, FT E H S Ep pf A Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
      (∀ f, FT E H S Ep pf A Γ (fds₁ f) (fds₂ f)
        ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
      (∀ f, FT E H S Ep pf A Γ (recFds₁ f) (recFds₂ f)
        ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
          (Fin.append ps₁ fds₁))) →
      (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f)
        (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
      (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f)
        (.sort (recFieldLevels f))) →
      FT E H S Ep pf A Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
        (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))) :
    OpenCases E H S Ep pf A where
  const ht _ := oc_const_none hE HS hpf hc ht
  ctor hd h1 h2 h3 h4 h5 _ := hctor hd h1 h2 h3 h4 h5
  recr hal hps hms hmins his hmaj hres _ _ _ _ _ :=
    oc_recr_none hE HS hpf hr (Defeq.recrDF hal hps hms hmins his hmaj hres)
  quotMk hα hr ha _ _ := oc_quotMk_none hE HS hpf hq (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none hE HS hpf hq (Defeq.quotLiftDF hα hr hβ hf hh ha)
  delta ht ihv := oc_delta_none hE HS hpf hc ht ihv

end NaturalModel.Struct3
