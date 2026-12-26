import NaturalModel.HRelStruct.Constants

/-!
# The relational head rules, head by head

Metalean derives `HeadSound` from the validity of each head (`HeadOK`, `headSound_of_ok`,
`StructSemantics/EnvModel.lean`). The relational counterpart:

* `HIndRulesAt η`: the relational rules of `HHeadSound` (formation, constructors, recursor, `η`
  for structures, `ι`) at one inductive head `η` — the obligation of a relational block;
* `HQuotRulesAt η`: the relational quotient rules at one quotient head;
* `ConstValidH` (`Constants.lean`) and `DefValidH`: constants and definitions;
* `HHeadOK`: all of these for every head of the environment; `hheadSound_of_ok`: they give
  `HHeadSound`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

variable (E M H₁ H₂ HR ν) in
/-- The relational rules of one inductive head. -/
structure HIndRulesAt {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop where
  ind : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E.get η).block.level{ls})
  ctor : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f)) →
    E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls} →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
      (.ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
      (.sort (E.get η).block.level{ls}) →
    HSound E M H₁ H₂ HR ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t) →
    (∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ t, HSound E M H₁ H₂ HR ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t)) →
    (∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c)) →
    (∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    HSound E M H₁ H₂ HR ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  etaStruct : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c),
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    HSound E M H₁ H₂ HR ν Γ maj maj (.ind η s ls ps is) →
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) →
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)
  iota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.LargeElim →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t) →
    (∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c) →
    (∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) →
    E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u →
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ t, HSound E M H₁ H₂ HR ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t)) →
    (∀ t c, HSound E M H₁ H₂ HR ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)

variable (E M H₁ H₂ HR ν) in
/-- The relational rules of one quotient head. -/
structure HQuotRulesAt (η : Head ζ .quot) : Prop where
  quot : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ α₁ →
    HSound E M H₁ H₂ HR ν Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ → E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l₁) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ β₁ β₂ (.sort l₂) → HSound E M H₁ H₂ HR ν Γ f₁ f₂ (.forallE α₁ β₁.wk) →
    HSound E M H₁ H₂ HR ν Γ h₁ h₂ (Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ (.quot η l₁ α₁ r₁) →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁
  quotInd : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ → E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ → E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ β₁ β₂ (Quot.motiveType η l α₁ r₁) →
    HSound E M H₁ H₂ HR ν Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ (.quot η l α₁ r₁) → HSound E M H₁ H₂ HR ν Γ (.app β₁ a₁) (.app β₂ a₂) .prop →
    HSound E M H₁ H₂ HR ν Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ : Level ℓ}
    {α r β f h a : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α : .sort l₁ → E[Γ] ⊢ r : Quot.relType α → E[Γ] ⊢ β : .sort l₂ →
    E[Γ] ⊢ f : .forallE α β.wk → E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f →
    E[Γ] ⊢ a : α →
    HSound E M H₁ H₂ HR ν Γ α α (.sort l₁) → HSound E M H₁ H₂ HR ν Γ r r (Quot.relType α) →
    HSound E M H₁ H₂ HR ν Γ β β (.sort l₂) → HSound E M H₁ H₂ HR ν Γ f f (.forallE α β.wk) →
    HSound E M H₁ H₂ HR ν Γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f) →
    HSound E M H₁ H₂ HR ν Γ a a α →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    HSound E M H₁ H₂ HR ν Γ (.app f a) (.app f a) β →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β

variable (E M H₁ H₂ HR) in
/-- The witness of a definition is the relational denotation of its body, at every level
valuation. -/
def DefValidH {nl : Nat} (η : Head ζ (.const .def nl)) : Prop :=
  ∀ us : Param nl → Nat,
    HR.const η us = denH E M H₁ H₂ HR us .nil (E.get η).defValue Fin.elim0 Fin.elim0 Fin.elim0

/-- **The relational rule `delta`** at a definition. -/
theorem hsound_delta (hE : EnvWF E) {nl : Nat} {η : Head ζ (.const .def nl)}
    (hv : DefValidH E M H₁ H₂ HR η) (hv₁ : DefValid E M.M₁ H₁ η) (hv₂ : DefValid E M.M₂ H₂ η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (ls : Fin nl → Level ℓ)
    (ihv : HSound E M H₁ H₂ HR ν Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed) :
    HSound E M H₁ H₂ HR ν Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hV := (hE.entryWF η).value
  have heq : denH E M H₁ H₂ HR ν Γ (.const η ls) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR ν Γ (E.get η).defValue{ls}.wkClosed γ₁ γ₂ ρ := by
    rw [denH_closed_inst hE hV ls hΓ γ₁ γ₂ ρ, denH_const]
    exact hv _
  have e₁ : den E M.M₁ H₁ ν Γ (.const η ls) γ₁ = den E M.M₁ H₁ ν Γ (E.get η).defValue{ls}.wkClosed γ₁ := by
    rw [den_closed_inst hE hV ls hΓ γ₁, den_const]
    exact hv₁ _
  have e₂ : den E M.M₂ H₂ ν Γ (.const η ls) γ₂ = den E M.M₂ H₂ ν Γ (E.get η).defValue{ls}.wkClosed γ₂ := by
    rw [den_closed_inst hE hV ls hΓ γ₂, den_const]
    exact hv₂ _
  refine ⟨heq, ?_⟩
  rw [heq, e₁, e₂]
  exact (ihv γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

variable (E M H₁ H₂ HR ν) in
/-- The validity of every head of `E`, relationally (and of definitions in both models). -/
structure HHeadOK : Prop where
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ConstValidH E M H₁ H₂ HR η
  defn : ∀ {nl : Nat} (η : Head ζ (.const .def nl)), DefValidH E M H₁ H₂ HR η
  defn₁ : ∀ {nl : Nat} (η : Head ζ (.const .def nl)), DefValid E M.M₁ H₁ η
  defn₂ : ∀ {nl : Nat} (η : Head ζ (.const .def nl)), DefValid E M.M₂ H₂ η
  quot : ∀ η : Head ζ .quot, HQuotRulesAt E M H₁ H₂ HR ν η
  ind : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), HIndRulesAt E M H₁ H₂ HR ν η

/-- **Valid heads give the relational head rules.** -/
theorem hheadSound_of_ok (hE : EnvWF E) (hok : HHeadOK E M H₁ H₂ HR ν) :
    HHeadSound E M H₁ H₂ HR ν where
  const hΓ _ _ := hsound_const hE (hok.const _) hΓ _
  ind := fun {_ _ _ η} => (hok.ind η).ind
  ctor := fun {_ _ _ η} => (hok.ind η).ctor
  recr := fun {_ _ _ η} => (hok.ind η).recr
  etaStruct := fun {_ _ _ η} => (hok.ind η).etaStruct
  iota := fun {_ _ _ η} => (hok.ind η).iota
  quot := fun {_ _ η} => (hok.quot η).quot
  quotMk := fun {_ _ η} => (hok.quot η).quotMk
  quotLift := fun {_ _ η} => (hok.quot η).quotLift
  quotInd := fun {_ _ η} => (hok.quot η).quotInd
  quotIota := fun {_ _ η} => (hok.quot η).quotIota
  delta hΓ _ _ _ ihv := hsound_delta hE (hok.defn _) (hok.defn₁ _) (hok.defn₂ _) hΓ _ ihv

end NaturalModel.HRelStruct
