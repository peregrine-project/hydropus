import NaturalModel.Disp

/-!
# Two-sided displays over a pair of `LeanModel`s

The product of two `LeanModel`s is not a `LeanModel`: the family of a
`Π` over a pair of codes may depend on both arguments. A two-sided display `D : Disp₂ M N`
assigns to each pair of codes `A₁ : M.U ℓ₁`, `A₂ : N.U ℓ₂` a type `D.Ty A₁ A₂` of displayed
types (relations, for the relational model), and to each displayed type and pair of elements
`x₁ : M.El A₁`, `x₂ : N.El A₂` a type `D.Tm AD x₁ x₂` of displayed elements (witnesses of
relatedness). The type formers are displayed over pairs of codes built componentwise:

* universes: `univD ℓ : Ty (M.univ ℓ) (N.univ ℓ)` and `univDEquiv`;
* `Π`: `piD AD BD : Ty (M.pi A₁ B₁) (N.pi A₂ B₂)` with `BD` indexed by related arguments,
  application `appD`;
* `Σ`, equality, truncation, quotients, finite enumerations as in `Disp`;
* W-types over a displayed pair of polynomials (`IPolyD₂`), with `supD` and `WD_ind`.

`Ty` takes codes of possibly different levels `ℓ₁`, `ℓ₂` (the levels of the two polynomials of
an `IPolyD₂` are fields of the polynomials and need not be equal as terms); the type formers
are asked only over codes of equal levels, which is the case for the two interpretations of the
same expression.

`Disp₂ M N` extends `ModelCore.Disp₂ M.toModelCore N.toModelCore` (`NaturalModel/ModelCore.lean`):
`Ty`, `Tm`, the displayed universe and displayed `Π` with application.
-/

namespace NaturalModel

universe w₁ w₂ v

namespace LeanModel

variable (M : LeanModel.{w₁}) (N : LeanModel.{w₂})

/-- A two-sided displayed indexed polynomial over `P` and `Q`. -/
structure IPolyD₂ {k : Nat} (P : M.Poly k) (Q : N.Poly k)
    (Ty : {ℓ₁ ℓ₂ : Nat} → M.U ℓ₁ → N.U ℓ₂ → Type v)
    (Tm : {ℓ₁ ℓ₂ : Nat} → {A₁ : M.U ℓ₁} → {A₂ : N.U ℓ₂} → Ty A₁ A₂ → M.El A₁ → N.El A₂ →
      Type v) : Type (max w₁ w₂ v) where
  ID : Ty P.I Q.I
  AD : (i₁ : M.El P.I) → (i₂ : N.El Q.I) → Tm ID i₁ i₂ → Ty (P.A i₁) (Q.A i₂)
  BD : (i₁ : M.El P.I) → (i₂ : N.El Q.I) → (id : Tm ID i₁ i₂) → (a₁ : M.El (P.A i₁)) →
    (a₂ : N.El (Q.A i₂)) → Tm (AD i₁ i₂ id) a₁ a₂ → Ty (P.B i₁ a₁) (Q.B i₂ a₂)
  srcD : (i₁ : M.El P.I) → (i₂ : N.El Q.I) → (id : Tm ID i₁ i₂) → (a₁ : M.El (P.A i₁)) →
    (a₂ : N.El (Q.A i₂)) → (ad : Tm (AD i₁ i₂ id) a₁ a₂) → (b₁ : M.El (P.B i₁ a₁)) →
    (b₂ : N.El (Q.B i₂ a₂)) → Tm (BD i₁ i₂ id a₁ a₂ ad) b₁ b₂ →
    Tm ID (P.src i₁ a₁ b₁) (Q.src i₂ a₂ b₂)

/-- **A two-sided displayed structure over a pair of `LeanModel`s.** -/
structure Disp₂ : Type (max w₁ w₂ (v + 1)) extends
    Metalean.StructSemantics.ModelCore.Disp₂.{w₁, w₂, v} M.toModelCore N.toModelCore where
  /-- Displayed `Σ`. -/
  sigD : {ℓ ℓ' : Nat} → {A₁ : M.U ℓ} → {A₂ : N.U ℓ} → {B₁ : M.El A₁ → M.U ℓ'} →
    {B₂ : N.El A₂ → N.U ℓ'} → (AD : Ty A₁ A₂) →
    ((x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂)) →
    Ty (M.sig A₁ B₁) (N.sig A₂ B₂)
  /-- Displayed pairs. -/
  pairD : ∀ {ℓ ℓ' : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} {B₁ : M.El A₁ → M.U ℓ'}
    {B₂ : N.El A₂ → N.U ℓ'} (AD : Ty A₁ A₂)
    (BD : (x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂))
    {x₁ : M.El A₁} {x₂ : N.El A₂} {y₁ : M.El (B₁ x₁)} {y₂ : N.El (B₂ x₂)} (xd : Tm AD x₁ x₂),
    Tm (BD x₁ x₂ xd) y₁ y₂ →
      Tm (sigD AD BD) ((M.sigEquiv A₁ B₁).symm ⟨x₁, y₁⟩) ((N.sigEquiv A₂ B₂).symm ⟨x₂, y₂⟩)
  /-- Displayed first projection. -/
  fstD : ∀ {ℓ ℓ' : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} {B₁ : M.El A₁ → M.U ℓ'}
    {B₂ : N.El A₂ → N.U ℓ'} (AD : Ty A₁ A₂)
    (BD : (x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂))
    {p₁ : M.El (M.sig A₁ B₁)} {p₂ : N.El (N.sig A₂ B₂)},
    Tm (sigD AD BD) p₁ p₂ → Tm AD (M.sigEquiv A₁ B₁ p₁).1 (N.sigEquiv A₂ B₂ p₂).1
  /-- Displayed second projection. -/
  sndD : ∀ {ℓ ℓ' : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} {B₁ : M.El A₁ → M.U ℓ'}
    {B₂ : N.El A₂ → N.U ℓ'} (AD : Ty A₁ A₂)
    (BD : (x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂))
    {p₁ : M.El (M.sig A₁ B₁)} {p₂ : N.El (N.sig A₂ B₂)} (pd : Tm (sigD AD BD) p₁ p₂),
    Tm (BD _ _ (fstD AD BD pd)) (M.sigEquiv A₁ B₁ p₁).2 (N.sigEquiv A₂ B₂ p₂).2
  /-- Displayed equality over displayed endpoints. -/
  eqD : {ℓ : Nat} → {A₁ : M.U ℓ} → {A₂ : N.U ℓ} → (AD : Ty A₁ A₂) → {a₁ b₁ : M.El A₁} →
    {a₂ b₂ : N.El A₂} → Tm AD a₁ a₂ → Tm AD b₁ b₂ → Ty (M.eq A₁ a₁ b₁) (N.eq A₂ a₂ b₂)
  /-- Displayed reflexivity. -/
  reflD : ∀ {ℓ : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} (AD : Ty A₁ A₂) {a₁ : M.El A₁}
    {a₂ : N.El A₂} (ad : Tm AD a₁ a₂) (e₁ : M.El (M.eq A₁ a₁ a₁)) (e₂ : N.El (N.eq A₂ a₂ a₂)),
    Tm (eqD AD ad ad) e₁ e₂
  /-- Displayed truncation. -/
  truncD : {ℓ : Nat} → {A₁ : M.U ℓ} → {A₂ : N.U ℓ} → Ty A₁ A₂ → Ty (M.trunc A₁) (N.trunc A₂)
  truncInD : ∀ {ℓ : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} (AD : Ty A₁ A₂) {x₁ : M.El A₁}
    {x₂ : N.El A₂} (_ : Tm AD x₁ x₂) (t₁ : M.El (M.trunc A₁)) (t₂ : N.El (N.trunc A₂)),
    Tm (truncD AD) t₁ t₂
  /-- Displayed quotients. -/
  quotD : {ℓ : Nat} → {A₁ : M.U ℓ} → {A₂ : N.U ℓ} → {r₁ : M.El A₁ → M.El A₁ → M.U 0} →
    {r₂ : N.El A₂ → N.El A₂ → N.U 0} → (AD : Ty A₁ A₂) →
    (∀ a₁ b₁ a₂ b₂, Tm AD a₁ a₂ → Tm AD b₁ b₂ → Ty (r₁ a₁ b₁) (r₂ a₂ b₂)) →
    Ty (M.quot A₁ r₁) (N.quot A₂ r₂)
  quotMkD : ∀ {ℓ : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} {r₁ : M.El A₁ → M.El A₁ → M.U 0}
    {r₂ : N.El A₂ → N.El A₂ → N.U 0} (AD : Ty A₁ A₂)
    (rD : ∀ a₁ b₁ a₂ b₂, Tm AD a₁ a₂ → Tm AD b₁ b₂ → Ty (r₁ a₁ b₁) (r₂ a₂ b₂))
    {a₁ : M.El A₁} {a₂ : N.El A₂} (_ : Tm AD a₁ a₂),
    Tm (quotD AD rD) ((M.quotEquiv A₁ r₁).symm (Quot.mk _ a₁))
      ((N.quotEquiv A₂ r₂).symm (Quot.mk _ a₂))
  /-- Displayed finite enumerations: the relation between tags. -/
  finD : (n : Nat) → Ty (M.fin n) (N.fin n)
  /-- Equal tags are related. -/
  finInD : ∀ (n : Nat) (c₁ : M.El (M.fin n)) (c₂ : N.El (N.fin n)),
    M.finEquiv n c₁ = N.finEquiv n c₂ → Tm (finD n) c₁ c₂
  /-- Displayed W-types. -/
  WD : {k : Nat} → {P : M.Poly k} → {Q : N.Poly k} → (PD : IPolyD₂ M N P Q Ty Tm) →
    (i₁ : M.El P.I) → (i₂ : N.El Q.I) → Tm PD.ID i₁ i₂ → Ty (M.W P i₁) (N.W Q i₂)
  /-- The displayed constructor: related shapes and pointwise related children. -/
  supD : ∀ {k : Nat} {P : M.Poly k} {Q : N.Poly k} (PD : IPolyD₂ M N P Q Ty Tm)
    {i₁ : M.El P.I} {i₂ : N.El Q.I} (id : Tm PD.ID i₁ i₂)
    {a₁ : M.El (P.A i₁)} {a₂ : N.El (Q.A i₂)} (ad : Tm (PD.AD i₁ i₂ id) a₁ a₂)
    {f₁ : (b : M.El (P.B i₁ a₁)) → M.El (M.W P (P.src i₁ a₁ b))}
    {f₂ : (b : N.El (Q.B i₂ a₂)) → N.El (N.W Q (Q.src i₂ a₂ b))},
    (∀ b₁ b₂ (bd : Tm (PD.BD i₁ i₂ id a₁ a₂ ad) b₁ b₂),
      Tm (WD PD _ _ (PD.srcD i₁ i₂ id a₁ a₂ ad b₁ b₂ bd)) (f₁ b₁) (f₂ b₂)) →
    Tm (WD PD i₁ i₂ id) (M.sup P a₁ f₁) (N.sup Q a₂ f₂)
  /-- Displayed elements of a W-type are generated by the displayed constructor. -/
  WD_ind : ∀ {k : Nat} {P : M.Poly k} {Q : N.Poly k} (PD : IPolyD₂ M N P Q Ty Tm)
    (C : ∀ i₁ i₂ (id : Tm PD.ID i₁ i₂) (x₁ : M.El (M.W P i₁)) (x₂ : N.El (N.W Q i₂)),
      Tm (WD PD i₁ i₂ id) x₁ x₂ → Prop),
    (∀ i₁ i₂ (id : Tm PD.ID i₁ i₂) (a₁ : M.El (P.A i₁)) (a₂ : N.El (Q.A i₂))
      (ad : Tm (PD.AD i₁ i₂ id) a₁ a₂)
      (f₁ : (b : M.El (P.B i₁ a₁)) → M.El (M.W P (P.src i₁ a₁ b)))
      (f₂ : (b : N.El (Q.B i₂ a₂)) → N.El (N.W Q (Q.src i₂ a₂ b)))
      (fd : ∀ b₁ b₂ (bd : Tm (PD.BD i₁ i₂ id a₁ a₂ ad) b₁ b₂),
        Tm (WD PD _ _ (PD.srcD i₁ i₂ id a₁ a₂ ad b₁ b₂ bd)) (f₁ b₁) (f₂ b₂)),
      (∀ b₁ b₂ bd, C _ _ _ (f₁ b₁) (f₂ b₂) (fd b₁ b₂ bd)) →
        C i₁ i₂ id (M.sup P a₁ f₁) (N.sup Q a₂ f₂) (supD PD id ad fd)) →
    ∀ i₁ i₂ id x₁ x₂ xd, C i₁ i₂ id x₁ x₂ xd

end LeanModel

end NaturalModel
