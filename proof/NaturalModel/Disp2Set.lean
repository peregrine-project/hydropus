import NaturalModel.RelDisp
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness

open Metalean.OldSet

/-!
# Two-sided displays over the set model: interpretation and the abstraction theorem

Two interpretations `ε₁`, `ε₂` of Metalean's atoms (constants, inductive types, constructors,
recursors, quotients) give two set-model denotations of each expression. A displayed
interpretation `I : DispInterp₂ D ε₁ ε₂` interprets a context `Γ` at a pair of valuations
`γ₁`, `γ₂` as a type `I.ctx Γ γ₁ γ₂` of witnesses that the valuations are related, and a type
expression `A` as a displayed type `I.ty Γ γ₁ γ₂ γd A` over the pair of its denotations.
Extension of related valuations by related values is `I.snoc`.

`FundamentalLemma₂` (the abstraction theorem): every derivable
`Γ ⊢ t : A` has, at related valuations, a displayed element over the two denotations of `t`.

The proof is by induction on Metalean's `Defeq` judgement with the cross-related motive
`AbsMotive I Γ e₁ e₂ t`: the denotation of `e₁` under `ε₁, γ₁` is related to the denotation of
`e₂` under `ε₂, γ₂`. Each rule is a lemma, such as `case_var`. The rules split into three groups.

* Conversion rules (`symm`, `trans`, `beta`, `zeta`, `eta`, `etaStruct`, `proofIrrel`, `iota`,
  `quotIota`, `delta`): one premise types the right-hand side; Metalean's soundness theorem on
  each side identifies the denotations (`case_conv`, `case_symm`, `case_trans`,
  `case_proofIrrel`).
* Type formers and type-directed rules (`var`, `sortDF`, `forallEDF`, `indDF`, `quotDF`,
  `lamDF`, `appDF`, `defeqDF`): from the laws of the interpretation (`DispInterp₂.Laws`): the
  relation at a variable is the one of the context, any two types are related at a universe,
  `Π` is pointwise (`app`, `lam`, with instantiation of the codomain), and the relation at a
  type depends on the type only up to definitional equality.
* Atoms (`constDF`, `ctorDF`, `recrDF`, `quotMkDF`, `quotLiftDF`, `quotIndDF`): open, as the
  hypotheses `OpenCases` (relatedness of the two interpretations of the atoms; for constants
  this is the hypothesis that the operations preserve the relation).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet LeanModel

universe u v

variable {ζ : Sigs}

/-- Relatedness of two sets at a displayed type: both are elements and a displayed element
exists. -/
def RelZ (D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u}) {ℓ₁ ℓ₂ : Nat}
    {A₁ : SU.{u} ℓ₁} {A₂ : SU.{u} ℓ₂} (AD : D.Ty A₁ A₂) (x₁ x₂ : ZFSet.{u}) : Prop :=
  ∃ (h₁ : x₁ ∈ A₁.1) (h₂ : x₂ ∈ A₂.1), Nonempty (D.Tm AD ⟨x₁, h₁⟩ ⟨x₂, h₂⟩)

/-- **A displayed interpretation over two interpretations of the atoms.** -/
structure DispInterp₂ (D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u})
    (ε₁ ε₂ : Atom ζ 0 → ZFSet.{u}) where
  /-- Witnesses that two valuations of a context are related. -/
  ctx : {n : Nat} → Ctx ζ 0 0 n → (Fin n → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Type v
  /-- The displayed type of a type expression over its two denotations. -/
  ty : {n : Nat} → (Γ : Ctx ζ 0 0 n) → (γ₁ γ₂ : Fin n → ZFSet.{u}) → ctx Γ γ₁ γ₂ →
    (A : Expr ζ 0 n) → (ℓ : Nat) → (h₁ : ε₁[![]; γ₁]⟦A⟧ ∈ S_ ℓ) →
    (h₂ : ε₂[![]; γ₂]⟦A⟧ ∈ S_ ℓ) → D.Ty (ℓ₁ := ℓ) (ℓ₂ := ℓ) ⟨_, h₁⟩ ⟨_, h₂⟩
  /-- Extension of related valuations by related values. -/
  snoc : {n : Nat} → {Γ : Ctx ζ 0 0 n} → {γ₁ γ₂ : Fin n → ZFSet.{u}} → (γd : ctx Γ γ₁ γ₂) →
    {A : Expr ζ 0 n} → {x₁ x₂ : ZFSet.{u}} →
    (∃ ℓ h₁ h₂, RelZ D (ty Γ γ₁ γ₂ γd A ℓ h₁ h₂) x₁ x₂) →
    ctx (Γ.snoc A) (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂)

namespace DispInterp₂

variable {D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u}} {ε₁ ε₂ : Atom ζ 0 → ZFSet.{u}}
  (I : DispInterp₂ D ε₁ ε₂)

/-- Relatedness at a type expression, at some level. -/
def rel {n : Nat} (Γ : Ctx ζ 0 0 n) (γ₁ γ₂ : Fin n → ZFSet.{u}) (γd : I.ctx Γ γ₁ γ₂)
    (A : Expr ζ 0 n) (x₁ x₂ : ZFSet.{u}) : Prop :=
  ∃ ℓ h₁ h₂, RelZ D (I.ty Γ γ₁ γ₂ γd A ℓ h₁ h₂) x₁ x₂

theorem rel_congr {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} {γd : I.ctx Γ γ₁ γ₂}
    {A : Expr ζ 0 n} {x₁ x₂ y₁ y₂ : ZFSet.{u}} (e₁ : x₁ = y₁) (e₂ : x₂ = y₂)
    (h : I.rel Γ γ₁ γ₂ γd A x₁ x₂) : I.rel Γ γ₁ γ₂ γd A y₁ y₂ := by
  subst e₁ e₂; exact h

theorem rel_mem {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} {γd : I.ctx Γ γ₁ γ₂}
    {A : Expr ζ 0 n} {x₁ x₂ : ZFSet.{u}} (h : I.rel Γ γ₁ γ₂ γd A x₁ x₂) :
    x₁ ∈ ε₁[![]; γ₁]⟦A⟧ ∧ x₂ ∈ ε₂[![]; γ₂]⟦A⟧ := by
  obtain ⟨_, _, _, h₁, h₂, _⟩ := h
  exact ⟨h₁, h₂⟩

/-- The motive of the abstraction theorem: at related valuations, the first denotation of `e₁`
is related to the second denotation of `e₂` at `t`. -/
def AbsMotive {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  ∀ (γ₁ γ₂ : Fin n → ZFSet.{u}), ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    ∀ γd : I.ctx Γ γ₁ γ₂, I.rel Γ γ₁ γ₂ γd t (ε₁[![]; γ₁]⟦e₁⟧) (ε₂[![]; γ₂]⟦e₂⟧)

/-- **The laws of a displayed interpretation** used by the type-former cases. -/
structure Laws (E : Env ζ) : Prop where
  /-- Relatedness does not depend on the level at which a type is read. -/
  level : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (A : Expr ζ 0 n) (ℓ : Nat) h₁ h₂ (ℓ' : Nat) h₁' h₂' (x₁ x₂ : ZFSet.{u}),
    RelZ D (I.ty Γ γ₁ γ₂ γd A ℓ h₁ h₂) x₁ x₂ → RelZ D (I.ty Γ γ₁ γ₂ γd A ℓ' h₁' h₂') x₁ x₂
  /-- Related valuations are related at the types of the context. -/
  var : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (v : Fin n) (l : Level 0), ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    E[Γ] ⊢ Γ.get v : .sort l → I.rel Γ γ₁ γ₂ γd (Γ.get v) (γ₁ v) (γ₂ v)
  /-- Any two types of a universe are related at it. -/
  sort : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (l : Level 0) (a₁ a₂ : ZFSet.{u}), ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    a₁ ∈ S_ (l.eval ![]) → a₂ ∈ S_ (l.eval ![]) → I.rel Γ γ₁ γ₂ γd (.sort l) a₁ a₂
  /-- The relation at a type is invariant under definitional equality of types. -/
  defeq : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (A B : Expr ζ 0 n) (l : Level 0) (x₁ x₂ : ZFSet.{u}), ε₁[![]] ⊨ γ₁ : Γ →
    ε₂[![]] ⊨ γ₂ : Γ → E[Γ] ⊢ A ≡ B : .sort l → I.rel Γ γ₁ γ₂ γd A x₁ x₂ →
    I.rel Γ γ₁ γ₂ γd B x₁ x₂
  /-- Related functions applied to related arguments are related at the instantiated
  codomain. -/
  app : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)) (l₁ l₂ : Level 0) (f₁ f₂ : ZFSet.{u})
    (a₁ a₂ : Expr ζ 0 n), ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    E[Γ] ⊢ A : .sort l₁ → E[Γ.snoc A] ⊢ B : .sort l₂ → E[Γ] ⊢ a₁ ≡ a₂ : A →
    I.rel Γ γ₁ γ₂ γd (.forallE A B) f₁ f₂ →
    I.rel Γ γ₁ γ₂ γd A (ε₁[![]; γ₁]⟦a₁⟧) (ε₂[![]; γ₂]⟦a₂⟧) →
    I.rel Γ γ₁ γ₂ γd (B.inst a₁) (Aczel.app f₁ (ε₁[![]; γ₁]⟦a₁⟧))
      (Aczel.app f₂ (ε₂[![]; γ₂]⟦a₂⟧))
  /-- Functions sending related arguments to related results are related. -/
  lam : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
    (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)) (l₁ l₂ : Level 0) (b₁ b₂ : ZFSet.{u} → ZFSet.{u}),
    ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    E[Γ] ⊢ A : .sort l₁ → E[Γ.snoc A] ⊢ B : .sort l₂ →
    (∀ x₁ x₂ (r : I.rel Γ γ₁ γ₂ γd A x₁ x₂),
      I.rel (Γ.snoc A) (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (I.snoc γd r) B (b₁ x₁) (b₂ x₂)) →
    Aczel.lam (ε₁[![]; γ₁]⟦A⟧) b₁ ∈ ε₁[![]; γ₁]⟦.forallE A B⟧ →
    Aczel.lam (ε₂[![]; γ₂]⟦A⟧) b₂ ∈ ε₂[![]; γ₂]⟦.forallE A B⟧ →
    I.rel Γ γ₁ γ₂ γd (.forallE A B) (Aczel.lam (ε₁[![]; γ₁]⟦A⟧) b₁)
      (Aczel.lam (ε₂[![]; γ₂]⟦A⟧) b₂)

end DispInterp₂

/-! ## Heads of the atom rules -/

/-- Expressions headed by a constructor. -/
def Expr.IsCtorHead {n : Nat} : Expr ζ 0 n → Prop
  | .ctor .. => True
  | _ => False

/-- Expressions headed by a recursor. -/
def Expr.IsRecrHead {n : Nat} : Expr ζ 0 n → Prop
  | .recr .. => True
  | _ => False

/-- Expressions headed by `Quot.mk`. -/
def Expr.IsQuotMkHead {n : Nat} : Expr ζ 0 n → Prop
  | .quotMk .. => True
  | _ => False

/-- Expressions headed by `Quot.lift`. -/
def Expr.IsQuotLiftHead {n : Nat} : Expr ζ 0 n → Prop
  | .quotLift .. => True
  | _ => False

/-- Expressions headed by `Quot.ind`. -/
def Expr.IsQuotIndHead {n : Nat} : Expr ζ 0 n → Prop
  | .quotInd .. => True
  | _ => False

namespace DispInterp₂

variable {D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u}} {ε₁ ε₂ : Atom ζ 0 → ZFSet.{u}}
  (I : DispInterp₂ D ε₁ ε₂)

/-- **The open cases**: the rules of the atoms. For constants (`constDF`), the hypothesis is
that the two interpretations of each constant are related at its type (the operations preserve
the relation); `OpenCases.const_of_closed` derives it from relatedness in the empty context. The
other fields are stated for every derivable judgement whose left-hand side has the head of the
rule. -/
structure OpenCases (E : Env ζ) : Prop where
  const : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) {kind : ConstKind} {nlevels : Nat}
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level 0) (l : Level 0),
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
    I.AbsMotive Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  ctor : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n), Expr.IsCtorHead e₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t
  recr : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n), Expr.IsRecrHead e₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t
  quotMk : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n), Expr.IsQuotMkHead e₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t
  quotLift : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n), Expr.IsQuotLiftHead e₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t
  quotInd : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n), Expr.IsQuotIndHead e₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t

section Cases

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE

/-- Conversion rules whose right-hand side is typed by a premise. -/
theorem case_conv {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (hd : E[Γ] ⊢ e₁ ≡ e₂ : t) (ih : I.AbsMotive Γ e₂ e₂ t) : I.AbsMotive Γ e₁ e₂ t :=
  fun γ₁ γ₂ hγ₁ hγ₂ γd =>
    I.rel_congr (soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁).eq.symm rfl (ih γ₁ γ₂ hγ₁ hγ₂ γd)

/-- `symm`. -/
theorem case_symm {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (ih : I.AbsMotive Γ e₁ e₂ t) : I.AbsMotive Γ e₂ e₁ t :=
  fun γ₁ γ₂ hγ₁ hγ₂ γd =>
    I.rel_congr (soundness hdecl₁ hrule₁ hE h γ₁ hγ₁).eq
      (soundness hdecl₂ hrule₂ hE h γ₂ hγ₂).eq.symm (ih γ₁ γ₂ hγ₁ hγ₂ γd)

/-- `trans`. -/
theorem case_trans {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ e₃ t : Expr ζ 0 n}
    (h₂ : E[Γ] ⊢ e₂ ≡ e₃ : t) (ih : I.AbsMotive Γ e₁ e₂ t) : I.AbsMotive Γ e₁ e₃ t :=
  fun γ₁ γ₂ hγ₁ hγ₂ γd =>
    I.rel_congr rfl (soundness hdecl₂ hrule₂ hE h₂ γ₂ hγ₂).eq (ih γ₁ γ₂ hγ₁ hγ₂ γd)

/-- `proofIrrel`: proofs of a proposition are equal in the set model. -/
theorem case_proofIrrel {n : Nat} {Γ : Ctx ζ 0 0 n} {p h₁ h₂ : Expr ζ 0 n}
    (hp : E[Γ] ⊢ p : .prop) (hh₁ : E[Γ] ⊢ h₁ : p) (hh₂ : E[Γ] ⊢ h₂ : p)
    (ih : I.AbsMotive Γ h₁ h₁ p) : I.AbsMotive Γ h₁ h₂ p := by
  intro γ₁ γ₂ hγ₁ hγ₂ γd
  refine I.rel_congr rfl ?_ (ih γ₁ γ₂ hγ₁ hγ₂ γd)
  exact eq_of_mem_truth (soundness hdecl₂ hrule₂ hE hp γ₂ hγ₂).mem
    (soundness hdecl₂ hrule₂ hE hh₁ γ₂ hγ₂).mem (soundness hdecl₂ hrule₂ hE hh₂ γ₂ hγ₂).mem

variable {I} (hL : I.Laws E)
include hL

/-- Judgements at a universe (`sortDF`, `forallEDF`, `indDF`, `quotDF`). -/
theorem case_sort {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ : Expr ζ 0 n} {l : Level 0}
    (hd : E[Γ] ⊢ e₁ ≡ e₂ : .sort l) : I.AbsMotive Γ e₁ e₂ (.sort l) := by
  intro γ₁ γ₂ hγ₁ hγ₂ γd
  have s₁ := soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁
  have s₂ := soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂
  refine hL.sort γd l _ _ hγ₁ hγ₂ s₁.mem ?_
  rw [← s₂.eq]
  exact s₂.mem

/-- `var`. -/
theorem case_var {n : Nat} {Γ : Ctx ζ 0 0 n} {v : Fin n} {l : Level 0}
    (hv : E[Γ] ⊢ Γ.get v : .sort l) : I.AbsMotive Γ (.var v) (.var v) (Γ.get v) :=
  fun _ _ hγ₁ hγ₂ γd => hL.var γd v l hγ₁ hγ₂ hv

/-- `defeqDF`. -/
theorem case_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t₁ t₂ : Expr ζ 0 n} {l : Level 0}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) (ih : I.AbsMotive Γ e₁ e₂ t₁) :
    I.AbsMotive Γ e₁ e₂ t₂ :=
  fun γ₁ γ₂ hγ₁ hγ₂ γd => hL.defeq γd t₁ t₂ l _ _ hγ₁ hγ₂ ht (ih γ₁ γ₂ hγ₁ hγ₂ γd)

/-- `appDF`. -/
theorem case_app {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {f₁ f₂ a₁ a₂ t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : t) (ihf : I.AbsMotive Γ f₁ f₂ (.forallE t t'))
    (iha : I.AbsMotive Γ a₁ a₂ t) :
    I.AbsMotive Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) :=
  fun γ₁ γ₂ hγ₁ hγ₂ γd => hL.app γd t t' l₁ l₂ _ _ a₁ a₂ hγ₁ hγ₂ ht ht' ha
    (ihf γ₁ γ₂ hγ₁ hγ₂ γd) (iha γ₁ γ₂ hγ₁ hγ₂ γd)

/-- `lamDF`. -/
theorem case_lam {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {e₁' e₂' t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (ht' : E[Γ.snoc t₁] ⊢ t' : .sort l₂)
    (hd : E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t')
    (ih : I.AbsMotive (Γ.snoc t₁) e₁' e₂' t') :
    I.AbsMotive Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  intro γ₁ γ₂ hγ₁ hγ₂ γd
  have s₁ := soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁
  have s₂ := soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂
  have et : ε₂[![]; γ₂]⟦t₂⟧ = ε₂[![]; γ₂]⟦t₁⟧ :=
    (soundness hdecl₂ hrule₂ hE ht γ₂ hγ₂).eq.symm
  have ht₁ : E[Γ] ⊢ t₁ : .sort l₁ := ht.trans ht.symm
  show I.rel Γ γ₁ γ₂ γd _ (Aczel.lam (ε₁[![]; γ₁]⟦t₁⟧) fun x => ε₁[![]; Fin.snoc γ₁ x]⟦e₁'⟧)
    (Aczel.lam (ε₂[![]; γ₂]⟦t₂⟧) fun x => ε₂[![]; Fin.snoc γ₂ x]⟦e₂'⟧)
  rw [et]
  refine hL.lam γd t₁ t' l₁ l₂ _ _ hγ₁ hγ₂ ht₁ ht' ?_ s₁.mem ?_
  · intro x₁ x₂ r
    obtain ⟨hx₁, hx₂⟩ := I.rel_mem r
    exact ih _ _ (SemCtx.snoc hγ₁ hx₁) (SemCtx.snoc hγ₂ hx₂) (I.snoc γd r)
  · have h2 := s₂.mem
    rw [s₂.eq] at h2
    change Aczel.lam (ε₂[![]; γ₂]⟦t₂⟧) _ ∈ _ at h2
    rwa [et] at h2

end Cases

/-! ## The abstraction theorem -/

section Abstraction

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)
  {I} (hL : I.Laws E) (hO : I.OpenCases E)

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hO

/-- **The abstraction theorem** over Metalean derivations, for a displayed interpretation with
the laws `hL`, with the atom cases `hO` as hypotheses. -/
theorem abstraction {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : I.AbsMotive Γ e₁ e₂ t := by
  suffices H : E[Γ] ⊢ e₁ ≡ e₂ : t → I.AbsMotive Γ e₁ e₂ t from H h
  induction h with
  | var hv _ => exact fun _ => case_var hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hv
  | symm h ih => exact fun _ => case_symm I hdecl₁ hrule₁ hdecl₂ hrule₂ hE h (ih h)
  | trans h₁ h₂ ih₁ _ => exact fun _ => case_trans I hdecl₁ hrule₁ hdecl₂ hrule₂ hE h₂ (ih₁ h₁)
  | sortDF => exact fun hd => case_sort hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hd
  | constDF h _ => exact fun _ => hO.const _ _ _ _ h
  | indDF => exact fun hd => case_sort hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hd
  | ctorDF => exact fun hd => hO.ctor _ _ _ _ trivial hd
  | recrDF => exact fun hd => hO.recr _ _ _ _ trivial hd
  | appDF ht ht' _ ha _ _ _ ihf iha _ =>
    exact fun _ => case_app hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL ht ht' ha (ihf ‹_›) (iha ha)
  | lamDF ht ht' _ he _ _ _ _ ihe _ =>
    exact fun hd => case_lam hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL ht ht' hd (ihe he)
  | forallEDF => exact fun hd => case_sort hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hd
  | defeqDF ht he _ ihe => exact fun _ => case_defeq hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL ht (ihe he)
  | beta _ _ _ _ _ h _ _ _ _ _ ih =>
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | zeta _ _ _ h _ _ _ ih => exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | eta _ _ _ _ h _ _ _ _ ih =>
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | etaStruct =>
    rename_i h _ _ ih _
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | proofIrrel hp hh₁ hh₂ _ ih₁ _ =>
    exact fun _ => case_proofIrrel I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hp hh₁ hh₂ (ih₁ hh₁)
  | iota =>
    rename_i h _ _ _ _ _ _ _ ih
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | quotDF => exact fun hd => case_sort hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hd
  | quotMkDF => exact fun hd => hO.quotMk _ _ _ _ trivial hd
  | quotLiftDF => exact fun hd => hO.quotLift _ _ _ _ trivial hd
  | quotIndDF => exact fun hd => hO.quotInd _ _ _ _ trivial hd
  | quotIota =>
    rename_i h _ _ _ _ _ _ _ ih
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)
  | delta =>
    rename_i h _ ih
    exact fun hd => case_conv I hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ih h)

end Abstraction

/-- **The constant case from closed relatedness**: if the two interpretations of each constant
are related at its type in the empty context, and the relation at a weakened closed type is the
closed relation (`hwk`), the field `OpenCases.const` holds. -/
theorem const_of_closed {E : Env ζ} (γd₀ : I.ctx #t[] ![] ![])
    (hwk : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ : Fin n → ZFSet.{u}} (γd : I.ctx Γ γ₁ γ₂)
      (A : Expr ζ 0 0) (x₁ x₂ : ZFSet.{u}),
      I.rel #t[] ![] ![] γd₀ A x₁ x₂ → I.rel Γ γ₁ γ₂ γd A.wkClosed x₁ x₂)
    (hconst : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
      (ls : Fin nlevels → Level 0),
      I.rel #t[] ![] ![] γd₀ (E.get η).constType{ls} (ε₁ (.const η ls)) (ε₂ (.const η ls)))
    {n : Nat} (Γ : Ctx ζ 0 0 n) {kind : ConstKind} {nlevels : Nat}
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level 0) (l : Level 0)
    (_ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l) :
    I.AbsMotive Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed :=
  fun _ _ _ _ γd => hwk γd _ _ _ (hconst η ls)

end DispInterp₂

/-! ## The fundamental lemma of a two-sided display -/

/-- **The fundamental lemma** of a two-sided display (the abstraction theorem): every derivable
typing judgement has, at related valuations, a displayed element over the two denotations of
the term. -/
def FundamentalLemma₂ {E : Env ζ} {ε₁ ε₂ : Atom ζ 0 → ZFSet.{u}}
    (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
    (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)
    (D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u}) (I : DispInterp₂ D ε₁ ε₂) : Prop :=
  Nonempty <| ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) (l : Level 0)
    (hA : E[Γ] ⊢ A : .sort l) (ht : E[Γ] ⊢ t : A) (γ₁ γ₂ : Fin n → ZFSet.{u})
    (hγ₁ : ε₁[![]] ⊨ γ₁ : Γ) (hγ₂ : ε₂[![]] ⊨ γ₂ : Γ) (γd : I.ctx Γ γ₁ γ₂),
    D.Tm (I.ty Γ γ₁ γ₂ γd A (l.eval ![]) (soundness hdecl₁ hrule₁ hE hA γ₁ hγ₁).mem
        (soundness hdecl₂ hrule₂ hE hA γ₂ hγ₂).mem)
      (⟨ε₁[![]; γ₁]⟦t⟧, (soundness hdecl₁ hrule₁ hE ht γ₁ hγ₁).mem⟩ : ↥(ε₁[![]; γ₁]⟦A⟧))
      (⟨ε₂[![]; γ₂]⟦t⟧, (soundness hdecl₂ hrule₂ hE ht γ₂ hγ₂).mem⟩ : ↥(ε₂[![]; γ₂]⟦A⟧))

/-- **The fundamental lemma from the abstraction theorem**: for a displayed interpretation with
the laws, the fundamental lemma holds under the atom hypotheses. -/
theorem fundamental₂ {E : Env ζ} {ε₁ ε₂ : Atom ζ 0 → ZFSet.{u}}
    (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
    (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)
    {D : Disp₂.{u + 1, u + 1, v} setModel.{u} setModel.{u}} {I : DispInterp₂ D ε₁ ε₂}
    (hL : I.Laws E) (hO : I.OpenCases E) :
    FundamentalLemma₂ hdecl₁ hrule₁ hdecl₂ hrule₂ hE D I := by
  refine ⟨fun Γ t A l hA ht γ₁ γ₂ hγ₁ hγ₂ γd => Classical.choice ?_⟩
  obtain ⟨ℓ, h₁, h₂, hr⟩ :=
    DispInterp₂.abstraction hdecl₁ hrule₁ hdecl₂ hrule₂ hE hL hO ht γ₁ γ₂ hγ₁ hγ₂ γd
  obtain ⟨_, _, hn⟩ := hL.level γd A ℓ h₁ h₂ (l.eval ![]) _ _ _ _ hr
  exact hn

end NaturalModel.SetModel
