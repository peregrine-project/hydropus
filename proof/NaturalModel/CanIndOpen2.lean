import NaturalModel.CanIndOpen
import NaturalModel.CanIndR
import NaturalModel.CanFO

open Metalean.OldSet

/-!
# Constructors and recursors of glued blocks in `COpen`

`copen_of_glue2`: if every inductive head of the environment denotes glued codes, has no indices
and only recursive fields of arity `0`, the constructor and recursor fields of `COpen` hold
(`cr_indCtor`, `cr_indRecr`); the remaining conditions (`GOpenQ`) are those of the constants and
of the quotient operations. `can_closed_firstorder_glue2` is first-order canonicity under these
conditions.

Propositional blocks are included: neither `cr_indCtor` nor `cr_indRecr` depends on the level of
the block, and `RecAllowed` (large elimination of subsingletons such as `True`, `False`, `And`,
structures with propositional fields) is a premise of the recursor rule itself. The major premise
of a recursor on a proof is `≡` to a constructor by the glued relation (D7 is not needed as a
separate step).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

set_option hygiene false in
local notation:65 "⊩[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead => CMot E ε Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩[" Γ "] " e:51 " : " t:lead => CMot E ε Γ e e t
set_option hygiene false in
local notation:65 "⊩⊢[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead =>
  (E[Γ] ⊢ e₁ ≡ e₂ : t) ∧ CMot E ε Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩⊢[" Γ "] " e:51 " : " t:lead => (E[Γ] ⊢ e : t) ∧ CMot E ε Γ e e t

variable (ε E) in
/-- The fields of `COpen` other than the constructors and recursors. -/
structure GOpenQ : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩⊢[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `quotMkDF`. -/
  quotMk : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩⊢[Γ] a₁ ≡ a₂ : α₁) →
    ⊩[Γ] .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  /-- Closure under `quotLiftDF`. -/
  quotLift : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l₁) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩⊢[Γ] β₁ ≡ β₂ : .sort l₂) →
    (⊩⊢[Γ] f₁ ≡ f₂ : .forallE α₁ β₁.wk) →
    (⊩⊢[Γ] h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    (⊩⊢[Γ] a₁ ≡ a₂ : .quot η l₁ α₁ r₁) →
    ⊩[Γ] .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  /-- Closure under `quotIndDF`. -/
  quotInd : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) →
    (⊩⊢[Γ] β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁) → (⊩⊢[Γ] f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁) →
    (⊩⊢[Γ] a₁ ≡ a₂ : .quot η l α₁ r₁) → (⊩⊢[Γ] .app β₁ a₁ ≡ .app β₂ a₂ : .prop) →
    ⊩[Γ] .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁


/-- The class of glued blocks: glued atoms, no indices, recursive fields of arity `0`. -/
structure GlueBlocks (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) : Prop where
  atoms : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), GlueAtoms E ε ι η
  noIdx : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) t, ι.nindices t = 0
  arity0 : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) s c f, (ι.ctors s c).recursiveArity f = 0

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **`COpen` from glued blocks**: constructors and recursors are discharged. -/
theorem copen_of_glue2 (G : GOpenQ E ε) (B : GlueBlocks E ε) : COpen E ε where
  const := G.const
  ctor := @fun _ _ _ η _ _ _ _ _ _ _ _ _ _ _ h0' h1 h2 h3 h4 h5 =>
    cr_indCtor _ hrule hE (B.atoms η) (B.arity0 η)
      (Defeq.ctorDF (fun p => (h0' p).1) (fun f => (h1 f).1) (fun f => (h2 f).1) (fun f => (h3 f).1)
        (fun f => (h4 f).1) h5.1) (fun f => (h2 f).1.left) (fun f => (h4 f).1.left)
      (fun f => (h3 f).1.left) (fun f => (h1 f).2.1)
      (fun f => (h2 f).2.1)
  recr := @fun _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ hall h1 h2 h3 h4 h5 h6 =>
    cr_indRecr hrule hE (B.atoms η) (B.noIdx η) (B.arity0 η) hall (fun p => (h1 p).1)
      (fun s => (h2 s).1) (fun s c => (h3 s c).1) (fun i => (h4 i).1) h5.1 h6.1
      (fun s c => (h3 s c).2.1) h5.2.1
  quotMk := G.quotMk
  quotLift := G.quotLift
  quotInd := G.quotInd

/-- **Canonicity at first-order types** for environments of glued blocks, under the conditions
of the constants and quotient operations. -/
theorem can_closed_firstorder_glue2 (G : GOpenQ E ε) (B : GlueBlocks E ε) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) (hA : FOCode E ε (cden E ε ![] A)) : HCanon E A t :=
  can_closed_firstorder hrule hE (copen_of_glue2 hrule hE G B) ht hA

/-- **Head canonicity** for environments of glued blocks. -/
theorem can_head_glue2 (G : GOpenQ E ε) (B : GlueBlocks E ε) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is :=
  can_head hrule hE (copen_of_glue2 hrule hE G B) (B.atoms η) ht

/-- **Consistency**: no closed term of an empty glued block (`False`). -/
theorem can_empty_glue2 (G : GOpenQ E ε) (B : GlueBlocks E ε) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hs : ι.nctors s = 0)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 0}
    {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False :=
  can_empty hrule hE (copen_of_glue2 hrule hE G B) (B.atoms η) hs ht

end NaturalModel.Can
