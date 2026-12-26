import NaturalModel.CanIndG

open Metalean.OldSet

/-!
# The constructor condition of `COpen` for glued blocks

`copen_of_glue`: if every inductive head of the environment denotes glued codes (`GlueAtoms`) and
every recursive field has arity `0`, the constructor field of `COpen` holds (`cr_indCtor`); the
other fields (`GOpen`: constants, recursors, quotient operations) remain conditions.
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
/-- The fields of `COpen` other than the constructors. -/
structure GOpen : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩⊢[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `recrDF`. -/
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, ⊩⊢[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, ⊩⊢[Γ] ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, ⊩⊢[Γ] mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ⊩⊢[Γ] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (⊩⊢[Γ] maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) →
    (⊩⊢[Γ] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) →
    ⊩[Γ] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁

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


variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **`COpen` from the glued atoms**: the constructor condition holds for glued blocks with
recursive fields of arity `0`. -/
theorem copen_of_glue (G : GOpen E ε)
    (hG : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), GlueAtoms E ε ι η)
    (h0 : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) s c f, (ι.ctors s c).recursiveArity f = 0) :
    COpen E ε where
  const := G.const
  ctor := @fun _ _ _ η _ _ _ _ _ _ _ _ _ _ _ h0' h1 h2 h3 h4 h5 =>
    cr_indCtor _ hrule hE (hG η) (h0 η)
      (Defeq.ctorDF (fun p => (h0' p).1) (fun f => (h1 f).1) (fun f => (h2 f).1) (fun f => (h3 f).1)
        (fun f => (h4 f).1) h5.1) (fun f => (h2 f).1.left) (fun f => (h4 f).1.left)
      (fun f => (h3 f).1.left) (fun f => (h1 f).2.1)
      (fun f => (h2 f).2.1)
  recr := G.recr
  quotMk := G.quotMk
  quotLift := G.quotLift
  quotInd := G.quotInd

end NaturalModel.Can
