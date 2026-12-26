import NaturalModel.CanReal

open Metalean.OldSet

/-!
# The fundamental lemma of the glued model

`can_fundamental`: both sides of every derivable judgement `E[Γ] ⊢ e₁ ≡ e₂ : T` satisfy the
gluing judgement `CJ`. The typing facts used come from `zsoundness` at `canZ E` with the
environment's rules `ZRules (canZ E) E ε ![]`, and from Metalean's metatheory (substitution,
`TypeEq.forallE_inj`). The rules of the environment that are not proved are the fields of `COpen`:
constants, constructors, recursors and the quotient operations (as `AOpen` in the assembly model). For the
empty environment they hold vacuously and `can_closed_nil` is unconditional.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

variable (E ε) in
/-- The motive of the induction on derivations: both sides satisfy the gluing judgement. -/
def CMot {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ T : Expr ζ 0 n) : Prop :=
  CJ E ε Γ e₁ T ∧ CJ E ε Γ e₂ T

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
/-- **The open cases**: closure of the gluing judgement under the rules of the environment. -/
structure COpen : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩⊢[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `ctorDF`. -/
  ctor : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, ⊩⊢[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, ⊩⊢[Γ] fds₁ f ≡ fds₂ f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ⊩⊢[Γ] recFds₁ f ≡ recFds₂ f : (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, ⊩⊢[Γ] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, ⊩⊢[Γ] ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) →
    (⊩⊢[Γ] .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡ .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) : .sort (E.get η).block.level{ls}) →
    ⊩[Γ] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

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


section Sound

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **The fundamental lemma of the glued model**, with the environment's rules as hypotheses:
both sides of every derivable judgement satisfy the gluing judgement. -/
theorem can_fundamental (O : COpen E ε) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : CMot E ε Γ e₁ e₂ T := by
  induction h with
  | @var n Γ v l _ _ => exact ⟨cr_var Γ v, cr_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF => exact ⟨cr_sort hrule hE .sortDF, cr_sort hrule hE .sortDF⟩
  | indDF p q _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.indDF p q).left, cr_sort hrule hE (Defeq.indDF p q).right⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.forallEDF p q r).left,
      cr_sort hrule hE (Defeq.forallEDF p q r).right⟩
  | quotDF p q _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.quotDF p q).left, cr_sort hrule hE (Defeq.quotDF p q).right⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨cr_app hrule hE ht ht' ihf.1 iha.1,
      cr_conv hrule hE hi.symm (cr_app hrule hE ht ht' ihf.2 iha.2)⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨cr_lam hrule hE ht.left ht'₁ he₁.left ihe₁.1,
      cr_conv hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁)
        (cr_lam hrule hE ht.right ht'₂ he₂.right ihe₂.2)⟩
  | defeqDF hT _ _ ihe => exact ⟨cr_conv hrule hE hT ihe.1, cr_conv hrule hE hT ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he hi hres _ _ _ _ _ ihres =>
    exact ⟨cr_expand hrule hE (Defeq.beta ht ht' he' he hi hres) ihres.1, ihres.1⟩
  | zeta p0 p1 p2 p3 _ _ _ i3 => exact ⟨cr_expand hrule hE (Defeq.zeta p0 p1 p2 p3) i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ _ i4 =>
    exact ⟨cr_expand hrule hE (Defeq.eta p0 p1 p2 p3 p4) i4.1, i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta d0 _ i0 i1 => exact ⟨(O.const ⟨d0, i0⟩).1, i1.1⟩
  | constDF d0 i0 => exact O.const ⟨d0, i0⟩
  | ctorDF d0 d1 d2 d3 d4 d5 i0 i1 i2 i3 i4 i5 =>
    exact O.ctor (fun p => ⟨d0 p, i0 p⟩) (fun p => ⟨d1 p, i1 p⟩) (fun p => ⟨d2 p, i2 p⟩)
      (fun p => ⟨d3 p, i3 p⟩) (fun p => ⟨d4 p, i4 p⟩) ⟨d5, i5⟩
  | recrDF p0 d1 d2 d3 d4 d5 d6 i1 i2 i3 i4 i5 i6 =>
    exact O.recr p0 (fun p => ⟨d1 p, i1 p⟩) (fun p => ⟨d2 p, i2 p⟩)
      (fun p q => ⟨d3 p q, i3 p q⟩) (fun p => ⟨d4 p, i4 p⟩) ⟨d5, i5⟩ ⟨d6, i6⟩
  | quotMkDF d0 d1 d2 i0 i1 i2 => exact O.quotMk ⟨d0, i0⟩ ⟨d1, i1⟩ ⟨d2, i2⟩
  | quotLiftDF d0 d1 d2 d3 d4 d5 i0 i1 i2 i3 i4 i5 =>
    exact O.quotLift ⟨d0, i0⟩ ⟨d1, i1⟩ ⟨d2, i2⟩ ⟨d3, i3⟩ ⟨d4, i4⟩ ⟨d5, i5⟩
  | quotIndDF d0 d1 d2 d3 d4 d5 i0 i1 i2 i3 i4 i5 =>
    exact O.quotInd ⟨d0, i0⟩ ⟨d1, i1⟩ ⟨d2, i2⟩ ⟨d3, i3⟩ ⟨d4, i4⟩ ⟨d5, i5⟩

/-- The fundamental lemma for typing judgements. -/
theorem can_fundamental_typing (O : COpen E ε) {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n}
    (h : E[Γ] ⊢ t : A) : CJ E ε Γ t A :=
  (can_fundamental hrule hE O h).1

/-- **Closed terms**: `(A, t)` realises `⟦t⟧` at `⟦A⟧`. -/
theorem can_closed (O : COpen E ε) {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A) :
    RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  have h := can_fundamental_typing hrule hE O ht ![] Subst.id (fun v => v.elim0)
    (fun v => v.elim0) (fun v => v.elim0)
  rwa [Expr.subst_id, Expr.subst_id] at h

end Sound

theorem canZrules_nil (ε : Atom .nil 0 → ZFSet.{u}) : ZRules (canZ.{u} Env.nil) Env.nil ε ![] where
  decls η := nomatch η
  inductiveRules _ := fun η => nomatch η
  quotientRules _ := fun η => nomatch η
  delta := fun {_ _ _ η} => nomatch η

theorem copen_nil (ε : Atom .nil 0 → ZFSet.{u}) : COpen Env.nil ε where
  const := fun {_ _ _ _ η} => nomatch η
  ctor := fun {_ _ _ η} => nomatch η
  recr := fun {_ _ _ η} => nomatch η
  quotMk := fun {_ _ η} => nomatch η
  quotLift := fun {_ _ η} => nomatch η
  quotInd := fun {_ _ η} => nomatch η

/-- **Closed terms without environment**: every closed term of the type theory without
environment satisfies the gluing judgement, unconditionally. -/
theorem can_closed_nil (ε : Atom .nil 0 → ZFSet.{u}) {t A : Expr .nil 0 0}
    (ht : Env.nil[.nil] ⊢ t : A) :
    RelC (cden Env.nil ε ![] A) (cden Env.nil ε ![] t) (A, t) :=
  can_closed (canZrules_nil ε) .nil (copen_nil ε) ht

end NaturalModel.Can
