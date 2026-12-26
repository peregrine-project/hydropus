import NaturalModel.AsmReal

open Metalean.OldSet

/-!
# The fundamental lemma of the assembly model

`asm_fundamental`: both sides of every derivable judgement `E[Γ] ⊢ e₁ ≡ e₂ : T` are realised in
the assembly model (`RJ`). The typing facts used (membership of a term in the carrier of its type,
equality of judgementally equal types) come from `zsoundness` at `asmZ` with the environment's
rules `ZRules (asmZ ρ) E ε ![]`. The rules of the environment that are not proved are the fields
of `AOpen`: constants, constructors, recursors, and the quotient
operations `Quot.mk`, `Quot.lift`, `Quot.ind`, whose denotations are atoms (`ε`) here.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ ε Ep) in
/-- The motive of the induction on derivations: both sides are realised. -/
def Mot {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ T : Expr ζ 0 n) : Prop :=
  RJ ρ ε Ep Γ e₁ T ∧ RJ ρ ε Ep Γ e₂ T

set_option hygiene false in
local notation:65 "⊩[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead => Mot ρ ε Ep Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩[" Γ "] " e:51 " : " t:lead => Mot ρ ε Ep Γ e e t

variable (ρ ε Ep E) in
/-- **The open cases**: closure of the realizability judgement under the rules of the
environment. -/
structure AOpen : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `ctorDF`. -/
  ctor : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, ⊩[Γ] fds₁ f ≡ fds₂ f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ⊩[Γ] recFds₁ f ≡ recFds₂ f : (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) →
    (⊩[Γ] .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡ .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) : .sort (E.get η).block.level{ls}) →
    ⊩[Γ] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

  /-- Closure under `recrDF`. -/
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, ⊩[Γ] ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, ⊩[Γ] mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ⊩[Γ] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (⊩[Γ] maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) →
    (⊩[Γ] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) →
    ⊩[Γ] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁

  /-- Closure under `quotMkDF`. -/
  quotMk : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩[Γ] a₁ ≡ a₂ : α₁) →
    ⊩[Γ] .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  /-- Closure under `quotLiftDF`. -/
  quotLift : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l₁) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩[Γ] β₁ ≡ β₂ : .sort l₂) →
    (⊩[Γ] f₁ ≡ f₂ : .forallE α₁ β₁.wk) →
    (⊩[Γ] h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    (⊩[Γ] a₁ ≡ a₂ : .quot η l₁ α₁ r₁) →
    ⊩[Γ] .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  /-- Closure under `quotIndDF`. -/
  quotInd : ∀ {n} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    (⊩[Γ] α₁ ≡ α₂ : .sort l) → (⊩[Γ] r₁ ≡ r₂ : Quot.relType α₁) →
    (⊩[Γ] β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁) → (⊩[Γ] f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁) →
    (⊩[Γ] a₁ ≡ a₂ : .quot η l α₁ r₁) → (⊩[Γ] .app β₁ a₁ ≡ .app β₂ a₂ : .prop) →
    ⊩[Γ] .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

section Sound

variable (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E)
include hrule hE

theorem tmem {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A) :
    ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ t ∈ fst (aden ρ ε γ A) :=
  fun γ hγ => (zsoundness (asmZ ρ) hrule hE h γ hγ).mem

theorem teq {n : Nat} {Γ : Ctx ζ 0 0 n} {A B T : Expr ζ 0 n} (h : E[Γ] ⊢ A ≡ B : T) :
    ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ A = aden ρ ε γ B :=
  fun γ hγ => (zsoundness (asmZ ρ) hrule hE h γ hγ).eq

/-- **The fundamental lemma of the assembly model**, with the environment's rules as
hypotheses: both sides of every derivable judgement are realised. -/
theorem asm_fundamental (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : Mot ρ ε Ep Γ e₁ e₂ T := by
  have hcl : ErClosed Ep := erClosed hc
  induction h with
  | @var n Γ v l _ _ => exact ⟨ar_var Γ v, ar_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF =>
    exact ⟨ar_box rfl (tmem hrule hE .sortDF), ar_box rfl (tmem hrule hE .sortDF)⟩
  | indDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.indDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.indDF p q).right)⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).left),
      ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).right)⟩
  | quotDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.quotDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.quotDF p q).right)⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨ar_app ihf.1 iha.1 (tmem hrule hE ha.left),
      ar_conv (fun γ hγ => (teq hrule hE hi γ hγ).symm)
        (ar_app ihf.2 iha.2 (tmem hrule hE ha.right))⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨ar_lam hcl ihe₁.1 (tmem hrule hE (Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).left),
      ar_conv (teq hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁))
        (ar_lam hcl ihe₂.2 (tmem hrule hE
          (Defeq.lamDF ht.right ht'₂ ht'₂ he₂.right he₂.right).left))⟩
  | defeqDF hT _ _ ihe => exact ⟨ar_conv (teq hrule hE hT) ihe.1, ar_conv (teq hrule hE hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨ar_app (ar_lam hcl ihe'.1 (tmem hrule hE (Defeq.lamDF ht ht' ht' he' he').left))
      ihe.1 (tmem hrule hE he), ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨ar_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJ ρ ε Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := ar_var (ρ := ρ) (ε := ε) (Ep := Ep) (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have happ := ar_app i3.1 rvar (tmem hrule hE hvar)
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨ar_lam hcl happ (tmem hrule hE (Defeq.eta p0 p1 p2 p3 p4).left), i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF _ i0 => exact O.const i0
  | ctorDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.ctor i0 i1 i2 i3 i4 i5
  | recrDF p0 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact O.recr p0 i1 i2 i3 i4 i5 i6
  | quotMkDF _ _ _ i0 i1 i2 => exact O.quotMk i0 i1 i2
  | quotLiftDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.quotLift i0 i1 i2 i3 i4 i5
  | quotIndDF _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact O.quotInd i0 i1 i2 i3 i4 i5

/-- The fundamental lemma for typing judgements. -/
theorem asm_fundamental_typing (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A) : RJ ρ ε Ep Γ t A :=
  (asm_fundamental hrule hE hc O h).1

end Sound

end NaturalModel.Asm
