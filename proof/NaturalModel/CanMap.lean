import NaturalModel.CanFund
import NaturalModel.AsmDefs

open Metalean.OldSet

/-!
# The fundamental lemma along an environment prefix

The glued model `canZ E` is built over the final environment `E`. A derivation in a prefix
`E₁` of `E` (`pre : E₁.as ⟶ E.as`) is transported by `Defeq.map`; `can_fundamental_map` shows that
both sides of its image satisfy the gluing judgement of `canZ E` (`CMotMap`), assuming the
closure conditions only for the heads of `E₁` (`COpenImg`): constants in the image satisfy the
final-level condition `ConstOK`, and constructors, recursors and quotient operations of `E₁`
satisfy the condition for `E₁`-derivations. This is what the induction over environments of
definitions needs: the body of a definition is typed in the prefix before it.
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ε : Atom ζ 0 → ZFSet.{u}}

variable (E ε) in
/-- The motive along a prefix: both sides of the image satisfy the gluing judgement. -/
def CMotMap (pre : E₁.as ⟶ E.as) {n : Nat} (Γ : Ctx ζ₁ 0 0 n) (e₁ e₂ T : Expr ζ₁ 0 n) : Prop :=
  CMot E ε (Γ.map pre.sigs) (e₁.map pre.sigs) (e₂.map pre.sigs) (T.map pre.sigs)

variable (E ε) in
/-- The closure condition `COpen.const` for one constant of the final environment. -/
def ConstOK {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ls : Fin nl → Level 0} {l : Level 0},
    (E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l) ∧
      CMot E ε Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    CMot E ε Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed

set_option hygiene false in
local notation:65 "⊩[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead => CMotMap E ε pre Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩[" Γ "] " e:51 " : " t:lead => CMotMap E ε pre Γ e e t
set_option hygiene false in
local notation:65 "⊩⊢[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead =>
  (E₁[Γ] ⊢ e₁ ≡ e₂ : t) ∧ CMotMap E ε pre Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩⊢[" Γ "] " e:51 " : " t:lead => (E₁[Γ] ⊢ e : t) ∧ CMotMap E ε pre Γ e e t

variable (E ε) in
/-- **The open cases along a prefix.** -/
structure COpenImg (pre : E₁.as ⟶ E.as) : Prop where
  /-- Constants of `E₁`, at the final level. -/
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)),
    ConstOK E ε (η.map pre.sigs)
  /-- Closure under `ctorDF`. -/
  ctor : ∀ {n} {Γ : Ctx ζ₁ 0 0 n} {ι} {η : Head ζ₁ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, ⊩⊢[Γ] ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) →
    (∀ f, ⊩⊢[Γ] fds₁ f ≡ fds₂ f : (((E₁.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ⊩⊢[Γ] recFds₁ f ≡ recFds₂ f : (((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, ⊩⊢[Γ] ((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡ ((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, ⊩⊢[Γ] ((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡ ((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) →
    (⊩⊢[Γ] .ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡ .ind η s ls ps₂ (((E₁.get η).block.ctors s c).targetIndex ls ps₂ fds₂) : .sort (E₁.get η).block.level{ls}) →
    ⊩[Γ] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : .ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

  /-- Closure under `recrDF`. -/
  recr : ∀ {n} {Γ : Ctx ζ₁ 0 0 n} {ι} {η : Head ζ₁ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E₁.get η).block.RecAllowed l) →
    (∀ p, ⊩⊢[Γ] ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) →
    (∀ s, ⊩⊢[Γ] ms₁ s ≡ ms₂ s : (E₁.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, ⊩⊢[Γ] mins₁ s c ≡ mins₂ s c : (E₁.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ⊩⊢[Γ] is₁ i ≡ is₂ i : (E₁.get η).block.indexType ls s ps₁ is₁ i) →
    (⊩⊢[Γ] maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) →
    (⊩⊢[Γ] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) →
    ⊩[Γ] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁

  /-- Closure under `quotMkDF`. -/
  quotMk : ∀ {n} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩⊢[Γ] a₁ ≡ a₂ : α₁) →
    ⊩[Γ] .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  /-- Closure under `quotLiftDF`. -/
  quotLift : ∀ {n} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l₁) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) → (⊩⊢[Γ] β₁ ≡ β₂ : .sort l₂) →
    (⊩⊢[Γ] f₁ ≡ f₂ : .forallE α₁ β₁.wk) →
    (⊩⊢[Γ] h₁ ≡ h₂ : Quot.compatType (E₁.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    (⊩⊢[Γ] a₁ ≡ a₂ : .quot η l₁ α₁ r₁) →
    ⊩[Γ] .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  /-- Closure under `quotIndDF`. -/
  quotInd : ∀ {n} {Γ : Ctx ζ₁ 0 0 n} {η : Head ζ₁ .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    (⊩⊢[Γ] α₁ ≡ α₂ : .sort l) → (⊩⊢[Γ] r₁ ≡ r₂ : Quot.relType α₁) →
    (⊩⊢[Γ] β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁) → (⊩⊢[Γ] f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁) →
    (⊩⊢[Γ] a₁ ≡ a₂ : .quot η l α₁ r₁) → (⊩⊢[Γ] .app β₁ a₁ ≡ .app β₂ a₂ : .prop) →
    ⊩[Γ] .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

theorem constType_map_get (pre : E₁.as ⟶ E.as) {kind : ConstKind} {nl n : Nat}
    (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0) :
    ((E₁.get η).constType{ls}.wkClosed (n := n)).map pre.sigs =
      (E.get (η.map pre.sigs)).constType{ls}.wkClosed := by
  rw [Expr.map_wkClosed, Expr.map_instL, Env.get_map, constType_map]

section Sound

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **The fundamental lemma along a prefix.** -/
theorem can_fundamental_map (pre : E₁.as ⟶ E.as) (O : COpenImg E ε pre) {n : Nat}
    {Γ : Ctx ζ₁ 0 0 n} {e₁ e₂ T : Expr ζ₁ 0 n} (h : E₁[Γ] ⊢ e₁ ≡ e₂ : T) :
    CMotMap E ε pre Γ e₁ e₂ T := by
  induction h with
  | @var n Γ v l _ _ =>
    have h := cr_var (E := E) (ε := ε) (Γ.map pre.sigs) v
    rw [Ctx.get_map] at h
    exact ⟨h, h⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF => exact ⟨cr_sort hrule hE .sortDF, cr_sort hrule hE .sortDF⟩
  | indDF p q _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.map pre (Defeq.indDF p q)).left,
      cr_sort hrule hE (Defeq.map pre (Defeq.indDF p q)).right⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.map pre (Defeq.forallEDF p q r)).left,
      cr_sort hrule hE (Defeq.map pre (Defeq.forallEDF p q r)).right⟩
  | quotDF p q _ _ =>
    exact ⟨cr_sort hrule hE (Defeq.map pre (Defeq.quotDF p q)).left,
      cr_sort hrule hE (Defeq.map pre (Defeq.quotDF p q)).right⟩
  | @appDF n Γ l₁ l₂ f₁ f₂ a₁ a₂ t t' ht ht' hf ha hi _ _ ihf iha _ =>
    have ht0 : E[Γ.map pre.sigs] ⊢ t.map pre.sigs : .sort l₁ := Defeq.map pre ht
    have ht1 : E[(Γ.map pre.sigs).snoc (t.map pre.sigs)] ⊢ t'.map pre.sigs : .sort l₂ :=
      Defeq.map pre ht'
    have hi' : E[Γ.map pre.sigs] ⊢ (t'.map pre.sigs).inst (a₁.map pre.sigs) ≡
        (t'.map pre.sigs).inst (a₂.map pre.sigs) : .sort l₂ := by
      have := Defeq.map pre hi
      rwa [Expr.map_inst, Expr.map_inst] at this
    have if1 : CJ E ε (Γ.map pre.sigs) (f₁.map pre.sigs)
        (.forallE (t.map pre.sigs) (t'.map pre.sigs)) := ihf.1
    have if2 : CJ E ε (Γ.map pre.sigs) (f₂.map pre.sigs)
        (.forallE (t.map pre.sigs) (t'.map pre.sigs)) := ihf.2
    have ia1 : CJ E ε (Γ.map pre.sigs) (a₁.map pre.sigs) (t.map pre.sigs) := iha.1
    have ia2 : CJ E ε (Γ.map pre.sigs) (a₂.map pre.sigs) (t.map pre.sigs) := iha.2
    have c1 : CJ E ε (Γ.map pre.sigs) (.app (f₁.map pre.sigs) (a₁.map pre.sigs))
        ((t'.map pre.sigs).inst (a₁.map pre.sigs)) := cr_app hrule hE ht0 ht1 if1 ia1
    have c2 : CJ E ε (Γ.map pre.sigs) (.app (f₂.map pre.sigs) (a₂.map pre.sigs))
        ((t'.map pre.sigs).inst (a₁.map pre.sigs)) :=
      cr_conv hrule hE hi'.symm (cr_app hrule hE ht0 ht1 if2 ia2)
    unfold CMotMap
    rw [Expr.map_inst]
    exact ⟨c1, c2⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    have h0 : E[Γ.map pre.sigs] ⊢ t₁.map pre.sigs ≡ t₂.map pre.sigs : .sort l₁ := Defeq.map pre ht
    have h1 : E[(Γ.map pre.sigs).snoc (t₁.map pre.sigs)] ⊢ t'.map pre.sigs : .sort l₂ :=
      Defeq.map pre ht'₁
    have h2 : E[(Γ.map pre.sigs).snoc (t₂.map pre.sigs)] ⊢ t'.map pre.sigs : .sort l₂ :=
      Defeq.map pre ht'₂
    have h3 : E[(Γ.map pre.sigs).snoc (t₁.map pre.sigs)] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs :
        t'.map pre.sigs := Defeq.map pre he₁
    have h4 : E[(Γ.map pre.sigs).snoc (t₂.map pre.sigs)] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs :
        t'.map pre.sigs := Defeq.map pre he₂
    have i1 : CJ E ε ((Γ.map pre.sigs).snoc (t₁.map pre.sigs)) (e₁.map pre.sigs)
        (t'.map pre.sigs) := ihe₁.1
    have i2 : CJ E ε ((Γ.map pre.sigs).snoc (t₂.map pre.sigs)) (e₂.map pre.sigs)
        (t'.map pre.sigs) := ihe₂.2
    have c1 : CJ E ε (Γ.map pre.sigs) (.lam (t₁.map pre.sigs) (e₁.map pre.sigs))
        (.forallE (t₁.map pre.sigs) (t'.map pre.sigs)) := cr_lam hrule hE h0.left h1 h3.left i1
    have c2 : CJ E ε (Γ.map pre.sigs) (.lam (t₂.map pre.sigs) (e₂.map pre.sigs))
        (.forallE (t₁.map pre.sigs) (t'.map pre.sigs)) :=
      cr_conv hrule hE (Defeq.forallEDF h0.symm h2 h1) (cr_lam hrule hE h0.right h2 h4.right i2)
    exact ⟨c1, c2⟩
  | defeqDF hT _ _ ihe =>
    exact ⟨cr_conv hrule hE (Defeq.map pre hT) ihe.1, cr_conv hrule hE (Defeq.map pre hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he hi hres _ _ _ _ _ ihres =>
    exact ⟨cr_expand hrule hE (Defeq.map pre (Defeq.beta ht ht' he' he hi hres)) ihres.1, ihres.1⟩
  | zeta p0 p1 p2 p3 _ _ _ i3 =>
    exact ⟨cr_expand hrule hE (Defeq.map pre (Defeq.zeta p0 p1 p2 p3)) i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ _ i4 =>
    exact ⟨cr_expand hrule hE (Defeq.map pre (Defeq.eta p0 p1 p2 p3 p4)) i4.1, i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | @delta n nl Γ η ls u d0 _ i0 i1 =>
    have hX := constType_map_get (n := n) pre η ls
    have d0' := Defeq.map pre d0
    rw [hX] at d0'
    have i0' := i0
    unfold CMotMap at i0' ⊢
    rw [hX] at i0' ⊢
    have i1' := i1
    unfold CMotMap at i1'
    rw [hX] at i1'
    exact ⟨(O.const η ⟨d0', i0'⟩).1, i1'.1⟩
  | @constDF n nl kind Γ η ls l d0 i0 =>
    have hX := constType_map_get (n := n) pre η ls
    have d0' := Defeq.map pre d0
    rw [hX] at d0'
    have i0' := i0
    unfold CMotMap at i0' ⊢
    rw [hX] at i0' ⊢
    exact O.const η ⟨d0', i0'⟩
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

end Sound

end NaturalModel.Can
