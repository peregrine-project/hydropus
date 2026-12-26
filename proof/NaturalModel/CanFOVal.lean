import NaturalModel.CanIndOpen2
import MetaleanExt.Compat.Typing.Inversion

open Metalean.OldSet

/-!
# First-order values

`FOVal v`: `v` is a constructor tree (constructors of inductive blocks, any parameters, fields
and recursive fields again constructor trees). `hcanon_foVal`: a term in hereditary constructor
form is `≡` to a first-order value (congruence by `ctorDF`, as in Metalean's `WHRed.iota_defeq`).
`can_closed_firstorder_val`: for a closed `t : A` with `⟦A⟧` first-order, a first-order value `v`
with `⊢ t ≡ v : A` and `⟦t⟧ = ⟦v⟧`.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- **First-order values**: constructor trees. -/
inductive FOVal : Expr ζ 0 0 → Prop
  | mk {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 0)
      (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (hf : ∀ f, FOVal (fds f)) (hr : ∀ f, FOVal (rfds f)) :
      FOVal (.ctor η s c ls ps fds rfds)

/-- **A term in hereditary constructor form is `≡` to a first-order value.** -/
theorem hcanon_foVal (hE : EnvWF E) {T t : Expr ζ 0 0} (h : HCanon E T t) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T := by
  induction h with
  | mk η s c ls P₀ fds₀ rfds₀ T t hT ht _ _ ihf ihr =>
    choose v hv hdv using ihf
    choose w hw hdw using ihr
    have hB := (hE.entryWF η).block
    obtain ⟨psc, _, _, hpsc, -, -, -, -⟩ := Defeq.ctor_inv ht.right
    have hps : ∀ p, E[.nil] ⊢ P₀ p ≡ P₀ p : (E.get η).block.paramType ls P₀ p := fun p =>
      Inductive.paramType_conv hB p hpsc
    have hft := fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hdv g)
    have hrt := fun f => (hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hdv
    choose lr hrt using hrt
    have htype := Defeq.indDF hps fun i => (hB.ctors s c).targetIndex_congr hB.params i hps hdv
    have D := Defeq.ctorDF hps hdv hdw hft hrt htype
    exact ⟨_, .mk η s c ls P₀ v w hv hw, ht.trans (TypeEq.conv hT.symm D)⟩

theorem zctx_nil : ZCtx (canZ.{u} E) ε ![] ![] (.nil : Ctx ζ 0 0 0) := fun v => v.elim0

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **Canonicity at first-order types**: under `COpen`, a closed term of a type with a
first-order glued code is `≡` to a first-order value with the same denotation. -/
theorem can_closed_firstorder_val (O : COpen E ε) {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A)
    (hA : FOCode E ε (cden E ε ![] A)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : A ∧ cden E ε ![] t = cden E ε ![] v := by
  obtain ⟨v, hv, hd⟩ := hcanon_foVal hE (can_closed_firstorder hrule hE O ht hA)
  exact ⟨v, hv, hd, ceq hrule hE hd ![] zctx_nil⟩

/-- **Canonicity at first-order types** for environments of glued blocks (no indices, recursive
fields of arity `0`), under the conditions of the constants and quotient operations. -/
theorem can_closed_firstorder_glue_val (G : GOpenQ E ε) (B : GlueBlocks E ε) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) (hA : FOCode E ε (cden E ε ![] A)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : A ∧ cden E ε ![] t = cden E ε ![] v :=
  can_closed_firstorder_val hrule hE (copen_of_glue2 hrule hE G B) ht hA

end NaturalModel.Can
