import NaturalModel.CanIndRX
import NaturalModel.CanFOVal

open Metalean.OldSet

/-!
# Indexed glued blocks in `COpen`

`GlueBlocksX`: every inductive head denotes glued codes, has recursive fields of arity `0`, and its
set atoms satisfy fibre separation and the motive law (`GlueFib`, `MotiveLaw`). Blocks without
indices satisfy the last two (`GlueBlocks.toX`). `copen_of_glueX`: the constructor and recursor
fields of `COpen` hold; first-order, head canonicity and consistency follow under `GOpenQ`.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- The class of glued blocks with indices. -/
structure GlueBlocksX (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) : Prop where
  atoms : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), GlueAtoms E ε ι η
  fib : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0), GlueFib E ε ι η ls
  motive : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0),
    MotiveLaw E ε ι η ls
  arity0 : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) s c f, (ι.ctors s c).recursiveArity f = 0

/-- Blocks without indices are in the indexed class. -/
theorem GlueBlocks.toX (B : GlueBlocks E ε) : GlueBlocksX E ε where
  atoms := B.atoms
  fib η ls := glueFib_noIdx E ε η ls (B.noIdx η)
  motive η ls := motiveLaw_noIdx E ε η ls (B.noIdx η)
  arity0 := B.arity0

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **`COpen` from indexed glued blocks**: constructors and recursors are discharged. -/
theorem copen_of_glueX (G : GOpenQ E ε) (B : GlueBlocksX E ε) : COpen E ε where
  const := G.const
  ctor := @fun _ _ _ η _ _ _ _ _ _ _ _ _ _ _ h0' h1 h2 h3 h4 h5 =>
    cr_indCtor _ hrule hE (B.atoms η) (B.arity0 η)
      (Defeq.ctorDF (fun p => (h0' p).1) (fun f => (h1 f).1) (fun f => (h2 f).1) (fun f => (h3 f).1)
        (fun f => (h4 f).1) h5.1) (fun f => (h2 f).1.left) (fun f => (h4 f).1.left)
      (fun f => (h3 f).1.left) (fun f => (h1 f).2.1)
      (fun f => (h2 f).2.1)
  recr := @fun _ _ _ η _ ls _ _ _ _ _ _ _ _ _ _ _ hall h1 h2 h3 h4 h5 h6 =>
    cr_indRecrX hrule hE (B.atoms η) (B.fib η ls) (B.motive η ls) (B.arity0 η) hall
      (fun p => (h1 p).1) (fun s => (h2 s).1) (fun s c => (h3 s c).1) (fun i => (h4 i).1) h5.1 h6.1
      (fun s c => (h3 s c).2.1) h5.2.1
  quotMk := G.quotMk
  quotLift := G.quotLift
  quotInd := G.quotInd

/-- **Canonicity at first-order types** for environments of indexed glued blocks: a first-order
value `v` with `⊢ t ≡ v : A` and `⟦t⟧ = ⟦v⟧`. -/
theorem can_closed_firstorder_glueX (G : GOpenQ E ε) (B : GlueBlocksX E ε) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) (hA : FOCode E ε (cden E ε ![] A)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : A ∧ cden E ε ![] t = cden E ε ![] v :=
  can_closed_firstorder_val hrule hE (copen_of_glueX hrule hE G B) ht hA

/-- **Head canonicity** for environments of indexed glued blocks. -/
theorem can_head_glueX (G : GOpenQ E ε) (B : GlueBlocksX E ε) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is :=
  can_head hrule hE (copen_of_glueX hrule hE G B) (B.atoms η) ht

/-- **Consistency** for environments of indexed glued blocks. -/
theorem can_empty_glueX (G : GOpenQ E ε) (B : GlueBlocksX E ε) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hs : ι.nctors s = 0)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 0}
    {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False :=
  can_empty hrule hE (copen_of_glueX hrule hE G B) (B.atoms η) hs ht

end NaturalModel.Can
