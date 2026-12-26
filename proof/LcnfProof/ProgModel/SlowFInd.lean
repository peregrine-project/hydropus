import LcnfProof.ProgModel.SlowF
import Metalean.Checker.Slow.Inductive

/-!
# The well-formedness of an inductive block by computation

`checkInductiveF R hE I` checks `InductiveWF E I` for a given block `I` (with its field levels):
the parameter and index telescopes, every ordinary field's type at its stated level
(`FieldWF`, `LevelOK`), every recursive field's telescope and indices, and every constructor's
target indices. It is `Metalean.Checker.Slow.checkPreInductive` (`Checker/Slow/Inductive.lean`),
which infers the field levels of a pre-block instead, over the fuelled checker `SlowF` (`R`),
with the structural `seqM`. The result carries its proof, so `.ok` gives `EntryWF E (.inductive I)`.
-/

open Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel.SlowF

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

/-- `Metalean.Checker.Slow.checkTele` over `R`. -/
def checkTeleF (R : Rec E ℓ) (hE : EnvWF E) {P : Level ℓ → Prop} [DecidablePred P]
    (hΓ : E[Γ] ⊢ ok) {m : Nat} :
    (Δ : Ctx ζ ℓ n m) → Except Failure (PLift (TeleWF E P Γ Δ))
  | .nil => pure ⟨.nil⟩
  | .snoc Δ t => do
    let ⟨hΔ⟩ ← checkTeleF R hE hΓ Δ
    let ⟨l, ht⟩ ← R.checkIsType hE (hΔ.appendCtxWF hΓ) t
    let ⟨hP⟩ ← guardProofOr (P l) (.reject .fieldLevel)
    pure ⟨.snoc hΔ ⟨l, hP, ht⟩⟩

/-- `Metalean.Checker.Slow.checkCtx` over `R`. -/
def checkCtxF (R : Rec E ℓ) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {m : Nat} (Δ : Ctx ζ ℓ n m) :
    Except Failure (PLift (E[Γ ++ Δ] ⊢ ok)) := do
  let ⟨h⟩ ← checkTeleF R (P := fun _ => True) hE hΓ Δ
  pure ⟨h.appendCtxWF hΓ⟩

/-- `Metalean.Checker.Slow.checkIdx` over `R`. -/
def checkIdxF (R : Rec E ι.nlevels) (hE : EnvWF E) (I : Inductive ζ ι) {m : Nat}
    {Δ : Ctx ζ ι.nlevels 0 m} (hΔ : E[Δ] ⊢ ok) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ι.nlevels)
    (ps : Fin ι.nparams → Expr ζ ι.nlevels m)
    (is : Fin (ι.nindices s) → Expr ζ ι.nlevels m) :
    Except Failure (PLift (I.IdxWF E Δ s ls ps is)) := do
  let ⟨h⟩ ← seqM fun index => do
    let ⟨l, ht⟩ ← R.checkIsType hE hΔ (I.indexType ls s ps is index)
    R.checkAgainst hE hΔ (is index) (I.indexType ls s ps is index) ⟨l, ht⟩
  pure ⟨h⟩

/-- `Metalean.Checker.Slow.checkRecField` over `R`. -/
def checkRecFieldF (R : Rec E ι.nlevels) (hE : EnvWF E) (I : Inductive ζ ι) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    Except Failure (PLift (RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f))) := do
  let fd := ctor.recursive f
  let ⟨htele⟩ ← checkTeleF R (P := fun l => Level.imax l I.level ≤ I.level) hE hΓo fd.tele
  let ⟨hΓt⟩ ← checkCtxF R hE hΓo fd.tele
  let ⟨hidx⟩ ← checkIdxF R hE I hΓt (csig.recursiveTarget f) Level.param
    (fun param => .var ⟨param.val, param.isLt.trans_le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩) fd.indices
  pure ⟨htele, hidx⟩

/-- An ordinary field at its stated level (`FieldWF`). -/
def checkFieldF (R : Rec E ι.nlevels) (hE : EnvWF E) (I : Inductive ζ ι) {nfields : Nat}
    {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} (hΓ : E[Γ] ⊢ ok) (fd : Field ζ ι nfields) :
    Except Failure (PLift (FieldWF E I Γ fd)) := do
  let ⟨ht⟩ ← R.checkAgainst hE hΓ fd.type (.sort fd.level) ⟨_, .sortDF⟩
  let ⟨hOK⟩ ← guardProofOr (I.LevelOK fd.level) (.reject .fieldLevel)
  pure ⟨ht, hOK⟩

/-- `Metalean.Checker.Slow.checkCtorDecl` over `R`, with the ordinary fields checked. -/
def checkCtorF (R : Rec E ι.nlevels) (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Except Failure (PLift (CtorWF E I (I.ctors s c))) := do
  let ⟨hord⟩ ← seqM fun f => do
    let ⟨hΓf⟩ ← checkCtxF R hE hΓp ((I.ctors s c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt))
    checkFieldF R hE I hΓf ((I.ctors s c).ordinary f)
  let ⟨hΓo⟩ ← checkCtxF R hE hΓp (I.ctors s c).ordinaryTele
  let ⟨hrec⟩ ← seqM fun f => checkRecFieldF R hE I (I.ctors s c) hΓo f
  let ⟨hidx⟩ ← checkIdxF R hE I hΓo s Level.param
    (fun param => .var ⟨param.val, param.isLt.trans_le (Nat.le_add_right _ _)⟩)
    (I.ctors s c).targetIndices
  pure ⟨hord, hrec, hidx⟩

/-- `InductiveWF E I` of a given block. -/
def checkInductiveF (R : Rec E ι.nlevels) (hE : EnvWF E) (I : Inductive ζ ι) :
    Except Failure (PLift (InductiveWF E I)) := do
  let ⟨hparams⟩ ← checkTeleF R (P := fun _ => True) hE (Γ := .nil) Tele.Forall.nil I.params
  have hΓp : E[I.params] ⊢ ok := by
    simpa using hparams.appendCtxWF .nil
  let ⟨hindices⟩ ← seqM fun s => checkTeleF R (P := fun _ => True) hE hΓp (I.indices s)
  let ⟨hctors⟩ ← seqM fun s => seqM fun c => checkCtorF R hE I hΓp s c
  pure ⟨hparams, hindices, hctors⟩

end EraseProof.ProgModel.SlowF
