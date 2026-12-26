/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Inductive
public import MetaleanExt.Compat.Level.Kernel
import Metalean.Typing.Env

/-!
# Compatibility: the slow inductive checker with the kernel-reducible level decisions

`checkRecFieldK`, `checkCtorDeclK` and `checkPreInductiveK` are upstream's `checkRecField`,
`checkCtorDecl` and `checkPreInductive` (`Metalean/Checker/Slow/Inductive.lean`) with the same
bodies, elaborated with the instances of `Metalean.Compat.Level.Kernel` (priority `high`): the
level conditions `Level.imax l I.level ≤ I.level` (recursive fields) and
`level = .zero ∨ u ≤ level` (ordinary fields) are decided by `Level.decEqK`/`Level.decLeK`, which
the kernel evaluates, where upstream's decisions normalise levels by well-founded recursion.
The equation lemmas `checkRecFieldK_eq` and `checkCtorDeclK_eq` state that the first two twins
are upstream's functions (both are decisions, `Decidable` is a subsingleton);
`checkPreInductiveK_decidable_eq` states that `checkPreInductiveK` decides what
`checkPreInductive` decides.

Counterpart: none (an implementation device for kernel evaluation).
-/

@[expose] public section

namespace Metalean.Checker.Slow

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

def checkRecFieldK (hE : EnvWF E) (I : Inductive ζ ι) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    Decidable (RecFieldWF E I (I.params ++ ctor.ordinaryTele) (ctor.recursive f)) :=
  let fd := ctor.recursive f
  match checkTele (P := fun l => Level.imax l I.level ≤ I.level) hE hΓo fd.tele with
  | .isFalse hn => .isFalse fun h => hn h.tele
  | .isTrue htele =>
    match checkIdx hE I (htele.appendCtxWF hΓo) (csig.recursiveTarget f) Level.param
        (fun p => .var ⟨p.val, p.isLt.trans_le
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩) fd.indices with
    | .isFalse hn => .isFalse fun h => hn h.indices
    | .isTrue hidx => .isTrue ⟨htele, hidx⟩

def checkCtorDeclK (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    Decidable (CtorWF E I (I.ctors s c)) :=
  have hΓo : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    (Ctor.wfOrdinaryTeleAux (ctor := I.ctors s c) _ le_rfl hord).appendCtxWF hΓp
  match @Nat.decidableForallFin _ _ (checkRecFieldK hE I (I.ctors s c) hΓo) with
  | .isFalse hn => .isFalse fun h => hn h.recursive
  | .isTrue hrec =>
    match checkIdx hE I hΓo s Level.param (fun p => .var ⟨p.val, p.isLt.trans_le (Nat.le_add_right _ _)⟩)
        (I.ctors s c).targetIndices with
    | .isFalse hn => .isFalse fun h => hn h.targetIndices
    | .isTrue hidx => .isTrue ⟨hord, hrec, hidx⟩

def checkPreInductiveK (hE : EnvWF E) (pre : PreInductive ζ ι) :
    DecidableExists fun levels => EntryWF E (.inductive (pre.withLevels levels)) :=
  match checkTele (P := fun _ => True) hE (Γ := .nil) .nil pre.params with
  | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.params
  | .isTrue hparams =>
    have hΓp : E[pre.params] ⊢ ok := by simpa using hparams.appendCtxWF .nil
    let ordinary := Fin.decideFamily fun s : Fin ι.nsorts => fun _ =>
      Fin.decideFamily fun c : Fin (ι.nctors s) => fun _ =>
        checkFields (P := fun u => pre.level = .zero ∨ u ≤ pre.level) hE hΓp (pre.ctors s c).ordinary
    ordinary.bind (fun {levels} h => ⟨levels, fun s c f =>
      have hf := (h.block.ctors s c).ordinary f
      ⟨hf.levelOK, hf.typeExact⟩⟩) fun levels hord =>
    let I := pre.withLevels levels
    match @Nat.decidableForallFin _ _ (fun s => checkTele (P := fun _ => True) hE hΓp (I.indices s)) with
    | .isFalse hn => .isFalse fun ⟨_, hwf⟩ => hn hwf.block.indices
    | .isTrue hindices =>
      match @Nat.decidableForallFin _ _ (fun s => @Nat.decidableForallFin _ _ fun c =>
          checkCtorDeclK hE I hΓp s c fun f => ⟨(hord s c f).2, (hord s c f).1⟩) with
      | .isTrue hctors => .isTrue levels (.inductive ⟨hparams, hindices, hctors⟩)
      | .isFalse hn => .isFalse fun ⟨levels', hwf⟩ => by
        have he : levels' = levels := by
          funext s c f
          have hc := hwf.block.ctors s c
          have hΓ := (hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hΓp
          exact (Defeq.uniqTy hE hΓ (hc.ordinary f).typeExact (hord s c f).2).sort_inj hE hΓ
        subst levels'
        exact hn hwf.block.ctors


/-! ## The twins are upstream's functions -/

theorem checkRecFieldK_eq (hE : EnvWF E) (I : Inductive ζ ι) {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts} (ctor : Ctor ζ ι s csig)
    (hΓo : E[I.params ++ ctor.ordinaryTele] ⊢ ok) (f : Fin csig.nrecFields) :
    checkRecFieldK hE I ctor hΓo f = checkRecField hE I ctor hΓo f :=
  Subsingleton.elim _ _

theorem checkCtorDeclK_eq (hE : EnvWF E) (I : Inductive ζ ι)
    (hΓp : E[I.params] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hord : ∀ f, FieldWF E I (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
      ((I.ctors s c).ordinary f)) :
    checkCtorDeclK hE I hΓp s c hord = checkCtorDecl hE I hΓp s c hord :=
  Subsingleton.elim _ _

/-- `checkPreInductiveK` decides what `checkPreInductive` decides (the existence of the ordinary
fields' levels at which the block is well formed). -/
theorem checkPreInductiveK_decidable_eq (hE : EnvWF E) (pre : PreInductive ζ ι) :
    (checkPreInductiveK hE pre).decidable = (checkPreInductive hE pre).decidable :=
  Subsingleton.elim _ _

end Metalean.Checker.Slow
