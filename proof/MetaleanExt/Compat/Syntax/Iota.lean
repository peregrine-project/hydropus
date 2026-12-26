/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import MetaleanExt.StructSemantics.Compat

/-!
# Compatibility: per-constructor induction hypotheses

The equations of `Ctor.iotaIH` (`Metalean/StructSemantics/Compat.lean`), the induction
hypothesis of a recursive field of a constructor in an iota step, which upstream replaced by
`Inductive.iotaIHs`. Literature
counterpart: none (the iota rule of the calculus of inductive constructions, e.g. Paulin-Mohring,
"Inductive definitions in the system Coq", 1993, §3).
-/

@[expose] public section

namespace Metalean

variable {ζ₁ : Sigs} {ℓ ℓ' n : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts}
  (ctor : Ctor ζ₁ ι s csig)
  (I : Inductive ζ₁ ι)
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (l : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (ms : Fin ι.nsorts → Expr ζ₁ ℓ n)
  (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ ℓ n)
  (ls' : Param ℓ → Level ℓ')

namespace Ctor

@[simp] theorem iotaIH_instL
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.iotaIH η ls l ps ms mins fds recFds f){ls'} =
      ctor.iotaIH η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) fds{ls'} recFds{ls'} f := by
  simp only [iotaIH, RecField.iotaIH_instL]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [InstLevel.inst_tuple]

end Ctor

/-- `Inductive.iotaIHs` is `Ctor.iotaIH` of the block's constructor. -/
theorem Inductive.iotaIHs_eq_ctor_iotaIH
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    I.iotaIHs η ls l ps ms mins s c fds recFds =
      (I.ctors s c).iotaIH η ls l ps ms mins fds recFds := rfl

end Metalean
