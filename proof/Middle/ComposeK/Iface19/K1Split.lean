import Middle.Feat.TypOnce.RunFront

/-!
# The front pass K1 in two kernel evaluations

`runK1 s` (`Feat/TypOnce/RunFront.lean`) computes the closure of the main term and erases it. `runK1_of_parts` cuts
between the two, at the closure as a literal.

Counterpart: none.
-/

open Lean Erasure EraseProof Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.Machine.NV Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

/-- The closure of the main term. -/
def runDeps (s : FrontSrc) : Option (List ConstantInfo) :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => some D
  | .error _ => none

/-- The erasure of the main term, with the closure `D`. -/
def runErase (s : FrontSrc) (D : List ConstantInfo) : Option LProg :=
  match erasePureD s.view s.cfg D s.e with
  | .error _ => none
  | .ok (.untyped lenv (some tb), _) => some (lenv, tb)
  | .ok (.untyped _ none, _) => none

/-- **K1 from the closure and the erasure.** -/
theorem runK1_of_parts {s : FrontSrc} {D : List ConstantInfo} {L : LProg} (h : runDeps s = some D)
    (h' : runErase s D = some L) : Middle.Feat.TypOnce.runK1 s = some L := by
  unfold runDeps at h
  unfold runErase at h'
  unfold Middle.Feat.TypOnce.runK1 frontMDOf
  split at h
  · rename_i D' hD
    cases h
    rw [hD]
    simp only
    split at h'
    · cases h'
    · rename_i lenv tb r hr
      cases h'
      rw [hr]
    · cases h'
  · cases h

end Middle.ComposeK.Iface19
