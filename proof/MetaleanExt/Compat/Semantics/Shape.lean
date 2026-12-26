/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Sig

/-!
`IndHead` and `CtorHead` of the earlier `Semantics/Basis/Shape.lean` (the domain model), with
their earlier definitions: the head of an inductive type and of a constructor.
-/

@[expose] public section

namespace Metalean

structure IndHead (ζ : Sigs) where
  {ι : IndSig}
  η : Head ζ (.inductive ι)
  s : Fin ι.nsorts
deriving DecidableEq

structure CtorHead (ζ : Sigs) where
  {ι : IndSig}
  η : Head ζ (.inductive ι)
  s : Fin ι.nsorts
  c : Fin (ι.nctors s)
deriving DecidableEq

abbrev IndHead.nctors {ζ : Sigs} (head : IndHead ζ) : Nat := head.ι.nctors head.s

end Metalean
