/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Sig

/-!
`Head.unstep` of the earlier `Syntax/Sig.lean`, with its earlier definition.
-/

@[expose] public section

namespace Metalean

namespace Head

/-- Remove the newest signature entry from a head when it refers to the strict prefix -/
def unstep {sig sig₁ : Sig} {ζ : Sigs} :
    Head (.snoc ζ sig₁) sig → Option (Head ζ sig)
  | .here => none
  | .there η => some η

end Head

end Metalean
