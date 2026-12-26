/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.LargeElimination
public import MetaleanExt.Compat.Syntax.Expr

/-!
# Compatibility: eligible constructors

`Ctor.Eligible`, the earlier tree's condition on the fields of the constructor of a
large-eliminating block of level `0`: every ordinary field is a proof (level `0`) or is bound by a
target index, and a recursive field forces the block's level to `0`. It is the field condition of
Lean's kernel for elimination into every sort (`elim_only_at_universe_zero`,
`src/kernel/inductive.cpp`). Upstream's `Inductive.Subsingleton` replaces it by
`ordinary : ∀ s c f, ((I.ctors s c).ordinary f).level ≤ I.level` and `no_recursive`.
Literature counterpart: the singleton elimination condition of the calculus of inductive
constructions (Paulin-Mohring, "Inductive definitions in the system Coq", 1993, §4.3).
-/

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₁ ζ₂ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts}

namespace Ctor

/-- Every ordinary field is at level `0` or bound by a target index; a recursive field forces
the level `l` to be `0`. -/
structure Eligible (ctor : Ctor ζ ι s csig) (l : Level ι.nlevels) : Prop where
  ordinary (f : Fin csig.nfields) :
    (ctor.ordinary f).level = .zero ∨
      ∃ i, (ctor.targetIndices i).isVar = some (ι.nparams + f.val)
  recursive (f : Fin csig.nrecFields) : l = .zero

theorem eligible_iff (ctor : Ctor ζ ι s csig) (l : Level ι.nlevels) :
    ctor.Eligible l ↔
      (∀ f : Fin csig.nfields, (ctor.ordinary f).level = .zero ∨
        ∃ i, (ctor.targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ _ : Fin csig.nrecFields, l = .zero) :=
  ⟨fun h => ⟨h.ordinary, h.recursive⟩, fun h => ⟨h.1, h.2⟩⟩

instance Eligible.instDecidable (ctor : Ctor ζ ι s csig) (l : Level ι.nlevels) :
    Decidable (ctor.Eligible l) :=
  decidable_of_iff _ (eligible_iff ctor l).symm

@[simp] theorem eligible_map (ctor : Ctor ζ₁ ι s csig) (pre : ζ₁ ⟶ ζ₂) (l : Level ι.nlevels) :
    (ctor.map pre).Eligible l ↔ ctor.Eligible l := by
  constructor
  · intro h
    exact ⟨fun f => by simpa [map, Field.map] using h.ordinary f, h.recursive⟩
  · intro h
    exact ⟨fun f => by simpa [map, Field.map] using h.ordinary f, h.recursive⟩

end Ctor

end Metalean
