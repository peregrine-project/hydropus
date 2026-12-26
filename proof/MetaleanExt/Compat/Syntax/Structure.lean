/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure
public import Metalean.Syntax.Inductive.Recursor
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Env
import Metalean.Meta.DeriveFunctor

/-!
`IsStructure.projTypeWith` of the earlier `Syntax/Structure.lean`, with its earlier definition.
-/

@[expose] public section

namespace Metalean

namespace Inductive

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m : Nat}
  {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

namespace IsStructure

variable {I : Inductive ζ₁ ι}


def projTypeWith (I : Inductive ζ₁ ι) {n : Nat}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  let C := I.ctors s c
  (C.ordinary f).type{ls}.subst (Fin.append ps previous)

@[simp] theorem projTypeWith_map
    (pre : ζ₁ ⟶ ζ₂)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (projTypeWith I ls ps f previous).map pre =
      projTypeWith (I.map pre) ls
        (fun param => (ps param).map pre) f
        fun prior => (previous prior).map pre := by
  simp [projTypeWith, Inductive.map, Ctor.map, Field.map]

@[simp] theorem projTypeWith_instL
    (ls' : Param ℓ → Level ℓ')
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nfields)
    (previous : Fin f.val → Expr ζ₁ ℓ n) :
    (projTypeWith I ls ps f previous){ls'} =
      projTypeWith I ls{ls'} ps{ls'} f previous{ls'} := by
  simp [projTypeWith, InstLevel.inst_tuple, Fin.append_comp]

variable (h : I.IsStructure s c)
  (pre : ζ₁ ⟶ ζ₂)
  (ls' : Param ℓ → Level ℓ')
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (f : Fin (ι.ctors s c).nfields)
  (maj : Expr ζ₁ ℓ n)


end IsStructure

end Inductive

namespace Env.IsStructure

open CategoryTheory

variable {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

end Env.IsStructure

end Metalean

