import Middle.Inline.Arr.Prim

/-!
# The record of a primitive type

**`PrimType`** has all that the fronts, the linking and the theorems know of a type that the run-time system represents as an object: its names in
Lean, its representation (`Rep`), and its operations, each with its obligation (`PrimOp.ok`, `PrimSig.typed`). The list of the records is `prims`
(`Find.lean`); a type is added or taken out there. The records are in `RecA.lean` (arrays) and `RecB.lean` (byte arrays).

A machine word is no object: it is its number, and its operations are ordinary code over numbers (`WordFn.lean`). `Char` and the positions in a string
have no record: they are structures over a word or a number, and every such structure is its number (`numField`, `Front.lean`). A string is a structure
with a byte array, and its functions are compiled from their definitions.
-/

open Lean

namespace Middle.Inline.Arr

/-- **A primitive type**: a structure in Lean with one field, and an object of the run-time system in the compiled program. A program may use the
constructor, the field and a match: the equations `_hydropus_eq` for the names `ctor`, `contents` and `cases` give them as code over the operations. -/
structure PrimType where
  type : Name
  ctor : Name
  /-- the field, as a function -/
  contents : Name
  /-- the number of the parameters of the type -/
  pars : Nat
  /-- the constructor, as a definition -/
  make : Name
  /-- the object -/
  rep : Rep
  /-- the operations: builtins with the Lean functions whose code is meant for them -/
  ops : List PrimOp
  /-- For the front `.compiler`: the functions of Lean that a function with code replaces. The other ones have an equation `_hydropus_eq`. -/
  swaps : List (Name × Name)

/-- `casesOn` of the type. -/
def PrimType.cases (p : PrimType) : Name := .str p.type "casesOn"

end Middle.Inline.Arr
