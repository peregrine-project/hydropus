import Middle.Inline.Arr.RecA
import Middle.Inline.Arr.RecB
import Middle.Inline.Arr.Eqs

/-!
# The primitive types, and the search for the data of the linking

* **`prims`**: the records of the primitive types. `primOps`: their operations.
* `linkP` checks a `LinkI`: the functions that are linked to a builtin, the order of their parameters, and the names of the front. `findI` computes it
  from the program and the operations. No theorem speaks of this search: `linkP` checks the result.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

/-- **The primitive types.** The fronts, the linking and the theorems have no other list. -/
def prims : List PrimType := [arrT, bytT]

def primTypes : List Name := prims.map (·.type)
/-- Their constructors. -/
def primCtors : List Name := prims.map (·.ctor)
/-- The functions that open a value or build one from its contents. -/
def primOpens : List Name := prims.flatMap fun p => [p.ctor, p.contents, p.cases]

/-- **The operations of the interface.** -/
def primOps : List PrimOp := prims.flatMap (·.ops)

/-- The Lean functions of the operations. -/
def primImpls : List Name := primOps.flatMap (·.impls)

/-- The function that the constant `g` stands for: pass B makes a chain of partial applications. -/
def chase (P : IProg) (fuel : Nat) : Nat → Name → Name
  | n + 1, g => match treeD P fuel g with
    | some (_, t) => match last t none with
      | some h => chase P fuel n h
      | none => g
    | _ => g
  | _, g => g
where
  last : T → Option Name → Option Name
  | .bind (.pap h _) k, _ => last k (some h)
  | .ret _, r => r
  | _, _ => none

def T.ctors : T → List CtorInfo
  | .bind (.ctor i _) k => i :: k.ctors
  | .bind _ k => k.ctors
  | .ite _ a b => a.ctors ++ b.ctors
  | .ret _ => []
  | .no => []

/-- The closures without arguments. -/
def T.paps : T → List Name
  | .bind (.pap g []) k => g :: k.paps
  | .bind _ k => k.paps
  | .ite _ a b => a.paps ++ b.paps
  | .ret _ => []
  | .no => []

/-- The names of the front, from the constructors `cs` and the closures `ps` of the trees. The front names a constructor by its type and its position. A
constructor that no tree has gets a name of its own. -/
def findN (cs : List CtorInfo) (ps : List Name) : Ns :=
  let c (ns : List Name) (i : Nat) : CtorInfo :=
    (cs.find? fun j => ns.contains j.name).getD { name := ns.headD .anonymous, cidx := i, size := 0, usize := 0, ssize := 0 }
  { reps := prims.map (·.rep)
    tys := prims.map fun p => (p.type, c [.str p.type "c0", p.ctor] 0)
    bx := ps.head?.getD `box
    cn := c [`List.c0] 0, cc := c [`List.c1] 1, cf := c [`Bool.c0] 0, ct := c [`Bool.c1] 1 }

/-- **The data of the linking**, for the functions `want` of the program with the Lean functions that they come from. A function that the program does
not have is left out. -/
def findI (ops : List PrimOp) (P : IProg) (fuel : Nat) (want : List (Name × Name)) : Except String LinkI := do
  let gs := (want.filter fun q => (P.decl? q.1).isSome).map fun q => (chase P fuel 20 q.1, q.2)
  let ts := gs.flatMap fun q => match treeD P fuel q.1 with
    | some (_, t) => t :: t.calls.filterMap fun h => (treeD P fuel h).map (·.2)
    | none => []
  let N := findN (ts.flatMap T.ctors) (ts.flatMap T.paps)
  let mut ents : List (Name × Ent) := []
  let mut ord : Ord := []
  for (g, f) in gs do
    let some (e, o) := (ops.filter (·.impls.contains f)).findSome? fun p => p.find P fuel N g
      | throw s!"{f}: the code of {g} has none of the forms of the interface"
    ents := ents ++ [(g, e)]
    ord := ord ++ o.filter fun q => (ord.get q.1).isNone
  return ⟨N, ents, ord⟩

end Middle.Inline.Arr
