import NaturalModel.Er.Gen.Slots
import NaturalModel.Er.Gen.Walk

/-!
# The marked slots of the constructors of a program

`marksTable decls Ts`: a slot is marked if a variable of its *declared* type is erased by the eraser's own test (`Pure.isErasable`), in the telescope
of the constructor before instantiation: the type is a sort, a proposition or a function into one. `slotsB` with these marks is the check of an
emitted program.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof

/-- The marks of the first `n` binders of the type `T`, below the locals `ls`. -/
def teleMarks (decls : List ConstantInfo) : Nat → List Local → Expr → List Bool
  | 0, _, _ => .nil
  | n + 1, ls, .forallE x A b _ =>
    let v := fv ls.length
    let ls' := ⟨v, x, A, none⟩ :: ls
    (match Pure.isErasable ⟨decls⟩ oracleFuel ls' (.fvar v) with
      | .ok m => m
      | .error _ => false) :: teleMarks decls n ls' (b.instantiate1' (.fvar v))
  | _ + 1, _, _ => .nil

/-- The marked slots of a constructor: its parameters and its fields, in the order of the declaration. -/
def ctorMarks (decls : List ConstantInfo) (c : Name) : List Bool :=
  match findConst decls c with
  | some (.ctorInfo cv) => teleMarks decls (cv.numParams + cv.numFields) .nil cv.type
  | _ => .nil

/-- The marks of the inductive types `Ts`, as a table. -/
def marksTable (decls : List ConstantInfo) (Ts : List Name) : List (InductiveId × List (List Bool)) :=
  Ts.filterMap fun T => match findConst decls T with
    | some (.inductInfo iv) => some (WCtx.iid iv, iv.ctors.map (ctorMarks decls))
    | _ => none

/-- A table as marks. A constructor that is not in the table has no marks. -/
def flagsOf (t : List (InductiveId × List (List Bool))) : SlotFlags := fun i c =>
  match t.find? fun e => iidB e.1 i with
  | some (_, ms) => ms.getD c .nil
  | none => .nil

/-- The inductive types of a list of declarations. -/
def indsOf (decls : List ConstantInfo) : List Name := decls.filterMap fun
  | .inductInfo iv => some iv.name
  | _ => none

/-- **All slots of the program.** Each constructor of each declared inductive type has `□` where its declared type asks for it. -/
def allSlotsB (decls : List ConstantInfo) (lenv : GlobalDeclarations) (tb : LBTerm) : Bool :=
  let F := flagsOf (marksTable decls (indsOf decls))
  slotsEnv F lenv && slotsB F tb .nil

end NaturalModel.E4.Gen
