import Hydropus.Entry.Types

/-!
# Tests of the class of first-order types

One type for each way to build one in Lean's grammar of declarations, and one for each reason of a refusal.
-/

open Lean Meta Elab Command Hydropus.Entry

namespace Hydropus.Entry.Test

/-- `#rows T`: the rows of a type, in one line for each. -/
elab "#rows " t:term : command => liftTermElabM do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← signatureOf e with
  | .error m => logInfo m!"refused: {m}"
  | .ok s =>
    let field : Name × Field → String
      | (n, .erased) => s!"{n}:-"
      | (n, .row i) => s!"{n}:{i}"
    let row : Row → String
      | .nat => "Nat"
      | .data n p cs => s!"{n}/{p} " ++ " | ".intercalate (cs.map fun c => c.name.getString! ++ " " ++ toString (c.fields.map field))
      | .special n es => s!"{n}! {es}"
    unless (s.res :: s.args.map (·.2)).all Table.closed do throwError "a field names no row"
    logInfo ("\n".intercalate ((s.args.map fun (n, T) => s!"{n}: {T.toList.map row}") ++ List.cons s!"→ {s.res.toList.map row}" List.nil))

inductive Colour | red | green | blue
structure Point where
  x : Nat
  y : Nat
structure Pos where
  val : Nat
  pos : 0 < val
inductive Bin (α : Type) | leaf | node (l : Bin α) (a : α) (r : Bin α)
inductive Rose | mk (kids : List Rose)
mutual
inductive Even | zero | succ (o : Odd)
inductive Odd | succ (e : Even)
end
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
structure Dyn where
  ty : Type
  n : Nat
abbrev Alias := Prod Nat Bool
structure Big (α : Type) (n : Nat) where
  k : Fin n
  a : α
inductive Fun | mk (f : Nat → Nat)
inductive Perfect : Type → Type 1 | leaf {α : Type} (a : α) : Perfect α | node {α : Type} (p : Perfect (α × α)) : Perfect α
def Fam : Nat → Type | 0 => Nat | _ => Bool
structure Dep where
  n : Nat
  v : Fam n
def Same (_ _ : Nat) : Prop := True
inductive None_

/-- info: → [Nat] -/
#guard_msgs in #rows Nat
/-- info: → [Hydropus.Entry.Test.Colour/0 red [] | green [] | blue []] -/
#guard_msgs in #rows Colour
/-- info: → [Hydropus.Entry.Test.Point/0 mk [x:1, y:1], Nat] -/
#guard_msgs in #rows Point
/-- info: → [Hydropus.Entry.Test.Pos/0 mk [val:1, pos:-], Nat] -/
#guard_msgs in #rows Pos
/-- info: → [Hydropus.Entry.Test.Bin/1 leaf [] | node [l:0, a:1, r:0], Bool/0 false [] | true []] -/
#guard_msgs in #rows Bin Bool
/-- info: → [Hydropus.Entry.Test.Rose/0 mk [kids:1], List/1 nil [] | cons [head:0, tail:1]] -/
#guard_msgs in #rows Rose
/-- info: → [Hydropus.Entry.Test.Even/0 zero [] | succ [o:1], Hydropus.Entry.Test.Odd/0 succ [e:0]] -/
#guard_msgs in #rows Even
/-- info: → [Hydropus.Entry.Test.Vec/1 nil [] | cons [n:1, a:1, v:0], Nat] -/
#guard_msgs in #rows Vec Nat 3
/-- info: → [Hydropus.Entry.Test.Dyn/0 mk [ty:-, n:1], Nat] -/
#guard_msgs in #rows Dyn
/-- info: → [Prod/2 mk [fst:1, snd:2], Nat, Bool/0 false [] | true []] -/
#guard_msgs in #rows Alias
/-- info: → [Hydropus.Entry.Test.Big/2 mk [k:1, a:1], Fin/1 mk [val:2, isLt:-], Nat] -/
#guard_msgs in #rows Big (Fin 4) 3
/-- info: → [Sigma/2 mk [fst:1, snd:2], Nat, Fin/1 mk [val:1, isLt:-]] -/
#guard_msgs in #rows (n : Nat) × Fin n
/-- info: → [Hydropus.Entry.Test.None_/0 ] -/
#guard_msgs in #rows None_
#guard_msgs (drop info) in #rows List (Option (UInt8 × Char))
#guard_msgs (drop info) in #rows String → Array UInt64 → Except String (List Int)

/-- info: a: [Prod/2 mk [fst:1, snd:2], Nat, Bool/0 false [] | true []]
b: [Nat]
→ [List/1 nil [] | cons [head:1, tail:0], Nat] -/
#guard_msgs in #rows (a : Alias) → (b : Nat) → List Nat

/-! ## Refusals -/

/-- info: refused: the type of the result is not first order: it contains a function, of the type
  Nat → Nat -/
#guard_msgs in #rows Fun
/-- info: refused: the type of argument 1 (`f`) is not first order: it contains a function, of the type
  Nat → Nat -/
#guard_msgs in #rows (f : Nat → Nat) → Nat
/-- info: refused: the type of the result is not first order: it contains an inductive type with a type as an index:
  Perfect Nat -/
#guard_msgs in #rows Perfect Nat
/-- info: refused: the type of the result is not first order: it contains a type that is computed from a value:
  Fam n -/
#guard_msgs in #rows Dep
/-- info: refused: the type of the result is not first order: it contains a type without constructors, such as a quotient or an axiom:
  Quot Same -/
#guard_msgs in #rows Quot Same
/-- info: refused: the type of the result is not first order: it contains a proposition or a universe where a value is needed:
  Type -/
#guard_msgs in #rows Type
/-- info: refused: the type of the result is not first order: it contains a proposition or a universe where a value is needed:
  True -/
#guard_msgs in #rows True
/-- info: refused: the type of the program depends on the value of argument 1 (`n`) -/
#guard_msgs in #rows (n : Nat) → Fin (n + 1)

end Hydropus.Entry.Test
