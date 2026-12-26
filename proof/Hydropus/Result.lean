import Middle.Inline.Hyd.Route

/-!
# What the result of a program is

The value of a Lean program is a `Nat`, by its type. A λ□ or λpure file has no type, and at run time a constructor without fields and a
small number are the same word. So the kind of the result is computed at compile time, and `main` in `runtime/hydropus_rt.c` is told what
to print (`Kind.flags`).

`kindOf` uses the table of the flow analysis of the route (`Middle.Inline.Hyd.FlowC`): the abstract values that the function
`passB.main` returns. The table is used only if it passes the check `flowCB`. That each value of the program is in the table follows
from that check in the proof of `FlowC.sizes_of_flowC`; it is not stated as a theorem here.
-/

open Lean Lean.Compiler.LCNF Middle.Inline.Hyd.FlowC

namespace Hydropus

/-- What `main` prints. -/
inductive Kind where
  /-- A number: a small one in a word, or a large one. -/
  | number
  /-- A number in unary: the constructors `O` and `S` of an inductive type `nat`. -/
  | unary
  /-- No number: `main` says so. -/
  | object (what : String)
  deriving Repr, Inhabited

/-- The names of the constructors that a function builds with a tag and a size. -/
def ctorNames (tag size : Nat) : Nat → Code .impure → List Name
  | n + 1, .let d k => (match d.value with
      | .ctor ci _ _ => if ci.cidx == tag && ci.size == size then [ci.name] else []
      | _ => []) ++ ctorNames tag size n k
  | n + 1, .jp d k => ctorNames tag size n d.value ++ ctorNames tag size n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => ctorNames tag size n a.getCode
  | _, _ => []

/-- A constructor of an inductive type `nat`, by the names of pass B (`….nat.c0`). -/
def isNatCtor : Name → Bool
  | .str (.str _ t) _ => t.toLower == "nat"
  | _ => false

/-- The kind that the abstract values `S` of the result have in a table; `none` if they are of several kinds. `isNat` tells the
constructors of numbers in unary by their names. -/
partial def kindIn (isNat : Name → Bool) (ds : List (Decl .impure)) (fuel : Nat) (m : Map Nat) (root : Name × Nat) : Option Kind :=
  let vals (t : Tc Nat) := tabC m t
  let names (g : Name × Nat) (tag size : Nat) : List Name := match ds.find? (·.name == g.1) with
    | some d => match d.value with
      | .code b => ctorNames tag size fuel b
      | .extern _ => []
    | none => []
  let isO (i : Ic Nat) : Bool := match i with
    | .obj g 0 0 _ => (names g 0 0).all isNat
    | _ => false
  let rec unary (todo : List (Ic Nat)) (seen : Std.HashSet (Ic Nat)) : Bool := match todo with
    | [] => true
    | i :: todo =>
      if seen.contains i then unary todo seen else
      if isO i then unary todo (seen.insert i) else match i with
      | .obj g 1 1 (List.cons (some x) List.nil) => (names g 1 1).all isNat && unary (vals (.var g x) ++ todo) (seen.insert i)
      | _ => false
  let S := vals (.res root)
  let shape : Ic Nat → Option String
    | .num => none
    | .obj g t s _ => some s!"an object of {match (names g t s).head? with | some n => s!"the constructor `{n}`" | none => s!"tag {t}"}"
    | .clo .. => some "a function"
    | .jps .. => some "a join point"
  if S.isEmpty then none
  else if S.all (· == .num) then some .number
  else if unary S {} then some .unary
  else if S.contains .num then none
  else (S.filterMap shape).head?.map .object

/-- **The kind of the result** of a λpure program, with the shortest contexts of calls that tell it. -/
def kindOf (ds : Array (Decl .impure)) (isNat : Name → Bool := isNatCtor) : Kind :=
  let l := ds.toList
  let fuel := 100000
  let P := PureVeir.Proof.RcMain.progC l
  let root := LcnfProof.PassB.mainName
  let T := reachC fuel l
  let N := numberC fuel l
  let try1 (k : Nat) : Option Kind :=
    let pk := pickC T N k
    let m := tableC pk 0 fuel 20000 1000000 P root
    if flowCB pk m fuel P (root, 0) then kindIn isNat l fuel m (root, 0) else none
  ([0, 1, 2, 4, 8].findSome? try1).getD (.object "a value of which the compiler cannot tell whether it is a number")

/-- The definitions for the C compiler, which `runtime/hydropus_rt.c` reads. -/
def Kind.flags : Kind → Array String
  | .number => #["-DHYDROPUS_RESULT=0"]
  | .unary => #["-DHYDROPUS_RESULT=1"]
  | .object w => #["-DHYDROPUS_RESULT=2", s!"-DHYDROPUS_WHAT={(repr w).pretty 100000}"]

end Hydropus
