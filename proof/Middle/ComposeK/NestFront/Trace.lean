import Middle.ComposeK.Iface15.EvalMA
import Middle.ComposeK.NestFront.TreeGen

/-!
# Trees from the run of a program. Not trusted.

For a function by well-founded recursion no fixed number of case distinctions makes the function and its compiled body convertible: the copy of the
generator has the value of finitely many unfoldings (`Gen.lean`). A closed program has one run. `callsOf` records its calls of recursive functions,
and `treeOfCalls` gives the tree that these calls fit: a case distinction at every argument that is a constructor, and `stop` at the constructors
that no call has there.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Middle.ComposeK.Iface15 LcnfProof.Keq EraseProof.Nest EraseProof.ProgModel.Gen
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.NestFront

/-- A call of a recursive function: its name and its values. -/
abbrev Call := Name × List Lean.Expr

unsafe def recordImpl (ref : IO.Ref (Array Call)) (c : Name) (_us : List Level) (vs : List Lean.Expr) : Bool :=
  unsafeBaseIO do
    ref.modify (·.push (c, vs))
    return !(← ref.get).isEmpty

/-- An oracle that accepts each call and records it. -/
@[implemented_by recordImpl]
opaque record (ref : IO.Ref (Array Call)) (c : Name) (us : List Level) (vs : List Lean.Expr) : Bool

unsafe def callsOfImpl (s : FrontSrc) (fuel : Nat) : Option (Array Call) := unsafeBaseIO do
  let ref ← IO.mkRef #[]
  match evalMA (envOf s) (record ref) fuel s.e with
  | some _ => return some (← ref.get)
  | none => return none

/-- The calls of recursive functions in the run of the program, or `none` if the evaluator does not reach a value. -/
@[implemented_by callsOfImpl]
opaque callsOf (s : FrontSrc) (fuel : Nat) : Option (Array Call)

/-- The index of the constructor of a value, the number of constructors of its type and the fields of the value. Literals only with `nats`; a proof
has none. -/
def ctorOf? (σ : EvalEnv) (nats : Bool) : Lean.Expr → Option (Nat × Nat × List Lean.Expr)
  | .lit (.natVal 0) => if nats then some (0, 2, []) else none
  | .lit (.natVal (n + 1)) => if nats then some (1, 2, [.lit (.natVal n)]) else none
  | v => match v.getAppFn with
    | .const C _ => match findDecl σ.decls C with
      | some (.ctorInfo cv) => match findDecl σ.decls cv.induct with
        | some (.inductInfo iv) =>
          if σ.propInd cv.induct || (argsOf v).length != cv.numParams + cv.numFields then none
          else some (cv.cidx, iv.ctors.length, (argsOf v).drop cv.numParams)
        | _ => none
      | _ => none
    | _ => none

/-- The tree that the calls fit, from the position `i` on. -/
partial def treeOfCalls (σ : EvalEnv) (nats : Bool) (i : Nat) (calls : List (List Lean.Expr)) : LTree :=
  if calls.all (·.length ≤ i) then .eval else
    let cs := calls.map fun vs => (vs[i]?.bind (ctorOf? σ nats), vs)
    match cs.findSome? (·.1) with
    | none => treeOfCalls σ nats (i + 1) calls
    | some (_, n, _) =>
      -- a call without a constructor here fits no case distinction
      if cs.any (·.1.isNone) then treeOfCalls σ nats (i + 1) calls else
        .split i ((List.range n).map fun c =>
          match cs.filterMap fun
            | (some (c', _, fs), vs) => if c' == c then some (vs ++ fs) else none
            | _ => none with
          | [] => .stop
          | calls => treeOfCalls σ nats (i + 1) calls)

/-- The fuel of the evaluator for the run. -/
def traceFuel : Nat := 100000

/-- **The trees of a function that the run of `s` gives**: with case distinctions on literals, if all are small, and without. -/
def tracedTrees (s : FrontSrc) (calls : Thunk (Option (Array Call))) (f : Name) (m : Nat) : List LTree := match calls.get with
  | none => []
  | some cs =>
    let vs := (cs.toList.filter fun c => c.1 == f && c.2.length == m).map (·.2) |>.eraseDups
    let σ := envOf s
    let small := vs.all fun vs => vs.all fun v => (v.find? fun
      | .lit (.natVal n) => decide (50 < n)
      | _ => false).isNone
    -- With the literals taken apart both sides compute to values. Without them a comparison of numbers stays in the terms as a condition.
    (if small then [treeOfCalls σ true 0 vs] else []) ++ [treeOfCalls σ false 0 vs]

end Middle.NestFront
