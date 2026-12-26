import NaturalModel.LBEvalFuel.Machine
import LeanToLambdaBox.Erasure.Command

/-!
# Running the λ□ fuel evaluator on the programs `#erase` emits

`eraseProgram f` erases the constant `f` as `#erase f config {nat := .peano, extern :=
.preferLogical}` does; `runOn` applies the erased main term to the λ□ encoding of
an input, runs the fuel evaluator, and reads the value back into a Lean value (`LBRead`). These are
tests: the run of the eraser is not proved here.
-/

open Lean Erasure EraseProof

namespace NaturalModel.LBEvalFuel

/-- The erasure configuration of the tests: unary `Nat` with Lean's own definitions of the `Nat`
operations, so that the program has no axioms for the evaluator to get stuck on. -/
def testConfig : ErasureConfig := { nat := .peano, extern := .preferLogical }

/-- The program `#erase f config testConfig` emits: the environment and the main term. -/
def eraseProgram (f : Name) (cfg : ErasureConfig := testConfig) :
    CoreM (GlobalDeclarations × LBTerm) := do
  let (p, _) ← eraseEntry (EnvView.ofEnvironment (← getEnv)) cfg (.const f [])
  match p with
  | .untyped lenv (some t) => pure (lenv, t)
  | .untyped _ none => throwError "no main term"

def natIid : InductiveId := ⟨toKername ``Nat, 0⟩

/-- λ□ encodings of Lean values (inputs) and their read-back (results). -/
class LBWrite (α : Type) where
  write : α → LBTerm

class LBRead (α : Type) where
  read : LBTerm → Option α

/-- `Nat` in the `peano` encoding, built iteratively. -/
def lbNat (n : Nat) : LBTerm :=
  Nat.repeat (fun t => .app (.construct natIid 1 []) t) n (.construct natIid 0 [])

instance : LBWrite Nat := ⟨lbNat⟩
/-- The argument `()` of the `Unit → α` benchmarks, which do not inspect it: `□` (the program's
environment need not declare `PUnit`, and `construct` of an undeclared inductive is stuck). -/
instance : LBWrite Unit := ⟨fun _ => .box⟩

/-- Read back a `Nat` value, iteratively. -/
def readNat (t : LBTerm) : Option Nat := Id.run do
  let mut t := t
  let mut k := 0
  for _ in [0:1000000000] do
    match t with
    | .app (.construct i 1 []) t' =>
      if i.mutualBlockName == natIid.mutualBlockName then t := t'; k := k + 1 else return none
    | .construct i 0 [] =>
      return if i.mutualBlockName == natIid.mutualBlockName then some k else none
    | _ => return none
  return none

instance : LBRead Nat := ⟨readNat⟩

def listIid : InductiveId := ⟨toKername ``List, 0⟩

/-- Lists in the encoding of `#erase`: the constructors applied to the erased type (`□`). -/
instance {α} [LBWrite α] : LBWrite (List α) where
  write l := l.foldr (fun x acc => .app (.app (.app (.construct listIid 1 []) .box)
    (LBWrite.write x)) acc) (.app (.construct listIid 0 []) .box)

/-- Constructor index and arguments of a value `mkApps (construct i c []) args`. -/
def ctorView (t : LBTerm) : Option (Kername × Nat × List LBTerm) :=
  match decompApps t with
  | (.construct i c [], args) => some (i.mutualBlockName, c, args)
  | _ => none

instance : LBRead Bool where
  read t := match ctorView t with
    | some (k, 0, []) => if k == toKername ``Bool then some false else none
    | some (k, 1, []) => if k == toKername ``Bool then some true else none
    | _ => none

instance : LBRead Unit where
  read t := match ctorView t with
    | some (_, 0, []) => some ()
    | _ => none

/-- Lists: `nil`/`cons` applied to the erased type parameter (`□`), read iteratively. -/
def readList {α} (rd : LBTerm → Option α) (t : LBTerm) : Option (List α) := Id.run do
  let mut t := t
  let mut acc : Array α := #[]
  for _ in [0:1000000000] do
    match ctorView t with
    | some (_, 0, [_]) => return some acc.toList
    | some (_, 1, [_, x, xs]) =>
      match rd x with
      | some a => acc := acc.push a; t := xs
      | none => return none
    | _ => return none
  return none

instance {α} [LBRead α] : LBRead (List α) := ⟨readList LBRead.read⟩

/-- Fuel of the tests: a bound on the depth of the evaluation derivation, not on its size. -/
def testFuel : Nat := 100000000

/-- Run the erased `f` on the input `x`: the read-back result, or `none`. -/
def runOn {α β} [LBWrite α] [LBRead β] (lenv : GlobalDeclarations) (main : LBTerm) (x : α) :
    Option β :=
  (lbEvalFuel testFuel lenv (.app main (LBWrite.write x))).bind LBRead.read

/-- Run the erased program with the checked environment machine. -/
def runOnEnv {α β} [LBWrite α] [LBRead β] (lenv : GlobalDeclarations) (main : LBTerm) (x : α) :
    Option β :=
  (lbEvalEnv testFuel lenv (.app main (LBWrite.write x))).bind LBRead.read

/-- Milliseconds, three decimals, between two `IO.monoNanosNow` readings. -/
def msStr (a b : Nat) : String :=
  let us := (b - a) / 1000
  let frac := toString (us % 1000)
  s!"{us / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

/-- One row of the test table: program, input, whether the environment machine agrees with Lean,
its time, the time of the fuel evaluator (when `subst`), and that of Lean's own run (ms, all in the interpreter of
`#eval`). The erased main term is applied to the encoded inputs `args`. -/
def testCore {β} [LBRead β] [BEq β] [ToString β] (name : Name) (args : List LBTerm)
    (input : String) (lean : Unit → β) (subst : Bool := false)
    (cfg : ErasureConfig := testConfig) : CoreM String := do
  let r? ← try (some <$> eraseProgram name cfg) catch _ => pure none
  match r? with
  | none => pure s!"| {name} | {input} | erasure failed | | | | |"
  | some (lenv, main) =>
    let t := mkApps main args
    let t0 ← IO.monoNanosNow
    let r : Option β ← IO.lazyPure fun _ => (lbEvalEnv testFuel lenv t).bind LBRead.read
    let t1 ← IO.monoNanosNow
    let rs : Option β ← if subst then
      IO.lazyPure fun _ => (lbEvalFuel testFuel lenv t).bind LBRead.read else pure none
    let t2 ← IO.monoNanosNow
    let l ← IO.lazyPure lean
    let t3 ← IO.monoNanosNow
    let agree := r == some l
    let okS := if subst then (if rs == some l then " (subst: yes)" else " (subst: NO)") else ""
    let res := match r with | some v => toString v | none => "none"
    pure s!"| {name} | {input} | {if agree then "yes" else "NO"}{okS} | {msStr t0 t1} | {
      if subst then msStr t1 t2 else "–"} | {msStr t2 t3} | {res.take 40} |"

/-- A row for a one-argument function. -/
def testRow {α β} [LBWrite α] [LBRead β] [BEq β] [ToString α] [ToString β] (name : Name)
    (f : α → β) (x : α) (subst : Bool := false) (cfg : ErasureConfig := testConfig) :
    CoreM String :=
  testCore name [LBWrite.write x] (toString x) (fun _ => f x) subst cfg

/-- Print the rows. -/
def testTable (rows : List (CoreM String)) : CoreM Unit := do
  IO.println "| program | input | agrees | lbEvalEnv ms | lbEvalFuel ms | Lean ms | result |"
  IO.println "|---|---|---|---|---|---|---|"
  for r in rows do
    IO.println (← r)

end NaturalModel.LBEvalFuel
