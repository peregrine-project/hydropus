import Hydropus.IO.Check
import Middle.RouteRR.Rc0.Eval

/-!
# The drivers in VeIR's interpreter: programs and checks

The tests are in `TestTree.lean`, `TestLoop.lean`, `TestFun.lean` and `TestReview.lean`, which run independently: from `proof/Middle`, `lake build` of
the four modules. Each program goes through the kernel front (`sourceOf`, `kernelPure`), the three
checks of `compile_correct`, and `Route.emitBig`; then `drive` or `runObs`, the drivers of the statements, run on the built module with
`Veir.interpretSym`. The expected answer is the value of `Tree.trace` or of the function in Lean. A difference, or a live object at the end, is an error.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler

namespace Hydropus.IO.Test

/-! ## Programs -/

open MonadNatIO in
/-- `prog` of the template `FreeIO.lean`, word for word. -/
def prog {m : Type → Type} [Monad m] [MonadNatIO m] : m Nat := do
  let x ← getNat
  putNat x
  putNat (x + 1)
  return x + x

/-- The same `prog` runs in Lean's `IO`. -/
instance : MonadNatIO _root_.IO where
  putNat n := IO.println (toString n)
  getNat := return 3

def progKit : (i : Nat) → Kit i := kit (Prog.tree prog)

/-- As many operations as the input says. -/
def down : Nat → Prog Unit
  | 0 => pure ()
  | n + 1 => do MonadNatIO.putNat n; down n

def loopTree : Tree := Prog.tree do let n ← MonadNatIO.getNat; down n; return n
def loopKit : (i : Nat) → Kit i := kit loopTree

/-- A message of any length: first its number of words, then the words; a checksum with two numbers as its state. The response `0` to the length is an
empty message. -/
def sumTree : Tree := Prog.tree do
  let n ← Prog.call 2 0
  let s ← foldRead 3 (fun (s : Nat × Nat) w => ((s.1 + w) % 65521, (s.2 + s.1 + w) % 65521)) n (1, 0)
  let _ ← Prog.call 0 s.2
  return s.1
def sumKit : (i : Nat) → Kit i := kit sumTree

/-- An error is a response: 0 for an error, `n + 1` for the number `n`. The program tries once more. -/
def errTree : Tree := Prog.tree do
  let r ← Prog.call 1 0
  match r with
  | n + 1 => return n
  | 0 => do
    let r ← Prog.call 1 1
    match r with
    | n + 1 => return n
    | 0 => return 99
def errKit : (i : Nat) → Kit i := kit errTree

def fTwo (x : Nat) : Nat := x + 2
def fConst (_ : Nat) : Nat := 7
def fSucc : Nat → Nat := Nat.succ
def fPart : Nat → Nat := Nat.add 5
def fIter (x : Nat) : Nat := Nat.rec 1 (fun _ s => (s * 3) % 1000003) x
def fBranch (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1
def fPair : Nat → Nat := let p := (fun x => x * x, 4); fun x => p.1 x + p.2

/-! ## The runs -/

/-- The module of the constant `n`, after the checks; `ty` is the one of the form of the main term. -/
def moduleOf (ty : Middle.FrontProg.Closed.FrontSrc → Bool) (n : Name) : CoreM Middle.RouteRR.RcM.VBuilt := do
  let s ← (sourceOf {} (mkConst n)).run'
  unless ty s.user do throwError "{n}: the main term has not the right form"
  unless plainB s.src do throwError "{n}: the main term is a constructor, a `casesOn`, a recursor or a quotient function"
  for c in checks none s.toUserSource do unless c.holds do throwError "{n}: {c.name}: {c.detail}"
  match kernelPure ({} : Config).route.box s.src with
  | .error r => throwError "{n}: {toString r}"
  | .ok ds => match emit { io := .function } ds, Middle.Inline.Hyd.Route.emitBig {} ds with
    | .ok o, some (_, q) =>
      unless o.whole && o.text == q.C.module.print do throwError "{n}: the text is not that of the module for numbers of any size"
      return q
    | _, _ => throwError "{n}: no module"

/-- The start memory, and the objects of a run that are live. -/
def start (q : Middle.RouteRR.RcM.VBuilt) : MemoryState := q.m₀ Middle.RouteRR.Rc0.rtH (2 ^ 32)
def oracle (q : Middle.RouteRR.RcM.VBuilt) : CallOracle := interpretSym (q.M Middle.RouteRR.Rc0.rtH)
def fresh (m₀ m : MemoryState) : List MemoryObject := (m.objects.toList.drop m₀.objects.size).filter fun o => o.frame.isNone

def checkTree (n : Name) (t : Tree) (inputs : List (List Nat)) : CoreM Unit := do
  let q ← moduleOf (fun s => (kitOf s).isSome && !isFunB s) n
  for rs in inputs do
    match drive (oracle q) rs (start q) with
    | .ok (m, out) =>
      let new := fresh (start q) m
      unless out = t.trace rs do throwError "{n} at {rs}: {repr out}, expected {repr (t.trace rs)}"
      unless new.all (!·.live) do throwError "{n} at {rs}: live objects"
      IO.println s!"{n} at {rs}: {repr out}, allocated {new.length}, live 0"
    | .ub _ => throwError "{n} at {rs}: undefined behaviour"
    | .fail _ => throwError "{n} at {rs}: failure"

def checkFun (n : Name) (f : Nat → Nat) (inputs : List Nat) : CoreM Unit := do
  let q ← moduleOf (fun s => isFunB s && (kitOf s).isNone) n
  for x in inputs do
    match runObs (oracle q) (.app .main (.num x)) (start q) with
    | .ok (m, v) =>
      unless unbox v = some (f x) do throwError "{n} at {x}: {repr (unbox v)}, expected {f x}"
      unless (fresh (start q) m).all (!·.live) do throwError "{n} at {x}: live objects"
    | .ub _ => throwError "{n} at {x}: undefined behaviour"
    | .fail _ => throwError "{n} at {x}: failure"
  IO.println s!"{n}: right at {inputs}"

def list (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f

/-! ## The statements of the proof on the real definitions

`passes_num`: an observation has the same number in `ds` and in `dsBig ds`. The model of `Runs` has code for `pg_apply_1`, so its failure is not
trivial (`pg_inc` and `pg_dec` are in the model itself). -/

/-- The number of an observation in λpure. -/
def pureNum? (ds : Array (Decl .impure)) (fuel : Nat) (a : Obs) : Option Nat :=
  let P := LcnfProof.PassB.N.progOfDecls ds
  let rec go : Obs → Option LcnfProof.Impure.IVal
    | .main => match LcnfProof.Impure.evalDecl P fuel LcnfProof.PassB.mainName with | .ok v => some v | _ => none
    | .num n => some (.num n)
    | .app f x => do
      let vf ← go f
      let vx ← go x
      match LcnfProof.Impure.applyVal P fuel vf (List.cons vx .nil) with | .ok v => some v | _ => none
  match go a with | some (.num n) => some n | _ => none

open PureVeir.Proof PureVeir.Proof.RcMain in
/-- The number of an observation in the program with counts of `ds` (`pureNum_counted`). -/
def cntNum? (K : RcRlink.Kd) (ds : Array (Decl .impure)) (fuel : Nat) (a : Obs) : Option Nat :=
  let X := (Middle.Inline.Hyd.Fast.coreOf K ds).X
  let P := Live.Reu.progR X.dr X.ss
  let rec go : Obs → Option PureVeir.Impure.IVal
    | .main => match PureVeir.Impure.callDecl P fuel LcnfProof.PassB.mainName .nil with | .ok v => some v | _ => none
    | .num n => some (.num n)
    | .app f x => do
      let vf ← go f
      let vx ← go x
      match PureVeir.Impure.applyVal P fuel vf (List.cons vx .nil) with | .ok v => some v | _ => none
  match go a with | some (.num n) => some n | _ => none

/-- The functions of the model, from the counted program that the command computes (`coreOf`). `tableB` computes it without sharing, which takes minutes. -/
def tableF (r : Middle.Inline.Hyd.Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) : List (ByteArray × PureVeir.Compiler.MFunc) :=
  PureVeir.Proof.Loop.tableSD r.direct C LcnfProof.PassB.mainName (Middle.Inline.Hyd.Fast.coreOf r.kind (r.dsBig ds)).X

theorem tableF_eq (r : Middle.Inline.Hyd.Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) : tableF r ds C = Middle.Inline.Big.tableB r ds C := by
  unfold tableF
  rw [Middle.Inline.Hyd.Fast.coreOf_X]

def checkPure (n : Name) (obs : List (Obs × Nat)) : CoreM Unit := do
  let s ← (sourceOf {} (mkConst n)).run'
  let .ok ds := kernelPure ({} : Config).route.box s.src | throwError "{n}: refused"
  let r : Middle.Inline.Hyd.Route := {}
  let some (C, _) := r.emitBig ds | throwError "{n}: no module"
  unless (tableF r ds C).any (·.1 == sym "pg_apply_1") do throwError "{n}: the model has no pg_apply_1"
  for (a, k) in obs do
    let (x, y, z) := (pureNum? ds 3000 a, pureNum? (r.dsBig ds) 3000 a, cntNum? r.kind (r.dsBig ds) 3000 a)
    unless x = some k && y = some k && z = some k do throwError "{n}: {repr x}, {repr y} and {repr z}, expected {k}"
  IO.println s!"{n}: {obs.length} observations equal in both λpure programs, and in the program with counts"

/-- The first two nodes of a tree. -/
def nodes (t : Tree) (r : Nat) : List (Obs × Nat) :=
  List.cons (.ask .start 0, t.ask 0) <| List.cons (.ask .start 1, t.ask 1) <|
    List.cons (.ask (.next .start r) 0, (t.next r 0).ask 0) <| List.cons (.ask (.next .start r) 1, (t.next r 0).ask 1) .nil

end Hydropus.IO.Test
