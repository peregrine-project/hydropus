import NaturalModel.Er.Gen.Walk
import NaturalModel.Er.Gen.ExampleSrc

/-!
# Tests of the walk on real definitions

The build fails if a result changes. For each program the shipped eraser runs with `structural := .kernel`, `findS`
finds the constants with their patterns, and `checkProg` compares every declared body with its source.
`expect n .nil`: accepted. `expect n [c, …]`: exactly the bodies of `c, …` are refused. `refuses`: the check refuses the
declarations if one body is replaced by a wrong one.
-/

set_option autoImplicit false

universe u v

-- outside `NaturalModel`: there the notations of Metalean change the meaning of `[a, b]`
namespace GenWalkTest

open Lean Erasure NaturalModel.E4.Gen

def appL {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appL xs ys)
def progApp : List Nat := appL (1 :: 2 :: .nil) (3 :: .nil)
def swapP {α : Type u} {β : Type v} (p : α × β) : β × α := (p.2, p.1)
def progSwap : Bool × Nat := swapP (3, true)
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def Vec.snds {β : Type} (d : β) : {n : Nat} → Vec Nat n → Vec β n → β
  | _, .nil, _ => d
  | _, .cons _ _, .cons b _ => b
def progSnds : Nat := (Vec.cons 1 Vec.nil).snds 0 (Vec.cons 2 Vec.nil)
def progState : Nat × Nat := (do let x ← get; set (x + 1); return x : StateM Nat Nat).run 3
def pairS {α : Sort u} (a : α) : PProd α Nat := ⟨a, 3⟩
def progPairS : Nat := (pairS trivial).2
def notB : Bool → Bool | true => false | false => true
def progNot : Bool := notB (notB true)
def progLet : Nat × Nat := let p := (1, 2); let f := fun x : Nat => (x, p.1); f p.2
def optGet {α : Type u} (d : α) : Option α → α | none => d | some a => a
def progOpt : Nat := optGet 3 (some 4)
def compF {α β γ : Type} (g : β → γ) (f : α → β) (x : α) : γ := g (f x)
def progEta : Option Nat := (fun h : Nat → Option Nat => h 3) some
def progQuot : Nat := Quot.lift (r := fun (_ _ : Nat) => True) (fun _ => 5) (fun _ _ _ => rfl) (Quot.mk _ 7)
def recA (n : Nat) : Nat := Nat.rec 1 (fun _ ih => .succ ih) n
def progRec : Nat := recA 2
def progTree : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih (Nat.succ x)) 3 : Nat → Nat) 4
def castV {α : Type} {n m : Nat} (h : n = m) (v : Vec α n) : Vec α m := h ▸ v
def progCast : Vec Nat 0 := castV rfl .nil
def tailO : List Nat → Option (Nat × List Nat) | [] => none | a :: l => some (a, l)
def progTail : Option (Nat × List Nat) := tailO [1, 2]
def decN (n : Nat) : Bool := if n = 2 then true else false
def progDec : Bool := decN 2
def progSub : { n : Nat // n = n } := ⟨2, rfl⟩
def progSubV : Nat := progSub.1
def predN (n : Nat) (h : n ≠ 0) : Nat := match n, h with | 0, h => absurd rfl h | k + 1, _ => k
def progPred : Nat := predN 3 (by decide)
noncomputable def trueR (h : True) (n : Nat) : Nat := True.rec (motive := fun _ => Nat) n h
noncomputable def progTrue : Nat := trueR trivial 3

/-- The declarations of a run under `.kernel`, the emitted term, and the constants with their patterns. -/
def run (n : Name) (structural : Config.Structural := .kernel) :
    CoreM (List ConstantInfo × GlobalDeclarations × LBTerm × List At) := do
  let view := EnvView.ofEnvironment (← getEnv)
  let cfg : ErasureConfig := { nat := .peano, extern := .preferLogical, structural }
  let e : Expr := .const n List.nil
  match collectDeps view cfg e with
  | .error _ => throwError "{n}: outside"
  | .ok decls =>
    match erasePure view cfg decls e with
    | .ok (.untyped lenv (some tb), _) => return (decls, lenv, tb, findS decls lenv .nil e tb)
    | _ => throwError "{n}: the run stops"

/-- The main term is accepted, and exactly the bodies of `bad` are refused. -/
def expect (n : Name) (bad : List Name) : CoreM Unit := do
  let (decls, lenv, tb, S) ← run n
  let e : Expr := .const n List.nil
  unless walk ⟨decls, lenv, S, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb do throwError "{n}: main term"
  let r := (S.filter fun a => !checkAt decls lenv S .nil a).map (·.1)
  unless r == bad do throwError "{n}: refused {r}; expected {bad}"
  unless checkProg decls lenv S .nil e tb == bad.isEmpty do throwError "{n}: checkProg"

/-- With the body `b` for the constant `c` the check refuses the program `n`. -/
def refuses (n c : Name) (b : LBTerm → LBTerm) : CoreM Unit := do
  let (decls, lenv, tb, S) ← run n
  let lenv' := lenv.map fun
    | (kn, .constantDecl ⟨some t⟩) => (kn, .constantDecl ⟨some (if kn == toKername c then b t else t)⟩)
    | d => d
  unless (bodyOf? lenv (toKername c)).isSome do throwError "{n}: no body for {c}"
  if checkProg decls lenv' S .nil (.const n List.nil) tb then throwError "{n}: a wrong body of {c} is accepted"

run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``NaturalModel.E4.Gen.Ex.prog, ``progApp, ``progSwap, ``progState, ``progPairS, ``progNot] do
    expect n .nil
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``progLet, ``progOpt, ``compF, ``progEta, ``progQuot, ``progRec, ``progTree, ``progTail, ``progDec,
      ``progSubV] do
    expect n .nil
  -- casts, and the elimination of `False`
  for n in [``progSnds, ``progCast, ``progPred] do expect n .nil
run_cmd Lean.Elab.Command.liftCoreM do
  refuses ``progNot ``notB fun _ => .lambda .anon (.bvar 0)
  refuses ``progNot ``notB fun _ => .box
  refuses ``progRec ``recA fun _ => .lambda .anon (.bvar 0)
  refuses ``progSwap ``swapP fun
    | .lambda a (.lambda b (.lambda c (.app (.app f x) y))) => .lambda a (.lambda b (.lambda c (.app (.app f y) x)))
    | _ => .box
  refuses ``progQuot ``progQuot fun | .app f _ => f | _ => .box
/-- Change the emitted cast below the outer abstractions. -/
def inCast (f : LBTerm → LBTerm) : LBTerm → LBTerm
  | .lambda n b => .lambda n (inCast f b)
  | t => f t
run_cmd Lean.Elab.Command.liftCoreM do
  -- the cast returns the index, or the proof, or is erased; its minor premise is another variable
  for i in 0 :: 1 :: 2 :: .nil do
    refuses ``progSnds ``Eq.ndrec (inCast fun
      | .letIn n m (.app (.app (.fix (⟨a, .lambda x (.lambda y _), r⟩ :: .nil) 0) j) p) =>
        .letIn n m (.app (.app (.fix (⟨a, .lambda x (.lambda y (.bvar i)), r⟩ :: .nil) 0) j) p)
      | _ => .box)
  refuses ``progSnds ``Eq.ndrec (inCast fun _ => .box)
  refuses ``progSnds ``Eq.ndrec (inCast fun | .letIn n _ b => .letIn n (.bvar 1) b | _ => .box)
  -- `False.elim` may be any closed term, but no open one
  refuses ``progSnds ``False.elim fun _ => .lambda .anon (.lambda .anon (.bvar 2))
  -- outside the walk: the recursor of a proposition with a constructor
  expect ``progTrue (``trueR :: .nil)

end GenWalkTest
