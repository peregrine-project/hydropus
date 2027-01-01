import NaturalModel.Er.Gen.Run
import NaturalModel.Er.Gen.ExampleSrc

/-!
# Tests of `patterns` on real definitions

The build fails if a result changes. `fits`: the declared bodies fit every pattern that the program reaches.
`differs`: a structure literal with a field in `Sort u`; at the level `0` the field is a proof and is erased,
and the declared body keeps it.
-/

set_option autoImplicit false

universe u v

namespace NaturalModel.E4.Gen.RunTest

open Lean Erasure

def appL {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appL xs ys)
def progApp : List Nat := appL (1 :: 2 :: .nil) (3 :: .nil)
def swapP {α : Type u} {β : Type v} (p : α × β) : β × α := (p.2, p.1)
def progSwap : Bool × Nat := swapP (3, true)
def half (n : Nat) : Nat := if h : n ≤ 1 then 0 else 1 + half (n - 2)
termination_by n
decreasing_by omega
def progHalf : Nat := half 5
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def Vec.map {α β : Type} (f : α → β) : {n : Nat} → Vec α n → Vec β n
  | _, .nil => .nil
  | _, .cons a v => .cons (f a) (v.map f)
def progVec : Vec Nat 1 := (Vec.cons 1 Vec.nil).map (· + 1)
/-- The type of the second vector depends on the index of the first. The eraser leaves the second vector outside
the `case`: `(case v of … λ w …) w`, with casts by `ndrec` in the branches. -/
def Vec.zip {α β γ : Type} (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | _, .nil, _ => .nil
  | _, .cons a v, .cons b w => .cons (f a b) (v.zip f w)
def progZip : Vec Nat 1 := (Vec.cons 1 Vec.nil).zip (· + ·) (Vec.cons 2 Vec.nil)
/-- The same without recursion. -/
def Vec.snds {β : Type} (d : β) : {n : Nat} → Vec Nat n → Vec β n → β
  | _, .nil, _ => d
  | _, .cons _ _, .cons b _ => b
def progSnds : Nat := (Vec.cons 1 Vec.nil).snds 0 (Vec.cons 2 Vec.nil)
def progState :Nat × Nat := (do let x ← get; set (x + 1); return x : StateM Nat Nat).run 3
def pairS {α : Sort u} (a : α) : PProd α Nat := ⟨a, 3⟩
def progPairS : Nat := (pairS trivial).2

/-- The result of `patterns`, as a word. -/
def result (n : Name) (structural : Config.Structural) : CoreM String := do
  let view := EnvView.ofEnvironment (← getEnv)
  let cfg : ErasureConfig := { nat := .peano, extern := .preferLogical, structural }
  let e : Expr := .const n List.nil
  match collectDeps view cfg e with
  | .error _ => return "outside"
  | .ok decls =>
    match erasePure view cfg decls e with
    | .ok (.untyped lenv (some tb), _) =>
      match patterns view cfg decls e lenv tb with
      | .ok _ => return "fits"
      | .error (.stuck _ _) => return "stuck"
      | .error (.differs _) => return "differs"
      | .error .fuel => return "fuel"
    | _ => return "error"

/-- Fail unless the results under `.unsafeRec` and `.kernel` are the expected ones. -/
def expect (n : Name) (r k : String) : CoreM Unit := do
  let r' ← result n .unsafeRec
  let k' ← result n .kernel
  unless r' == r && k' == k do throwError "{n}: {r'}, {k'}; expected {r}, {k}"

run_cmd Lean.Elab.Command.liftCoreM do
  expect ``NaturalModel.E4.Gen.Ex.prog "fits" "fits"
  expect ``progApp "fits" "fits"
  expect ``progSwap "fits" "fits"
  expect ``progHalf "fits" "outside"
  -- the shipped run itself stops under `.kernel`: `invalid projection` in the body by `brecOn`
  expect ``progVec "fits" "error"
  expect ``progZip "fits" "error"
  expect ``progSnds "fits" "fits"
  expect ``progState "fits" "fits"
  expect ``progPairS "differs" "differs"

end NaturalModel.E4.Gen.RunTest
