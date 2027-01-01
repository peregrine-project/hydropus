import Hydropus.FeaturesClass

/-!
# Well-founded recursion in the class: accepted programs, and changed measures that are refused

* The walk (`acceptProgM`) accepts five functions by well-founded recursion: a call under a hypothesis, a lexicographic order, a sum of lengths, an
  argument that is swapped, and a counter that grows.
* If a declaration of the measure is changed, the walk refuses. The changed declarations are not typed in general, so the class refuses them
  also when it builds the environment; here only the walk is asked.
* A call that is smaller only by membership in a list is accepted if the source uses `attach`, and refused if not.
* The whole class accepts `pGc`, with the other premises of `compile_correct_total_box`.
-/

set_option autoImplicit false

namespace Hydropus.AccTest

open Lean Meta Elab Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenMachTest Hydropus.FeaturesClass

def halves (n : Nat) : Nat := if h : n = 0 then 0 else halves (n / 2) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Nat.le_refl 2)
def pHalves : Nat := halves 100

def ack : Nat → Nat → Nat
  | 0, m => m + 1
  | n + 1, 0 => ack n 1
  | n + 1, m + 1 => ack n (ack (n + 1) m)
termination_by n m => (n, m)
def pAck : Nat := ack 2 3

def merge (p : Nat) (xs ys : List Nat) : List Nat := match xs, ys with
  | .nil, ys => ys
  | xs, .nil => xs
  | x :: xs, y :: ys => if x ≤ p + y then x :: merge p xs (y :: ys) else y :: merge p (x :: xs) ys
termination_by xs.length + ys.length
def pMerge : Nat := (merge 0 (1 :: 4 :: .nil) (2 :: 3 :: .nil)).foldr (fun x y => x + 2 * y) 0

def gc (m n : Nat) : Nat := if h : m = 0 then n else gc (n % m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
def pGc : Nat := gc 12 18

def lk {α : Type} (a : α) (as : List α) (n i : Nat) : List α := if i < n then lk a (a :: as) n (i + 1) else as
termination_by n - i
def pLk : Nat := (lk 3 (1 :: 2 :: .nil) 4 0).foldr (fun x y => x + 2 * y) 0

/-- Whether the walk accepts the program `p` with the declarations changed by `ch`. -/
def walkOf (p : Name) (ch : ConstantInfo → ConstantInfo := id) : TermElabM Bool := do
  let (u, v, note) ← classData (.const p .nil)
  unless note.isEmpty do throwError "{p}: {note}"
  let P := (classP v (classNames v u.src.cfg u.src.e)).map ch
  return match acceptProgM (youngIn P) P u.src.view u.src.cfg u.src.e with
    | .ok _ => true
    | .error _ => false

/-- The type of the theorem `n` changed by `f`. -/
def newType (n : Name) (f : Lean.Expr → Lean.Expr) : ConstantInfo → ConstantInfo
  | .thmInfo t => if t.name == n then .thmInfo { t with type := f t.type } else .thmInfo t
  | ci => ci

/-- The conclusion changed by `f`. -/
def under (f : Lean.Expr → Lean.Expr) : Lean.Expr → Lean.Expr
  | .forallE x A b i => .forallE x A (under f b) i
  | e => f e

run_cmd Command.liftTermElabM do
  for p in [``pHalves, ``pAck, ``pMerge, ``pGc, ``pLk] do
    unless ← walkOf p do throwError "{p}: refused"

run_cmd Command.liftTermElabM do
  let dec := WfGen.nDec ``gc 0
  let ind := WfGen.nInd ``gc
  let swap : Lean.Expr → Lean.Expr := fun
    | .app (.app r x) y => .app (.app r y) x
    | e => e
  let changes : List (String × (ConstantInfo → ConstantInfo)) :=
    [("no change of the decrease", newType dec id),
     ("the decrease in the other direction", newType dec (under swap)),
     ("a decrease that says nothing", newType dec fun _ => .const ``True .nil),
     ("a decrease of the call to itself", newType dec (under fun | .app (.app r _) y => .app (.app r y) y | e => e)),
     ("another relation in the decrease", newType dec (·.replace fun
        | .const c us => if c == WfGen.nRel ``gc then some (.const (WfGen.nArg ``gc) us) else none | _ => none)),
     ("no induction", newType ind fun _ => .const ``True .nil),
     ("another relation in the induction", newType ind (·.replace fun
        | .const c us => if c == WfGen.nRel ``gc then some (.const (WfGen.nArg ``gc) us) else none | _ => none)),
     ("another measure in the induction", newType ind (·.replace fun
        | .const c us => if c == WfGen.nArg ``gc then some (.const (WfGen.nRel ``gc) us) else none | _ => none)),
     ("an equation with another call", newType (WfGen.nEq ``gc) (·.replace fun
        | .app (.app (.const c us) x) _ => if c == ``gc && !x.isBVar then some (.app (.app (.const c us) x) x) else none | _ => none))]
  let mut first := true
  for (s, ch) in changes do
    unless (← walkOf ``pGc ch) == first do throwError "{s}: {if first then "refused" else "accepted"}"
    first := false

/-- A call that is smaller since `x` is in the list: the fact is in scope through `attach`. `List.map` is replaced (`@[csimp]`), so the command
compiles the copy `ga._repl`. -/
def ga (xs : List Nat) : Nat := (xs.attach.map fun ⟨x, _⟩ => ga (xs.erase x)).foldr Nat.add 1
termination_by xs.length
decreasing_by
  rename_i h
  rw [List.length_erase_of_mem h]
  exact Nat.sub_lt (List.length_pos_of_mem h) Nat.one_pos
def pGa : Nat := ga (1 :: 2 :: .nil)

/-- The same without `attach`: the equation of `gm` does not have the fact. -/
def gm (xs : List Nat) : Nat := (xs.map fun x => gm (xs.erase x)).foldr Nat.add 1
termination_by xs.length
decreasing_by
  rename_i h
  rw [List.length_erase_of_mem h]
  exact Nat.sub_lt (List.length_pos_of_mem h) Nat.one_pos
def pGm : Nat := gm (1 :: 2 :: .nil)

run_cmd Command.liftTermElabM do
  unless ← walkOf ``pGa do throwError "ga: refused"
  if ← walkOf ``pGm then throwError "gm: accepted"

-- the whole class
run_cmd Command.liftTermElabM do
  let v ← survey false ``pGc
  unless v.box && v.rn do throwError "{v}"

end Hydropus.AccTest
