import Hydropus.Command

/-!
# Test: a match with a wildcard is a case distinction, not a recursion

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Sparse.lean`.

Lean compiles a match with a wildcard to `f._sparseCasesOn_i`, which it defines by the recursor `T.rec` with minor premises that do not use their
induction hypotheses. Every definition of type `Nat` in the namespace `Sparse` has such a match, or another use of a recursor without its
induction hypotheses, on a large value. It is compiled with the default options and run with a stack of 1 MB. The output must be Lean's value.
`SparseShape.lean` counts the fixpoints in the λ□ term: a value that is right does not show that the recursion is gone.
-/

namespace Sparse

/-! ## Numbers -/

def isThree : Nat → Nat
  | 3 => 1
  | _ => 0
/-- A recursion over the number would take `2 ^ 62` steps. -/
def natBig : Nat := isThree (2 ^ 62) + isThree 3

def small : Nat → Nat
  | 0 => 10
  | 1 => 11
  | 5 => 15
  | n + 6 => n
  | _ => 7
def natNested : Nat := small (2 ^ 62 - 1) + small 0 + small 1 + small 5 + small 4

def pairs : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 2
  | 7, 7 => 3
  | _, _ => 4
def natPairs : Nat := pairs 0 (2 ^ 61) * 1000 + pairs (2 ^ 61) 0 * 100 + pairs 7 7 * 10 + pairs (2 ^ 61) (2 ^ 61)

/-- The match is run many times. -/
def countThrees : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countThrees n (acc + isThree (n % 1000))
def natLoop : Nat := countThrees 100000 0

/-! ## Lists -/

def upto (n : Nat) : List Nat := go n .nil
where go : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => go n (n :: l)

def two : List Nat → Nat
  | [_, b] => b
  | _ => 5
def listBig : Nat := two (upto 1000000) + two [1, 2] * 10

def firsts : List Nat → List Nat → Nat
  | a :: _, b :: _ => a + b
  | _, _ => 9
def listPairs : Nat := firsts (upto 1000000) (upto 1000000) + firsts (upto 1000000) .nil * 10

/-! ## Trees -/

inductive Tree where
  | leaf
  | red (l : Tree) (v : Nat) (r : Tree)
  | black (l : Tree) (v : Nat) (r : Tree)

/-- A tree of depth `n` that leans to the left. -/
def spine : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => spine n (.black t n .leaf)

/-- Three matches with wildcards, one in another. -/
def shape : Tree → Nat
  | .black (.red _ x _) y _ => x + y
  | .black _ y (.red _ x _) => x * y
  | .red _ x _ => x
  | _ => 6
def treeBig : Nat := shape (spine 1000000 .leaf) + shape (.red (spine 1000000 .leaf) 30 .leaf)

/-! ## A family with indices -/

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (a : Nat) (v : Vec n) : Vec (n + 1)
  | twice {n : Nat} (a : Nat) (v : Vec n) : Vec (n + 2)

def vec : (n : Nat) → Vec n
  | 0 => .nil
  | n + 1 => .cons n (vec n)

def Vec.top {n : Nat} : Vec n → Nat
  | .cons a _ => a
  | _ => 0
def indexed : Nat := (vec 2000).top

/-! ## Mutual types -/

mutual
inductive Even where
  | zero
  | succ (o : Odd)
inductive Odd where
  | succ (e : Even)
  | skip (e : Even)
end

mutual
def even : Nat → Even
  | 0 => .zero
  | n + 1 => .succ (odd n)
def odd : Nat → Odd
  | 0 => .succ .zero
  | n + 1 => .succ (even n)
end

def Odd.tag : Odd → Nat
  | .skip _ => 1
  | _ => 2
def mutualTypes : Nat := (odd 2001).tag + (Odd.skip .zero).tag * 10

/-! ## A recursor without its induction hypotheses, by hand -/

noncomputable section

def headD (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 8 (fun a _ _ => a) l
def byRec : Nat := headD (upto 1000000) + headD [] * 10

def pred (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun p _ => p) n
def natByRec : Nat := pred (2 ^ 62)

/-- The induction hypothesis is used: this stays a recursion. -/
def lengthByRec (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) l
def recursion : Nat := lengthByRec (upto 100)

/-- The induction hypothesis is used in one of the two cases. -/
def untilFive (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => if a = 5 then 0 else ih + 1) l
def recursion2 : Nat := untilFive (upto 100)

end

/-- The values of the definitions that Lean does not compile. -/
def values : List (Lean.Name × Nat) := [(``byRec, 80), (``natByRec, 2 ^ 62 - 1), (``recursion, 100), (``recursion2, 5)]

example : headD [4, 5] = 4 ∧ headD [] = 8 ∧ pred 9 = 8 ∧ lengthByRec [1, 2] = 2 ∧ untilFive [0, 1, 5, 7] = 2 := by decide

end Sparse

/-! ## The test -/

open Lean Elab Command Hydropus

/-- Lean's value of a constant, by the interpreter. -/
unsafe def valueUnsafe (n : Name) : CoreM Nat := evalConstCheck Nat ``Nat n
@[implemented_by valueUnsafe] opaque value (n : Name) : CoreM Nat

/-- Compiles and runs the definitions of a namespace of type `Nat`, with a stack of 1 MB. -/
def checkAll (ns : Name) (c : Config) : CommandElabM Unit := do
  let names := (← getEnv).constants.map₂.toList.filterMap fun (n, ci) =>
    if n.getPrefix == ns && !n.isInternal && ci.type == mkConst ``Nat then some n else none
  let b ← backend
  IO.FS.withTempDir fun dir => do
    let mut good : Nat := 0
    let mut lines : Array String := #[]
    for n in names do
      let exe := (dir / "prog").toString
      let a ← liftCoreM <| b c (.term (mkConst n)) (.exe exe)
      if let some (m, _) := a.error? then lines := lines.push s!"{n}: {m}"; continue
      let t ← IO.monoMsNow
      let o ← IO.Process.output { cmd := "sh", args := #["-c", "ulimit -s 1024; exec timeout 10 \"$0\"", exe] }
      let t := (← IO.monoMsNow) - t
      let v ← match Sparse.values.lookup n with
        | some v => pure v
        | none => liftCoreM (value n)
      if o.exitCode != 0 then lines := lines.push s!"{n}: WRONG, exit code {o.exitCode} after {t} ms"
      else if o.stdout.trimAscii.toString != toString v then lines := lines.push s!"{n}: WRONG, the output is {o.stdout} and not {v}"
      else
        good := good + 1
        lines := lines.push s!"{n}: {v}, {t} ms"
    let m := s!"{good} of {names.length} programs are right. " ++ "; ".intercalate lines.toList
    if good = names.length then logInfo m else logError m

run_cmd checkAll `Sparse {}
