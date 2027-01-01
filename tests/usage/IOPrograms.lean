import Hydropus.IO.Tree

/-!
# Programs with input and output, for `IOTest.lean`

The trees of `proof/Hydropus/IO/TestTree.lean` and the functions of `TestFun.lean`, written as `Prog Nat` and `Nat → Nat`, and some more. The file
imports only `Hydropus.IO.Tree`, so the shell tool reads it too:

```
hydropus exe tests/usage/IOPrograms.lean --entry prog --io program -o prog
```
-/

open Hydropus.IO

namespace IOPrograms

/-! ## Programs -/

open MonadNatIO in
/-- `prog` of the template `FreeIO.lean`, word for word. -/
def prog {m : Type → Type} [Monad m] [MonadNatIO m] : m Nat := do
  let x ← getNat
  putNat x
  putNat (x + 1)
  return x + x

/-- The same `prog` runs in Lean's `IO`: a number on each line. -/
instance : MonadNatIO _root_.IO where
  putNat n := IO.println (toString n)
  getNat := return (← (← IO.getStdin).getLine).trimAscii.toString.toNat!

/-- `errTree` of `TestTree.lean`: an error is the response 0, and `n + 1` is the number `n`. -/
def errProg : Prog Nat := do
  let r ← Prog.call 1 0
  match r with
  | n + 1 => return n
  | 0 => do
    let r ← Prog.call 1 1
    match r with
    | n + 1 => return n
    | 0 => return 99

/-- As many operations as the input says (`loopTree` of `TestLoop.lean`). -/
def down : Nat → Prog Unit
  | 0 => pure ()
  | n + 1 => do MonadNatIO.putNat n; down n

def loop : Prog Nat := do
  let n ← MonadNatIO.getNat
  down n
  return n

/-- A loop over as many responses as the first one says (`foldRead`): a sum modulo a prime. -/
def checksum : Prog Nat := do
  let n ← MonadNatIO.getNat
  let s ← foldRead 1 (fun s w => (s * 31 + w) % 65521) n 0
  MonadNatIO.putNat s
  return n

/-- The sum of the numbers up to the end of the input, by the operation 2. At most `fuel` numbers. -/
def sumFrom : Nat → Nat → Prog Nat
  | 0, s => pure s
  | fuel + 1, s => do
    let r ← Prog.call 2 0
    match r with
    | 0 => return s
    | n + 1 => sumFrom fuel (s + n)

def sumEnd : Prog Nat := sumFrom 1000 0

/-- An operation that the driver does not know. -/
def unknown : Prog Nat := do
  MonadNatIO.putNat 1
  Prog.call 7 0

/-! ## Functions -/

def fTwo (x : Nat) : Nat := x + 2
def fConst (_ : Nat) : Nat := 7
def fSucc : Nat → Nat := Nat.succ
def fPart : Nat → Nat := Nat.add 5
def fIter (x : Nat) : Nat := Nat.rec 1 (fun _ s => (s * 3) % 1000003) x
def fBranch (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1
def fPair : Nat → Nat := let p := (fun x => x * x, 4); fun x => p.1 x + p.2
/-- A result of 2^63 or more. -/
def fPow (x : Nat) : Nat := 3 ^ x

end IOPrograms
