import Hydropus.Command

/-!
# Test: programs with numbers of `2^63` or more

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Big.lean`. Every definition of type `Nat` in the
namespace `Big` is compiled with the default options and run. The output must be Lean's value of the definition, and at the end of the run each
block of memory must be free, but for the two of a large result.
-/

namespace Big

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fibA : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => fibA n b (a + b)

def sum : List Nat → Nat
  | [] => 0
  | x :: l => x + sum l

def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

/-! ## Single operations -/

def pow100 : Nat := 2 ^ 100
def fact200 : Nat := fact 200
def fib1000 : Nat := fibA 1000 0 1
def powers : Nat := 3 ^ 200 + 7 ^ 90 + 1 ^ (2 ^ 80) + 0 ^ (2 ^ 80) + (2 ^ 80) ^ 0 + (2 ^ 80) ^ 1
def divisions : Nat := 10 ^ 60 / 7 + 10 ^ 60 / (10 ^ 25 + 3) + 5 / (10 ^ 25) + 10 ^ 25 / 0 + (2 ^ 128 - 1) / (2 ^ 64 - 1) + 2 ^ 128 / 2 ^ 64
def remainders : Nat := 10 ^ 60 % 7 + 10 ^ 60 % (10 ^ 25 + 3) + 5 % (10 ^ 25) + 10 ^ 25 % 0 + (2 ^ 192 - 1) % (2 ^ 64 + 1)
/-- A division whose first guess of a digit is too large. -/
def division2 : Nat := (2 ^ 191 + 2 ^ 64 - 1) / (2 ^ 127 + 2 ^ 64 - 1) + ((2 ^ 64 - 2) * 2 ^ 128 + 5) / ((2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1))
def gcds : Nat := Nat.gcd (fact 40) (3 ^ 50) + Nat.gcd (2 ^ 100) 0 + Nat.gcd 0 (2 ^ 100) + Nat.gcd (fibA 200 0 1) (fibA 150 0 1)
def bits : Nat := ((2 ^ 200 - 1) &&& 3 ^ 100) + (5 ^ 90 ||| 7) + (5 ^ 90 ^^^ 7 ^ 60) + (5 ^ 90 ^^^ 5 ^ 90) + (12 &&& 2 ^ 90)
def shifts : Nat := (3 ^ 100 <<< 77) >>> 130 + 3 <<< 64 + 3 ^ 100 >>> 64 + 3 ^ 100 >>> 500 + (1 <<< 62) + (1 <<< 63) + 0 <<< 1000
def logs : Nat := Nat.log2 (2 ^ 100) + Nat.log2 (2 ^ 100 - 1) + Nat.log2 (2 ^ 63) + Nat.log2 0

/-! ## Across `2^63` -/

def up : Nat := (2 ^ 63 - 1) + 1
def upMul : Nat := 2 ^ 32 * 2 ^ 31 + 3037000500 * 3037000500
def down : Nat := (2 ^ 63 + 7) - 2 ^ 62
def downDiv : Nat := 2 ^ 64 / 4 + 2 ^ 70 % 1000003
def downTo0 : Nat := (2 ^ 90 - 2 ^ 90) + (5 - 2 ^ 90)
def edge : Nat := (2 ^ 63 - 1 + 0) + (2 ^ 64 - 1) + (2 ^ 64 - 1 + 1) + (2 ^ 63 - 1) * 1

/-- There and back again, in a loop. -/
def zigzag : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => zigzag n (if x < 2 ^ 63 then x * x + 3 else x / 2 ^ 40 + 1)
def zigzags : Nat := zigzag 1000 12345

def compares : Nat :=
  let a := 2 ^ 70
  let b := 2 ^ 70 + 1
  (if a < b then 1 else 0) + (if b < a then 2 else 0) + (if a ≤ a then 4 else 0) + (if a = b then 8 else 0) + (if a == a then 16 else 0) +
    (if a < 5 then 32 else 0) + (if 5 < a then 64 else 0) + (if 2 ^ 63 = 2 ^ 63 - 1 + 1 then 128 else 0)

/-! ## In data -/

def inClosure (k : Nat) (l : List Nat) : List Nat := l.map (fun x => x * k + k)
def closures : Nat := sum (inClosure (2 ^ 80 + 1) (upto 20))
/-- The closure is used twice, and the number that it holds has two references. -/
def shared : Nat :=
  let k := 3 ^ 50
  let f := fun x => x + k
  f (f 1) + k + sum ((upto 5).map f)
/-- The cells of the list are used again, with large numbers in place of small ones and back. -/
def reused : Nat := sum (((upto 50).map (· * 2 ^ 70)).map (· / 2 ^ 69))
/-- `a % b` returns its argument `a`, with one more reference. -/
def modSame : Nat :=
  let a := 7 ^ 40
  let b := 7 ^ 41
  a % b + a + (a % b) * 2

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def Tree.insert (x : Nat) : Tree → Tree
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)
def Tree.toSum : Tree → Nat
  | .leaf => 1
  | .node l v r => l.toSum * 3 + v + r.toSum * 5
/-- Large numbers as keys of a tree. -/
def tree : Nat := (((upto 40).map fun i => (i * 2654435761) % 101 * 2 ^ 64 + i).foldl (fun t x => t.insert x) Tree.leaf).toSum

/-! ## `UInt64`, through its definition in Lean -/

def words : Nat := (UInt64.ofNat (2 ^ 64 - 3) * 5 + 17).toNat + (UInt64.ofNat 3 - UInt64.ofNat 5).toNat
def mix : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => mix n (x * 6364136223846793005 + 1442695040888963407)
def random64 : Nat := (mix 100 42).toNat

/-! ## All operations on numbers of many sizes -/

def p521 : Nat := 2 ^ 521 - 1

/-- One round: `x` and `y` are cut to sizes that depend on `n`, and each operation goes into the sum `s`. -/
def round (n x y s : Nat) : Nat :=
  let a := x % 2 ^ (n * 37 % 700)
  let b := y % 2 ^ (n * 101 % 640)
  let s := s * 31 + (a + b)
  let s := s * 31 + (a - b) + (b - a)
  let s := s * 31 + a * b
  let s := s * 31 + a / b
  let s := s * 31 + a % b
  let s := s * 31 + (a * b + a % b) / b
  let s := s * 31 + Nat.gcd a b
  let s := s * 31 + (a &&& b)
  let s := s * 31 + (a ||| b)
  let s := s * 31 + (a ^^^ b)
  let s := s * 31 + a <<< (n % 200)
  let s := s * 31 + a >>> (n % 200)
  let s := s * 31 + Nat.log2 a + (if a < b then 1 else 0) + (if a = b then 2 else 0) + (if b ≤ a then 4 else 0)
  let s := s * 31 + (a % 1024) ^ (n % 9)
  s % p521

def rounds : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, s => s
  | n + 1, x, y, s => rounds n ((x * x + 12345) % (2 ^ 701 - 1)) ((y * 5 ^ 200 + x) % (2 ^ 645 - 9)) (round (n + 1) x y s)
def stress : Nat := rounds 3000 (3 ^ 300) (7 ^ 200) 1

/-- 3 ^ 20000: numbers of 500 words, squared and printed. -/
def long : Nat := 3 ^ 20000

end Big

/-! ## The test -/

open Lean Elab Command Hydropus

/-- Lean's value of a constant, by the interpreter. -/
unsafe def valueUnsafe (n : Name) : CoreM Nat := evalConstCheck Nat ``Nat n
@[implemented_by valueUnsafe] opaque value (n : Name) : CoreM Nat

/-- The numbers in a text. -/
def numbersIn (s : String) : List Nat := (s.split (!·.isDigit)).toList.filterMap (·.toString.toNat?)

/-- What is wrong with a run, or nothing. `out` and `err` are the outputs with `HYDROPUS_STATS=1`. -/
def fault (v : Nat) (code : UInt32) (out err : String) : Option String :=
  if code != 0 then some s!"exit code {code}: {err}" else
  if out.trimAscii.toString != toString v then some s!"the output is {(out.take 200).toString} and not {((toString v).take 200).toString}" else
  match (err.splitOn "\n").map numbersIn with
  | (a :: f :: _) :: (na :: nf :: _) :: _ =>
    if a != f then some s!"{a} objects allocated and {f} freed"
    else if na != nf + (if v < 2 ^ 63 then 0 else 2) then some s!"{na} blocks for numbers allocated and {nf} freed"
    else none
  | _ => some s!"no counts: {err}"

/-- Compiles and runs the definitions of a namespace, or those in `only`. -/
def checkAll (ns : Name) (c : Config) (only : List Name := []) : CommandElabM Unit := do
  let env ← getEnv
  let names := env.constants.map₂.toList.filterMap fun (n, ci) =>
    if n.getPrefix == ns && !n.isInternal && ci.type == mkConst ``Nat && (only.isEmpty || only.contains n) then some n else none
  let b ← backend
  IO.FS.withTempDir fun dir => do
    let mut good : Nat := 0
    for n in names do
      let exe := (dir / "prog").toString
      let a ← liftCoreM <| b c (.term (mkConst n)) (.exe exe)
      if let some (m, _) := a.error? then logError m!"{n}: {m}"; continue
      if let some w := a.warnings.find? fun w => (w.splitOn "numbers of 2^63").length > 1 then logError m!"{n}: {w}"
      let o ← IO.Process.output { cmd := exe, env := #[("HYDROPUS_STATS", some "1")] }
      match fault (← liftCoreM (value n)) o.exitCode o.stdout o.stderr with
      | some m => logError m!"{n}: {m}"
      | none => good := good + 1
    logInfo m!"{good} of {names.length} programs are right"

run_cmd checkAll `Big {}

-- the option `kernels`, with kernels of another kind
run_cmd checkAll `Big { kernels := some "../../tests/usage/kernels.c" } [``Big.stress, ``Big.long, ``Big.edge]
