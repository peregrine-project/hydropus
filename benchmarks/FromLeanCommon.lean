import FromLeanCommon.binarytrees
import FromLeanCommon.const_fold
import FromLeanCommon.deriv
import FromLeanCommon.qsort
import FromLeanCommon.qsort_single
import FromLeanCommon.qsort_fin
import FromLeanCommon.rbmap_beans
import FromLeanCommon.rbmap_std
import FromLeanCommon.rbmap_mono
import FromLeanCommon.rbmap_raw
import FromLeanCommon.unionfind
import FromLeanCommon.unionfind_noinline

/-
Test programs to be used with the "runonce" or "repeat" runners.
Since they don't depend on the argument Lean's closed term extraction must be deactivated to avoid adding startup overhead to everything.
Not really interesting for benchmarking I think.
-/
set_option compiler.extract_closed false in
def unit (_: Unit): Unit := .unit

set_option compiler.extract_closed false in
def demo0 (_: Unit): List Unit := [.unit, .unit, .unit]

set_option compiler.extract_closed false in
def demo1 (_: Unit): List Bool := List.replicate 5000 true |>.append <| List.replicate 3000 false

set_option compiler.extract_closed false in
def demo1_tc (_: Unit): List Bool := List.replicate 5000 true ++ List.replicate 3000 false

def repeat2 (x y: α) (n: Nat): List α :=
  match n with
  | 0 => []
  | n+1 => x :: y :: repeat2 x y n

set_option compiler.extract_closed false in
def demo2 (_: Unit) := List.map not (repeat2 true false 100)

set_option compiler.extract_closed false in
def demo3 (_: Unit) := and

set_option compiler.extract_closed false in
def cube (_: Unit) := 300^3

/-
Programs to be compiled with the "natio" runner, more interesting to benchmark.
-/

-- List.sum has a bug which causes the csimp List.foldr -> List.foldrTR not to apply, which leads to stack overflows.
-- https://github.com/leanprover/lean4/issues/7750
def list_sum_foldl n := List.replicate n 1 |>.foldl Nat.add 0

def list_sum_foldr n := List.replicate n 1 |>.foldr Nat.add 0

def list_sum_rev n := List.replicate n 1 |>.foldl Nat.add 0

def shared_list_sum_foldl n :=
  let l := List.replicate n 1
  let res := l.foldl Nat.add 0
  res + l[0]!

def shared_list_sum_foldr n :=
  let l := List.replicate n 1
  let res := l.foldr Nat.add 0
  res + l[0]!

def shared_list_sum_rev n :=
  let l := List.replicate n 1
  let res := l.reverse.foldl Nat.add 0
  res + l[0]!

def triangle_foldl (n: Nat) := List.range n |>.foldl Nat.add 0

def triangle_rec: Nat -> Nat
  | 0 => 0
  | n+1 => triangle_rec n + n

def triangle_acc_loop (acc: Nat): Nat -> Nat
  | 0 => acc
  | n+1 => triangle_acc_loop (n + acc) n

def triangle_acc := triangle_acc_loop 0

def iflazy (n: Nat): Nat := if n = 0 then 42 else iflazy (n-1)

mutual
def even: Nat -> Nat
  | 0 => 1
  | n+1 => odd n
def odd: Nat -> Nat
  | 0 => 0
  | n+1 => even n
end

-- Test whether Int.casesOn is implemented correctly (not for use as a benchmark).
-- add the line "intcases:natio" to TESTS to build.
/-
def intcases (n: Nat): Nat :=
  let i := Int.ofNat n
  match i - 10 with
  | .ofNat n => n
  | .negSucc n => n
-/

/-
BENCH3: the `repeat` programs `cube` and `demo2` as `natio` programs, so that every route (whose
executables take no input) computes the same `Nat`: `n` calls of the program, through a
`noinline`, `never_extract` wrapper as in the `repeat` runner, summing a measure of each result.
-/
@[noinline, never_extract] def cube_once (u : Unit) : Nat := cube u
@[noinline, never_extract] def demo2_once (u : Unit) : Nat := (demo2 u).length

set_option compiler.extract_closed false in
def cube_rep_loop (acc : Nat) : Nat → Nat
  | 0 => acc
  | n+1 => cube_rep_loop (acc + cube_once ()) n
def cube_rep (n : Nat) : Nat := cube_rep_loop 0 n

set_option compiler.extract_closed false in
def demo2_rep_loop (acc : Nat) : Nat → Nat
  | 0 => acc
  | n+1 => demo2_rep_loop (acc + demo2_once ()) n
def demo2_rep (n : Nat) : Nat := demo2_rep_loop 0 n

/-!
BENCH4: a check of the builtins that `realize := .prim63` defines (`LeanToLambdaBox/Prim63.lean`):
every `Nat`, `Int` and `Array` operation of the definitions on values derived from the input, folded
into a checksum. Not a benchmark: it is compared with `lean` on each route.
-/
@[noinline] def p63_nat (a b : Nat) : Nat :=
  let b' := b + 1
  ([a + b, a - b, b - a, a * b, a / b', a % b', a / 0, a % 0, a ^ (b % 4), Nat.gcd a b, Nat.log2 (a + 1),
   a &&& b, a ||| b, a ^^^ b, a <<< (b % 7), a >>> (b % 9), a - 1, Nat.pred a,
   if a == b then 1 else 0, if a ≤ b then 1 else 0, if a < b then 1 else 0,
   if decide (a = b) then 1 else 0] : List Nat).foldl (fun s x => (s * 31 + x) % 1000000007) 0

@[noinline] def p63_int (a b : Int) : Int :=
  let b' : Int := if b == 0 then 3 else b
  let l : List Int := [a + b, a - b, a * b, -a, a / b', a % b', a / 0, a % 0, Int.tdiv a b', Int.tmod a b',
   Int.ediv a b', Int.emod a b', (Int.natAbs a : Int), (Int.toNat a : Int),
   if a = b then 1 else 0, if a < b then 1 else 0, if a ≤ b then 1 else 0]
  l.foldl (fun s x => (s * 31 + x) % 1000000007) 0

@[noinline] def p63_arr (n : Nat) : Nat :=
  let a := (List.range (n % 50 + 3)).toArray
  let a := a.push n
  let a := a.set! 1 (n * 3)
  let a := a.set! 1000 7
  let a := if h : 2 < a.size then a.swap 0 2 (by omega) h else a
  let r := Array.replicate 5 n
  let s := a.foldl (· + ·) 0
  s + a.size * 7 + a[2]! + a.getD 1 0 + a[5000]! + r.size + r[4]! + a.toList.length + (a.toList.getD 1 0)

def prim63_check (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    let a := (i * 7919 + 13) % 100003
    let b := (i * 104729 + 5) % 997
    s := (s + p63_nat a b + (p63_int (a - 50000 : Int) (b - 500 : Int)).toNat + p63_arr i) % 1000000007
  return s
