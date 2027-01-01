/-!
# One small program for each part of Lean

`FeaturesTable.lean` compiles each of them. The `#guard`s at the end are the values in Lean.
-/

namespace Features

/-! ## Data -/

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def Tree.size {α : Type} : Tree α → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

def parameters : Nat := (Tree.node (.node .leaf 1 .leaf) 2 .leaf).size

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

def Vec.sum : {n : Nat} → Vec Nat n → Nat
  | _, nil => 0
  | _, cons x xs => x + xs.sum

def indices : Nat := (Vec.cons 3 (.cons 4 .nil)).sum

structure Point where
  x : Nat
  y : Nat

def structures : Nat := let p : Point := { x := 3, y := 4 }; { p with x := 5 }.x + p.y

class Shape (α : Type) where
  area : α → Nat

instance : Shape Point := ⟨fun p => p.x * p.y⟩
instance {α : Type} [Shape α] : Shape (Option α) := ⟨fun o => match o with | some a => Shape.area a | none => 0⟩

def classes : Nat := Shape.area (some (Point.mk 3 4))

mutual
inductive EvenL where
  | nil : EvenL
  | cons : Nat → OddL → EvenL
inductive OddL where
  | cons : Nat → EvenL → OddL
end

def mutualTypes : Nat := match EvenL.cons 7 (.cons 8 .nil) with
  | .nil => 0
  | .cons n _ => n

inductive Rose where
  | node : Nat → List Rose → Rose

def nestedTypes : Nat := match Rose.node 7 [.node 8 []] with
  | .node n _ => n

/-! ## Functions -/

def add3 (a b c : Nat) : Nat := a + b + c
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def functions : Nat := twice (add3 1 2) 10

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

def mutualFunctions : Nat := if isEven 10 then 1 else 0

def halves (n : Nat) : Nat := if h : n = 0 then 0 else halves (n / 2) + 1
termination_by n
decreasing_by omega

def wellFounded : Nat := halves 100

partial def collatz (n : Nat) : Nat := if n ≤ 1 then 0 else collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) + 1
def partials : Nat := collatz 6

def acc : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => acc n (a + n)

def tailCalls : Nat := acc 1000000 0

/-! ## Pattern matching and proofs -/

def lits : Nat → Nat
  | 0 => 10
  | 2 => 20
  | 5 => 30
  | _ => 40

def literalPatterns : Nat := lits 5 + lits 3

def nestedPatterns : Nat := match [(1, some 2), (3, none)] with
  | (_, some b) :: (c, none) :: _ => b + c
  | _ => 0

def first (xs : List Nat) (h : xs ≠ []) : Nat := match xs, h with
  | x :: _, _ => x

def proofs : Nat := first [4, 5] (by simp)

def pos : { n : Nat // 0 < n } := ⟨7, by decide⟩
def subtypes : Nat := pos.val

def propositions : Nat := if 1 < 2 ∧ ¬ 3 = 4 then 1 else 0

/-! ## Numbers -/

def arithmetic : Nat := 17 / 5 + 17 % 5 + (7 - 9) + 2 * 3
def bigNumbers : Nat := (2 ^ 100 + 1) / 3
def gcdLog : Nat := Nat.gcd 12 18 + Nat.log2 1000
def ints : Nat := ((3 : Int) - 5).natAbs
def fins : Nat := ((5 : Fin 7) + 4).val
def words : Nat := ((200 : UInt8) + 100).toNat
def words64 : Nat := ((2 : UInt64) - 3).toNat
def bitVecs : Nat := (5#8 + 255#8).toNat

/-! Operations for which the run-time system has no function; the arguments are not known to the compiler. -/

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

def shifts : Nat := sumTo (fun i => 1000 >>> i) 5
def bits : Nat := sumTo (fun i => (i &&& 5) + (i ||| 5) + (i ^^^ 5)) 5
def gcds : Nat := sumTo (fun i => Nat.gcd i 12 + Nat.log2 i) 5
def halfOf : Nat := sumTo (fun i => i / 2) 5
def wordSum : Nat := sumTo (fun i => (UInt8.ofNat i * 100 + 7).toNat) 5

/-! ## The library -/

def listLibrary : Nat := ((List.range 10).map (· + 1)).foldl (· + ·) 0
def listFilter : Nat := ([1, 2, 3, 4].filter (· % 2 = 0)).length
def getD : Nat := [1, 2, 3].getD 1 0
def options : Nat := ((some 3).map (· + 1)).getD 0
def monads : Nat := Id.run do
  let mut s := 0
  for i in [1, 2, 3] do s := s + i
  return s
def strings : Nat := "hello".length
def chars : Nat := 'a'.toNat
def arrays : Nat := (#[1, 2, 3].push 4).size
def bytes : Nat := ((ByteArray.empty.push 200).push 100).data.foldl (fun s b => s + b.toNat) 0
def arrayMap : Nat := ((#[1, 2, 3].map (· * 2)).foldl (· + ·) 0)
def negatives : Nat := (sumTo (fun i => ((i : Int) - 3).natAbs) 6)
@[noinline] def less (a b : Float) : Bool := a < b
def floats : Nat := if less (Float.ofBits 4613937818241073152) (Float.ofBits 4616189618054758400) then 1 else 0
def quotients : Nat := Quot.lift (r := fun _ _ : Nat => False) (fun n => n) (fun _ _ h => h.elim) (Quot.mk _ 5)
axiom unknown : Nat
noncomputable def axioms : Nat := unknown + 1

end Features

open Features

-- The table reads the names and the values from these lines.
#guard parameters == 2
#guard indices == 7
#guard structures == 9
#guard classes == 12
#guard mutualTypes == 7
#guard nestedTypes == 7
#guard functions == 16
#guard mutualFunctions == 1
#guard wellFounded == 7
#guard partials == 8
#guard tailCalls == 499999500000
#guard literalPatterns == 70
#guard nestedPatterns == 5
#guard proofs == 4
#guard subtypes == 7
#guard propositions == 1
#guard arithmetic == 11
#guard bigNumbers == 422550200076076467165567735125
#guard gcdLog == 15
#guard ints == 2
#guard fins == 2
#guard words == 44
#guard words64 == 18446744073709551615
#guard bitVecs == 4
#guard shifts == 1937
#guard bits == 58
#guard gcds == 26
#guard halfOf == 4
#guard wordSum == 523
#guard listLibrary == 55
#guard listFilter == 2
#guard getD == 2
#guard options == 4
#guard monads == 6
#guard strings == 5
#guard chars == 97
#guard arrays == 4
#guard bytes == 300
#guard arrayMap == 12
#guard negatives == 9
#guard floats == 1
#guard quotients == 5
