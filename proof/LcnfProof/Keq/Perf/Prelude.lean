-- The performance program `Prelude` (adapted to Lean v4.36),
-- without the `#erase` line, for `#keq_sweep`.
/-
  Shared mini-prelude (Lean)

  Hand-written operations shared (in identical structure) across the Rocq, Agda
  and Lean benchmark frontends, so the benchmarks exercise only the frontend
  translation and not divergent standard libraries.

  Built-in inductive types (Nat, List, Bool, Prod, Option) are kept — so numeric
  literals stay cheap and constructor order stays canonical — but every OPERATION
  is defined here and called by name; the benchmarks never use the overloaded
  operators (+ - * / < <= == != && || ++) or any stdlib function.  Everything is
  written with .zero/.succ so no typeclass (OfNat/HAdd/…) or Decidable machinery
  leaks into the prelude itself.
-/

namespace P

/-- `add` recurses on its FIRST argument, so accumulator loops that pass the
    bounded operand first (e.g. `add delta acc`) stay linear. -/
def add : Nat → Nat → Nat
  | .zero,   m => m
  | .succ n, m => .succ (add n m)

def mul (n : Nat) : Nat → Nat
  | .zero   => .zero
  | .succ m => add n (mul n m)

def sub : Nat → Nat → Nat
  | n,       .zero   => n
  | .zero,   .succ _ => .zero
  | .succ n, .succ m => sub n m

def pow (b : Nat) : Nat → Nat
  | .zero   => .succ .zero
  | .succ e => mul (pow b e) b

def leb : Nat → Nat → Bool
  | .zero,   _       => true
  | .succ _, .zero   => false
  | .succ n, .succ m => leb n m

def ltb (n m : Nat) : Bool := leb (.succ n) m

def eqb : Nat → Nat → Bool
  | .zero,   .zero   => true
  | .zero,   .succ _ => false
  | .succ _, .zero   => false
  | .succ n, .succ m => eqb n m

def maxN : Nat → Nat → Nat
  | .zero,   m       => m
  | .succ n, .zero   => .succ n
  | .succ n, .succ m => .succ (maxN n m)

def negb : Bool → Bool
  | true  => false
  | false => true

def andb : Bool → Bool → Bool
  | true,  b => b
  | false, _ => false

def orb : Bool → Bool → Bool
  | true,  _ => true
  | false, b => b

def divmod : Nat → Nat → Nat → Nat
  | .zero,   _, u        => u
  | .succ x, y, .zero    => divmod x y y
  | .succ x, y, .succ u' => divmod x y u'

def modulo (x : Nat) : Nat → Nat
  | .zero   => x
  | .succ y => sub y (divmod x y y)

def reverseAux : List Nat → List Nat → List Nat
  | [],      acc => acc
  | x :: xs, acc => reverseAux xs (x :: acc)

def reverse (l : List Nat) : List Nat := reverseAux l []

def appendTR (l1 l2 : List Nat) : List Nat := reverseAux (reverse l1) l2

def length : List Nat → Nat
  | []      => .zero
  | _ :: xs => .succ (length xs)

def filterAux : Bool → Nat → List Nat → List Nat
  | true,  x, r => x :: r
  | false, _, r => r

def filter (f : Nat → Bool) : List Nat → List Nat
  | []      => []
  | x :: xs => filterAux (f x) x (filter f xs)

def splitAt : Nat → List Nat → List Nat × List Nat
  | .zero,   l       => ([], l)
  | .succ _, []      => ([], [])
  | .succ n, x :: xs => let (ys, zs) := splitAt n xs; (x :: ys, zs)

def setAt : List Nat → Nat → Nat → List Nat
  | [],      _,       _ => []
  | _ :: xs, .zero,   v => v :: xs
  | x :: xs, .succ n, v => x :: setAt xs n v

def getAt : List Nat → Nat → Nat
  | [],      _       => .zero
  | x :: _,  .zero   => x
  | _ :: xs, .succ n => getAt xs n

def replicate : Nat → Nat → List Nat
  | .zero,   _ => []
  | .succ n, x => x :: replicate n x

def invrange : Nat → List Nat
  | .zero   => []
  | .succ n => n :: invrange n

def range (n : Nat) : List Nat := reverse (invrange n)

def reversePrefixAux : Nat → List Nat → List Nat → List Nat
  | .zero,   l,       acc => appendTR acc l
  | .succ n, x :: xs, acc => reversePrefixAux n xs (x :: acc)
  | .succ _, [],      acc => acc

def reversePrefix (n : Nat) (l : List Nat) : List Nat := reversePrefixAux n l []

end P
