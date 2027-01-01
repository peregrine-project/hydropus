-- The program of the user guide (`doc/GUIDE.md`).
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

def third : Nat := nth (sort [30, 10, 40, 20]) 2

-- `List.getD` reaches a string literal, the message of a panic; with `panicAsDefault := false` it is a string of the program.
def thirdD : Nat := (sort [30, 10, 40, 20]).getD 2 0
