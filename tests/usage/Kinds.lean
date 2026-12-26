/-!
# Programs of the kinds of Peregrine's test set

A red-black tree, quicksort on an array and on a list, union-find on an array and on a list, a symbolic derivative.
`KindsTest.lean` compiles them; the `#guard`s are the values in Lean.
-/

namespace Kinds

/-! ## A red-black tree -/

inductive Color where
  | red | black

inductive RB (α : Type) where
  | leaf : RB α
  | node : Color → RB α → Nat → α → RB α → RB α

open Color RB

def balL {α : Type} : RB α → Nat → α → RB α → RB α
  | node red (node red a kx vx b) ky vy c, kz, vz, d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | node red a kx vx (node red b ky vy c), kz, vz, d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, b => node black a kx vx b

def balR {α : Type} : RB α → Nat → α → RB α → RB α
  | a, kx, vx, node red (node red b ky vy c) kz vz d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, node red b ky vy (node red c kz vz d) => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, b => node black a kx vx b

def ins {α : Type} (k : Nat) (v : α) : RB α → RB α
  | leaf => node red leaf k v leaf
  | node red a ky vy b => if k < ky then node red (ins k v a) ky vy b else if ky < k then node red a ky vy (ins k v b) else node red a k v b
  | node black a ky vy b => if k < ky then balL (ins k v a) ky vy b else if ky < k then balR a ky vy (ins k v b) else node black a k v b

def insert {α : Type} (k : Nat) (v : α) (t : RB α) : RB α :=
  match ins k v t with
  | node _ a k v b => node black a k v b
  | leaf => leaf

def foldRB {α σ : Type} (f : σ → Nat → α → σ) : σ → RB α → σ
  | s, leaf => s
  | s, node _ a k v b => foldRB f (f (foldRB f s a) k v) b

def build : Nat → RB Bool → RB Bool
  | 0, t => t
  | n + 1, t => build n (insert n (n % 3 == 0) t)

def rbtree : Nat := foldRB (fun s k v => if v then s + k else s) 0 (build 20 leaf)

/-! ## Quicksort -/

def randoms : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => s :: randoms n ((s * 16645 + 1013) % 1009)

def partsL (p : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs => match partsL p xs with
    | (l, r) => if x < p then (x :: l, r) else (l, x :: r)

def qsortL : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | n + 1, p :: xs => match partsL p xs with
    | (l, r) => qsortL n l ++ p :: qsortL n r

def digest : List Nat → Nat
  | [] => 0
  | x :: xs => (x + 31 * digest xs) % 65521

def qsortList : Nat := digest (qsortL 30 (randoms 30 7))

def swap (a : Array Nat) (i j : Nat) : Array Nat := (a.set! i a[j]!).set! j a[i]!

/-- Lomuto's partition of `a[i..hi]`, with the pivot at `hi`. -/
def partA (hi p : Nat) : Nat → Nat → Nat → Array Nat → Nat × Array Nat
  | 0, i, _, a => (i, swap a i hi)
  | n + 1, i, j, a => if j < hi then if a[j]! < p then partA hi p n (i + 1) (j + 1) (swap a i j) else partA hi p n i (j + 1) a
    else (i, swap a i hi)

def qsortA : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, a => a
  | n + 1, lo, hi, a => if lo < hi then
      let a := swap a ((lo + hi) / 2) hi
      match partA hi a[hi]! (hi - lo) lo lo a with
      | (m, a) => qsortA n (m + 1) hi (qsortA n lo (m - 1) a)
    else a

def qsortArray : Nat := digest (qsortA 30 0 29 (randoms 30 7).toArray).toList

/-! ## Union-find -/

structure Entry where
  parent : Nat
  rank : Nat
  deriving Inhabited

def setL {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, y => y :: xs
  | x :: xs, n + 1, y => x :: setL xs n y

def getL : List Entry → Nat → Entry
  | [], _ => ⟨0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getL xs n

def findL : Nat → List Entry → Nat → Nat
  | 0, _, i => i
  | n + 1, u, i => let e := getL u i; if e.parent = i then i else findL n u e.parent

def unionL (u : List Entry) (i j : Nat) : List Entry :=
  let a := findL 40 u i
  let b := findL 40 u j
  if a = b then u else
  if (getL u a).rank < (getL u b).rank then setL u a ⟨b, 0⟩
  else if (getL u a).rank = (getL u b).rank then setL (setL u a ⟨b, 0⟩) b ⟨b, (getL u b).rank + 1⟩
  else setL u b ⟨a, 0⟩

def initL : Nat → Nat → List Entry
  | 0, _ => []
  | n + 1, i => ⟨i, 1⟩ :: initL n (i + 1)

def packL (d : Nat) : Nat → Nat → List Entry → List Entry
  | 0, _, u => u
  | n + 1, i, u => packL d n (i + 1) (unionL u i ((i + d) % 40))

def rootsL (u : List Entry) : Nat → Nat
  | 0 => 0
  | n + 1 => rootsL u n + if findL 40 u n = n then 1 else 0

def unionFindList : Nat := rootsL (packL 8 40 0 (initL 40 0)) 40

def findA : Nat → Array Entry → Nat → Nat × Array Entry
  | 0, u, i => (i, u)
  | n + 1, u, i => if u[i]!.parent = i then (i, u) else
    match findA n u u[i]!.parent with
    | (r, u) => (r, u.set! i { u[i]! with parent := r })

def unionA (u : Array Entry) (i j : Nat) : Array Entry :=
  match findA 40 u i with
  | (a, u) => match findA 40 u j with
    | (b, u) => if a = b then u else if u[a]!.rank < u[b]!.rank then u.set! a ⟨b, 0⟩ else
      (u.set! b ⟨a, 0⟩).set! a ⟨a, u[a]!.rank + 1⟩

def packA (d : Nat) : Nat → Nat → Array Entry → Array Entry
  | 0, _, u => u
  | n + 1, i, u => packA d n (i + 1) (unionA u i ((i + d) % 40))

def rootsA (u : Array Entry) : Nat → Nat
  | 0 => 0
  | n + 1 => rootsA u n + if (findA 40 u n).1 = n then 1 else 0

def unionFindArray : Nat := rootsA (packA 8 40 0 (initL 40 0).toArray) 40

/-! ## A symbolic derivative -/

inductive Ex where
  | val : Nat → Ex
  | var : Nat → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | pow : Ex → Nat → Ex

open Ex

def addE : Ex → Ex → Ex
  | val a, val b => val (a + b)
  | val 0, f => f
  | f, val 0 => f
  | f, g => add f g

def mulE : Ex → Ex → Ex
  | val a, val b => val (a * b)
  | val 0, _ => val 0
  | _, val 0 => val 0
  | val 1, f => f
  | f, val 1 => f
  | f, g => mul f g

def dE (x : Nat) : Ex → Ex
  | val _ => val 0
  | var y => if x = y then val 1 else val 0
  | add f g => addE (dE x f) (dE x g)
  | mul f g => addE (mulE f (dE x g)) (mulE g (dE x f))
  | pow f n => mulE (mulE (val n) (pow f (n - 1))) (dE x f)

def sizeE : Ex → Nat
  | val _ => 1
  | var _ => 1
  | add f g => sizeE f + sizeE g
  | mul f g => sizeE f + sizeE g
  | pow f _ => sizeE f + 1

def nestE : Nat → Ex → Ex
  | 0, e => e
  | n + 1, e => nestE n (dE 0 e)

def derivative : Nat := sizeE (nestE 4 (mul (pow (var 0) 6) (add (var 0) (var 1))))

/-- Numbers of `Int`, which the coefficients of Lean's test program are. -/
def intSum : Nat := ((randoms 5 7).foldl (fun (s : Int) (x : Nat) => s - x) 0).natAbs

#guard rbtree == 63
#guard qsortList == 60279
#guard qsortArray == 60279
#guard unionFindList == 8
#guard unionFindArray == 8
#guard derivative == 28
#guard intSum == 2674

end Kinds
