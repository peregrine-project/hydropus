import Middle.E2E.DecTac

/-!
# Functions with a certificate, for the test of `compiled_decide` in another file

`tests/usage/DecUse.lean` imports this module: its goals about these functions only run the stored module.
-/

namespace DecUse

def ins (a : Nat) : List Nat → List Nat
  | .nil => .cons a .nil
  | .cons b t => if a ≤ b then .cons a (.cons b t) else .cons b (ins a t)
def srt : List Nat → List Nat
  | .nil => .nil
  | .cons a t => ins a (srt t)
def table : Nat → List Nat → List Nat
  | 0, l => l
  | i + 1, l => table i (.cons ((i * 7919) % 1009) l)
def go : List Nat → Nat → Nat
  | .nil, s => s
  | .cons b t, s => go t ((s * 31 + b) % 65537)
@[compiled] def sortedC (n : Nat) : Nat := go (srt (table n .nil)) 7

/-- Search trees. -/
inductive Tree | leaf | node (l : Tree) (x : Nat) (r : Tree)
def Tree.insert (a : Nat) : Tree → Tree
  | .leaf => .node .leaf a .leaf
  | .node l x r => if a < x then .node (l.insert a) x r else if x < a then .node l x (r.insert a) else .node l x r
def Tree.member (a : Nat) : Tree → Bool
  | .leaf => false
  | .node l x r => if a < x then l.member a else if x < a then r.member a else true
def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + r.size + 1
def fill : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => fill n (t.insert ((n * 7919) % 1009))
@[compiled] def fillSize (n : Nat) : Nat := (fill n .leaf).size
@[compiled] def fillHas (n : Nat) : Bool := (fill 500 .leaf).member n

end DecUse
