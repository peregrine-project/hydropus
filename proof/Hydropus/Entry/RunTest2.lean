import Hydropus.Entry.RunTest

/-!
# The compiled programs: one type for each way to build one

The types are those of `TypesTest.lean`, by going through the grammar of declarations: enumerations, a proof as a field, parameters, a field whose type uses an
earlier one, recursive types, types without data, words.
-/

open Hydropus.Entry

namespace Hydropus.Entry.Test

def next : Colour → Colour
  | .red => .green
  | .green => .blue
  | .blue => .red
def half (p : Pos) : Option Pos := if h : 0 < p.val / 2 then some ⟨p.val / 2, h⟩ else none
def mirror {α : Type} : Bin α → Bin α
  | .leaf => .leaf
  | .node l a r => .node (mirror r) a (mirror l)
inductive Mono where
  | leaf
  | node (l : Mono) (a : Bool) (r : Mono)
def mirrorM : Mono → Mono
  | .leaf => .leaf
  | .node l a r => .node (mirrorM r) a (mirrorM l)
inductive Last (α : Type) where
  | leaf
  | node (a : α) (l r : Last α)
def mirrorL {α : Type} : Last α → Last α
  | .leaf => .leaf
  | .node a l r => .node a (mirrorL r) (mirrorL l)
def below (s : (n : Nat) × Fin n) : Nat := s.1 - s.2.1
def fill : (n : Nat) → Vec Bool n
  | 0 => .nil
  | n + 1 => .cons true (fill n)

def flip (p : Point) : Point := ⟨p.y, p.x⟩

#entry (flip ⟨3, 4⟩)
#entry flip at (Point.mk 3 4)
#entry (List.reverse (α := Nat)) at (List.cons 1 (.cons 2 .nil) : List Nat)
#entry (fun (a b : Bool) => (a && b, a)) at true, false
#entry next at Colour.green
#entry half at (Pos.mk 9 (by decide))
#entry mirrorM at (Mono.node .leaf true (.node .leaf false .leaf))
#entry (mirrorL (α := Bool)) at (Last.node true .leaf (.node false .leaf .leaf))
-- a parameter as a field between two recursive ones
#entry (mirror (α := Bool)) at (Bin.node .leaf true (.node .leaf false .leaf))
#entry below at (Sigma.mk 7 2 : (n : Nat) × Fin n)
#entry (fun (x y : UInt8) => x + y) at (200 : UInt8), (100 : UInt8)
#entry (fun (x : Nat) (b : Option Nat) => (b.getD x, ())) at (3 : Nat), (some 5 : Option Nat)
#entry (fill 3)
#entry (Dyn.mk Nat 3)

end Hydropus.Entry.Test
