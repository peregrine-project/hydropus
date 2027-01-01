import Hydropus.IO.Test
import Hydropus.Entry.Val

/-! # Tests of the interface by words, with conversions written by hand -/

namespace Hydropus.Entry.Test

open Hydropus.IO Hydropus.IO.Test

/-- Lists of numbers as trees. -/
def encL : List Nat → Val
  | [] => .con 0 .nil
  | x :: xs => .con 1 (.cons (.num x) (.cons (encL xs) .nil))

def valTree : Tree := value fun _ => encL [3, 500, 0]
def valKit : (i : Nat) → Kit i := kit valTree

def input (vs : List Val) (g : List Val → Option Val) : List Nat := (wordsOf vs).length :: wordsOf vs ++ acks (g vs.reverse)

/-- The first argument. -/
def fst : List Val → Option Val
  | [] => none
  | v :: _ => some v
def fstTree : Tree := entry fst
def fstKit : (i : Nat) → Kit i := kit fstTree

#eval checkTree ``valKit valTree <| List.cons (acks (some (encL [3, 500, 0]))) .nil
#eval checkTree ``fstKit fstTree <| List.cons (input (List.cons (encL [1, 2, 5]) .nil) fst) <| List.cons (input .nil fst) .nil

end Hydropus.Entry.Test
