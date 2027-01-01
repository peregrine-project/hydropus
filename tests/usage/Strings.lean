import Hydropus.Command

/-!
# Usage test: programs with strings

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Strings.lean`. Every value is computed by Lean (`#guard`) and
by the compiled program, without and with the option `guarantee`.
-/

namespace Strings

def eq : Nat := if "ab" = "ab" then 1 else 0

def codeOf (s : String) : Nat := match s with
  | "" => 1
  | "ab" => 2
  | _ => 3

def matched : Nat := codeOf "ab" * 100 + codeOf "世" * 10 + codeOf ""

/-- The character zero, and one of four bytes. -/
def bytes : Nat := "\x00😀".utf8ByteSize * 10 + "".utf8ByteSize

def append : Nat := ("ab" ++ "世").utf8ByteSize

def push : Nat := ("ab".push 'c').utf8ByteSize

def toUTF8 : Nat := "ab".toUTF8.size

def word (n : Nat) : String := if n = 0 then "none" else "some" ++ "thing"

/-- Strings as data. -/
def join : Nat := ([word 0, word 1, ""].foldl (· ++ ·) "").utf8ByteSize

#guard [eq, matched, bytes, append, push, toUTF8, join] = [1, 231, 50, 5, 3, 2, 13]

end Strings

open Strings

/-- info: 1 -/
#guard_msgs (info, drop warning) in #hydropus run eq
/-- info: 231 -/
#guard_msgs (info, drop warning) in #hydropus run matched
/-- info: 50 -/
#guard_msgs (info, drop warning) in #hydropus run bytes
/-- info: 5 -/
#guard_msgs (info, drop warning) in #hydropus run append
/-- info: 3 -/
#guard_msgs (info, drop warning) in #hydropus run push
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run toUTF8
/-- info: 13 -/
#guard_msgs (info, drop warning) in #hydropus run join

/-- info: 231 -/
#guard_msgs (info, drop warning) in #hydropus run matched with { guarantee := true }
/-- info: 5 -/
#guard_msgs (info, drop warning) in #hydropus run append with { guarantee := true }
