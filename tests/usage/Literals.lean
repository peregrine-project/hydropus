import Hydropus.Command

/-!
# Large literals and the front `.compiler`

From `proof/Middle`: `lb env lean ../../tests/usage/Literals.lean`. The literals are above the limit of the eraser (65536), in the source or only in
the code that Lean's compiler makes. The functions on literals are tested in `LiteralsTest.lean`.
-/

namespace Literals

def lin (n k : Nat) : Nat := n * 3 + k

def inSource : Nat := lin 2 1000000000000000000
/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate inSource with { front := .compiler }

def computed : Nat := lin 2 (10 ^ 9 + 7)
/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate computed with { front := .compiler }

def modP (n : Nat) : Nat := (n * n + 1) % (10 ^ 9 + 7)
def called : Nat := modP 123456789
/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate called with { front := .compiler }

def step : Nat → Nat
  | 0 => 1000003
  | n + 1 => (step n * 31 + n) % 998244353
def recursive : Nat := step 5
/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate recursive with { front := .compiler }

def bigPattern : Nat → Nat
  | 100000 => 1
  | _ => 2
def pattern : Nat := bigPattern 100000
-- the auxiliary definition of the `match` has a universe parameter: not covered yet
/-- has universe parameters and a large literal -/
#guard_msgs (substring := true) in #hydropus validate pattern with { front := .compiler }

def compared : Nat := if 5 < 10 ^ 9 then 3 else 4
/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate compared with { front := .compiler }

/-- 1000000000000000006 -/
#guard_msgs (substring := true) in #hydropus run inSource with { front := .compiler }

end Literals
