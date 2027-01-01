import Hydropus.StrRun

/-! Strings in the class: the empty literal, the character zero, a character of four bytes, a literal in a type and in a proof, and the operations that build strings. -/

namespace Hydropus.StrTest

def bytes : Nat := "\x00😀".utf8ByteSize + "".utf8ByteSize

def inTypes (n : Nat) (_ : "a" = "a") : Nat := n + 1

def proofs : Nat := inTypes 2 (Eq.refl "a")

def append : Nat := ("ab" ++ "世").utf8ByteSize

run_cmd StrRun.strAccepts [``bytes, ``proofs, ``append]

end Hydropus.StrTest
