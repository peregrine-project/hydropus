import Hydropus.StrRun

/-! Strings in the class: a character at the end, the byte array, strings as data, and a function that returns a string. -/

namespace Hydropus.StrTest

def push : Nat := ("ab".push 'c').utf8ByteSize

def toUTF8 : Nat := "ab".toUTF8.size

def interp (n : Nat) : String := if n = 0 then "none" else "some" ++ "thing"

def join : Nat := ([interp 0, interp 1, ""].foldl (· ++ ·) "").utf8ByteSize

run_cmd StrRun.strAccepts [``push, ``toUTF8, ``join]

end Hydropus.StrTest
