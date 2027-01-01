import Hydropus.Entry.RunTest

/-! # The compiled programs: nested and mutual types, and the types of Lean's library

`#refused` programs have types in the class, and conversions that the kernel accepts (`CodecTest.lean`), but the front end or the typed environment refuses the
definitions. -/

open Hydropus.Entry

namespace Hydropus.Entry.Test

def tower : Bool → Even
  | true => .zero
  | false => .succ (.succ .zero)

#entry tower at false
#entry (fun (e : Even) => Odd.succ e) at (Even.succ (.succ .zero))
#entry (fun (i : Int) => i + 5) at (-3 : Int)
-- nested types: also refused inside a closed term of type `Nat`
#refused (fun (r : Rose) => match r with | .mk kids => Rose.mk (.cons r kids)) at (Rose.mk (.cons (.mk .nil) .nil))
-- characters: a theorem of the library that the typed environment refuses, also inside a closed term
#refused (fun (c : Char) => (c.toNat, c)) at 'a'
-- the program has replacements by equal functions, and those are checked for closed numbers only
#refused (fun (a : Array Nat) => a.size) at #[4, 5]

end Hydropus.Entry.Test
