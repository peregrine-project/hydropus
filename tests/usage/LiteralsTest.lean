import Middle.LcnfCert.Search

/-!
# Property tests of the terms of large literals

From `proof/Middle`: `lb env lean ../../tests/usage/LiteralsTest.lean`. The command is tested in `Literals.lean`.
-/

open EraseProof LcnfGen LcnfGen.Lit LcnfGen.Search

namespace LiteralsTest

def iid : InductiveId := Middle.AllProg.natIndP'

def numbers : List Nat := List.range 70 ++ [255, 256, 65535, 65536, 65537, 1000000, 2 ^ 31, 10 ^ 18, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 + 1, 10 ^ 40]

-- `binVal` reads the number of `binT`
#guard numbers.all fun n => binVal iid (binT iid n) == some n

-- the size is that of the binary digits, not of the number
#guard numbers.all fun n => tsize (binT iid n) ≤ 16 * (Nat.log2 n + 1)

-- another fixpoint in place of `dblD` is refused
#guard binVal iid (.app (.fix List.nil 0) (.construct iid 0 List.nil)) == none

end LiteralsTest
