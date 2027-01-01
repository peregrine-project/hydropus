import Middle.Inline.Arr.PrimType
import Middle.Inline.Arr.Bytes
import Middle.Inline.Arr.Eqs

/-!
# The record of `ByteArray`

The equations of its functions are in `Eqs.lean`, which a user's environment contains.
-/

open Lean

namespace Middle.Inline.Arr

/-- **Byte arrays.** -/
def bytT : PrimType where
  type := ``ByteArray
  ctor := ``ByteArray.mk
  contents := ``ByteArray.data
  pars := 0
  make := ``ImplO.consB
  rep := bytR
  ops := [pBSize [``ImplB.size, ``ByteArray.size], pBSizeK [``ByteArray.size], pBGet [``ImplB.getB], pBPush [``ImplB.push], pBSet [``ImplB.setB],
    pBEmpty [``ImplB.empty], pBApp [``ImplB.append], pBExt [``ImplB.extract], pBEq [``ImplB.beq]]
  swaps := [(``ByteArray.size, ``ImplB.size)]

end Middle.Inline.Arr
