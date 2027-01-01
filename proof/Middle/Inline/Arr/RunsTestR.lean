import Middle.Inline.Arr.RunsK
import Middle.Inline.Arr.RunsGram

/-!
# The programs of the grammar in the front `.kernel`

`primk_ok` checks the premises of the theorem, the value and the freed objects. This module takes minutes, so no default target has it. The numbers of each
kind are in `RunsTestN.lean`, and the generated programs in `RunsTestP.lean`.
-/

open PrimGram

primk_ok nest structs words bools funs opts arrB inStruct inList
primk_ok mat mapA swapA filA appA modA popA eqA
