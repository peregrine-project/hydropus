import Middle.ComposeK.PrimBits.LitsC2
import Middle.Feat.PrimEq.TabLit

/-! # The table of the weakened entries of `L0`

`T0`: every entry of `L0`, over the whole signature, printed by the interpreter and checked in `TabK`. A run of the checker
of `Feat/PrimEq/Chk.lean` reads an entry from the table. `Metalean.Env.get` weakens it once for each later declaration.

Counterpart: none (a test program). -/

open Lean Erasure EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

/-- The names whose entries are in the table: all of them. -/
def bitsNames : List Name := namesOf bitsA.P

#tab_lit T0 := clitRun 300 300 bitsA.P.length bitsA.P over sigsOf bitsA.P.length bitsA.P at
  Middle.Prim.Bits.bitsNames for Middle.Prim.Bits.L0

end Middle.Prim.Bits
