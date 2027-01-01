import Middle.ComposeK.Iface19.ProgsCF
import Middle.Feat.TypOnce.RunFront
import Middle.Feat.TypOnce.RunBack
import Middle.Shrink.Unrec.Pass
import NaturalModel.Norm.Norm2WhnfX

/-! # The benchmark `const_fold`: the literals of the compiler's run

The run in one kernel evaluation was stopped after 117 s, so it is cut as in `Feat/TypOnce/RunSplit.lean`.

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

val_lit cbL0 : Pipeline.Spec.LProg := runK1 cbP
val_lit cbL1 : Pipeline.Spec.LProg := runFront cbP
val_lit cbL2 : Pipeline.Spec.LProg := (runFront cbP).bind (Middle.Unrec.boxProg 3)
val_lit cbNames : List Lean.Name := ((runFront cbP).bind (Middle.Unrec.boxProg 3)).bind runNames
val_lit cbCodes : List Nat := (((runFront cbP).bind (Middle.Unrec.boxProg 3)).bind runNames).map codes
val_lit cbM : Nat := ((((runFront cbP).bind (Middle.Unrec.boxProg 3)).bind runNames).map codes).bind pickM

end Middle.ComposeK.Iface19
