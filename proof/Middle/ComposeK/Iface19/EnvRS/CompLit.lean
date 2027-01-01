import Middle.ComposeK.Iface19.ProgsRBeans
import Middle.Feat.TypOnce.RunFront
import Middle.Feat.TypOnce.RunBack
import Middle.Shrink.Unrec.Pass
import NaturalModel.Norm.Norm2WhnfX

/-! # The benchmark `rbmap_beans`: the literals of the compiler's run

The run is cut as in `Feat/TypOnce/RunSplit.lean`.

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

val_lit rsL0 : Pipeline.Spec.LProg := runK1 rsP
val_lit rsL1 : Pipeline.Spec.LProg := runFront rsP
val_lit rsL2 : Pipeline.Spec.LProg := (runFront rsP).bind (Middle.Unrec.boxProg 3)
val_lit rsNames : List Lean.Name := ((runFront rsP).bind (Middle.Unrec.boxProg 3)).bind runNames
val_lit rsCodes : List Nat := (((runFront rsP).bind (Middle.Unrec.boxProg 3)).bind runNames).map codes
val_lit rsM : Nat := ((((runFront rsP).bind (Middle.Unrec.boxProg 3)).bind runNames).map codes).bind pickM

end Middle.ComposeK.Iface19
