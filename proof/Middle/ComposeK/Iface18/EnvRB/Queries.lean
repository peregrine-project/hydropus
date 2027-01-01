import Middle.ComposeK.Iface18.ReplCF
import Middle.ComposeK.Iface19.Orc

/-! # The value of `rbLtMain 2`: the queries of its run

The run asks 9 conversions, 3 each at `fill`, `insLt` and `RB.sum`. In one kernel evaluation they took 1185 s, one after
the other; they are proved apart (`Iface19/Orc.lean`) in `ValA`, `ValB` and `ValC`.

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface19

#orc_tab rbQ : rbP, 400

end Middle.ComposeK.Iface18
