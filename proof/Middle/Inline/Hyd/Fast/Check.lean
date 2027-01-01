import Middle.Inline.Hyd.Fast.Front
import Middle.ComposeK.Iface9.EndBle
import Middle.ComposeK.Iface15.ChainC

/-!
# The checks of the front, compiled with the fast closure

The command computes `frontEndB` and `frontChecksCB` for its warning at each program (`Hydropus.frontChecks`). Both collect the declarations of
the program again. They were compiled before `collectDepsMachine_csimp`, so they are compiled here once more.
-/

open Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

namespace Middle.Inline.Hyd.Fast

def satSideFRBF := unfolded% satSideFRB []
@[csimp] theorem satSideFRB_csimp : @satSideFRB = @satSideFRBF := rfl

def frontEndBF := unfolded% frontEndB []
@[csimp] theorem frontEndB_csimp : @frontEndB = @frontEndBF := rfl

def frontChecksCBF := unfolded% frontChecksCB []
@[csimp] theorem frontChecksCB_csimp : @frontChecksCB = @frontChecksCBF := rfl

end Middle.Inline.Hyd.Fast
