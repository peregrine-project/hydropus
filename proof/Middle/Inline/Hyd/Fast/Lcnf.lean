import Middle.Inline.Hyd.Fast.Front
import Middle.Inline.Hyd.Fast.Red
import Middle.Inline.Hyd.Fast.LcnfErase
import Middle.Inline.Hyd.Fast.LcnfType
import Middle.Inline.Hyd.LcnfMode

/-!
# The compiler front with the fast functions

`LcnfMode.lean` does not import the modules of `Fast/`, so its `lcnfPure` runs the λ□ passes and their guard in the forms of the theorems (`boxRun`), which
are quadratic in the depth of a term. Here its functions are compiled again. The equations are by `rfl`.
-/

namespace Middle.Inline.Hyd.Fast.Lcnf

open Middle.Inline.Hyd

def lcnfPure' := value_of% Middle.Inline.Hyd.lcnfPure
@[csimp] theorem lcnfPure_csimp : @lcnfPure = @lcnfPure' := rfl

def lcnfProgram' := value_of% Middle.Inline.Hyd.lcnfProgram
@[csimp] theorem lcnfProgram_csimp : @lcnfProgram = @lcnfProgram' := rfl

end Middle.Inline.Hyd.Fast.Lcnf
