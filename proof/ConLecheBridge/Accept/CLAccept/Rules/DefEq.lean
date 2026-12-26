import CLAccept.Rules.Eta
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Metatheory.Conversion
import CLAccept.Carve.Rules.DefEq

/-!
# The conversion rules

This module declares nothing of its own. It imports `CLAccept.Carve.Rules.DefEq`, which has one
lemma per conversion rule, each an implication between statements about the translations (for
example `defeq_app`, `defeq_eta`, `defeqLams_inner`, `unitLike_pi`).
-/
