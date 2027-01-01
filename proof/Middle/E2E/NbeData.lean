import Middle.E2E.FoldData
import Middle.E2E.NbeProg

/-! # The checker of normal forms: its source and the declarations of the model as data -/

set_option autoImplicit false

namespace KleeneReal.Nbe
open Hydropus.IO.Instance Hydropus.IO.Fold

#io_fold nf := chkMain, St unchecked

/-- The source of `chkMain`. -/
noncomputable abbrev nfU : Middle.Inline.Hyd.Prep.UserSource := userOf nf.source nf.new nf.main

/-- The declarations of the model. -/
noncomputable abbrev nfP : List Lean.ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView nf.model) (modelNames nf.model)

end KleeneReal.Nbe
