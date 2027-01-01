import Hydropus.IO.ItCut2

/-! # The environment of `iterTwo`, last part: the unfolding equation of `iter` -/

namespace Hydropus.IO.Instance

open Middle.E2E.EnvSteps

#class_cut itE := iterTwo, 0, 1100 at ""

theorem itE.b0 : BuiltAt 300 60 itE.tl0 itE.at0 :=
  built_thmOf itE.b1 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (typed_of_inf itE.prf0_inf (by kernel_rfl) fun _ => by kernel_rfl)

end Hydropus.IO.Instance
