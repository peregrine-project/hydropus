import Hydropus.Univ.DownEnv5

/-! # `downZero`: the environment, part 6. Written by `#prog_modules`. -/

set_option Elab.async false

namespace Hydropus.Univ.Down

#prog_cut dn := downZero, 0, 600 at ""

theorem dnE.b0 : Middle.E2E.EnvSteps.BuiltAt 300 55 dnE.tl0 dnE.at0 :=
  Middle.E2E.EnvSteps.built_thmOf dnE.b1 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (Middle.E2E.EnvSteps.typed_of_inf dnE.prf0_inf (by kernel_rfl) fun _ => by kernel_rfl)

end Hydropus.Univ.Down
