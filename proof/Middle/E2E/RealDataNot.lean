import Middle.E2E.RealDataCmd

/-!
# `not` as a typed program, from Lean's environment to the emitted code

`nt_code`: the emitted code computes `not`, the function of Lean's library. The command proves the runs of the source by evaluation at the two arguments.
The premise that is left, the tower of inaccessible cardinals, follows from the axiom `Cardinal.exists_inaccessibles`, which the proof uses anyway;
`RealDataInst.lean` has the theorem without it.
-/

set_option autoImplicit false

namespace KleeneReal.DataNot

#realize nt := Bool.not

/-- **The emitted code of `not` computes `not`.** -/
theorem not_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD nt_P nt_out .bool .bool not := nt_code hm hi

end KleeneReal.DataNot
