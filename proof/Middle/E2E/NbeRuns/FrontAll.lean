import Middle.E2E.NbeRuns.FrontPre
import Middle.E2E.NbeRuns.FrontOpsA
import Middle.E2E.NbeRuns.FrontOpsB
namespace KleeneReal.Nbe
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV Middle.ComposeK.Iface18

theorem fr.dec (o) (ho : o ∈ decOps) : DecAt fr.at0.E fr.lit.props.2 fr.at0.B o := by
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem fr.ops : OpsAt fr.at0.E fr.lit.props.2 fr.at0.B := by
  have a := fr.opsA
  have b := fr.opsB
  simp only [Bool.and_eq_true] at a b
  exact ⟨by decide +kernel, a.1.1, a.1.2, a.2, b.1.1, b.1.2, b.2, by decide +kernel, fr.dec⟩
theorem fr.main : MainAt nfU.src fr.at0 fr.lit.props.2 := ⟨by decide +kernel, fr.pre, by decide +kernel⟩
theorem fr.env : EnvAt nfU.src fr.at0 fr.lit.props.2 := ⟨by decide +kernel, fr.ops, by decide +kernel, by decide +kernel⟩

/-- **The checks of the front at the literal.** -/
theorem front_at : Hydropus.IO.Fold.FrontAt nfU.src fr.at0 fr.lit := ⟨fr.main, fr.env⟩
end KleeneReal.Nbe
