import Middle.E2E.NbeRuns.ClassOpsA
import Middle.E2E.NbeRuns.ClassOpsB
import Middle.E2E.NbeRuns.ClassOpsC
import Middle.E2E.NbeRuns.EraseAll
namespace KleeneReal.Nbe
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach Hydropus.IO.Fold Middle.ComposeK.Iface18 EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV

theorem cl.dec (o) (ho : o ∈ decOps) : DecAt cl.at0.E cl.lit.props.2 cl.at0.B o := by
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem cl.kops : kernelOpsB 300 cl.at0.E cl.lit.props.2 cl.at0.B = true := by
  have a := cl.opsA
  have b := cl.opsB
  simp only [Bool.and_eq_true] at a b
  exact kernelOpsB_of_opsAt ⟨by decide +kernel, a.1.1, a.1.2, a.2, b.1, b.2, cl.opsC, by decide +kernel, cl.dec⟩
theorem cl.ops : opsChk (Hydropus.opsKB 300) (cl.at0.genv cl.lit.props) = true := by
  have h : opsChk (fun g => natBindsB g.B && boolBindsB g.B) (cl.at0.genv cl.lit.props) = true := by decide +kernel
  unfold opsChk at h ⊢
  split at h <;> [skip; cases h]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, Hydropus.opsKB_of_kernelOpsB (by decide) h.2.1 h.2.2 cl.kops⟩
theorem cl.ax : (pre? cl.at0.E).isSome = true := by decide +kernel
theorem cl.eq : eqB cl.at0.E cl.at0.B = true := by decide +kernel
theorem cl.main : (foldTermAt (cl.at0.genv cl.lit.props) 300 nfU.src.e (.const ``St .nil)).isSome = true := by decide +kernel

-- the elaborator does not have to look into the literals
attribute [local irreducible] run.lenv run.tb cl.at0

/-- **The checks of the class at the literal.** -/
theorem class_at : ClassAt 300 nfP nfU.src.view nfU.src.cfg nfU.src.e (.const ``St .nil) cl.at0 cl.lit :=
  ⟨cl.ax, cl.eq, by decide +kernel, by decide +kernel, cl.ops, cl.main, (run.lenv, run.tb), run.all⟩
end KleeneReal.Nbe
