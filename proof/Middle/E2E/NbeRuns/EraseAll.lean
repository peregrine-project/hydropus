import Middle.E2E.NbeRuns.ClassEnv
import Middle.E2E.NbeRuns.EraseDeps
import Middle.E2E.NbeRuns.EraseOut
import Middle.E2E.NbeRuns.EraseAtA
import Middle.E2E.NbeRuns.EraseAtB
import Middle.E2E.NbeRuns.EraseAtC
/-! One declaration for each large check: the work of the kernel counts for the limit of a declaration. -/
namespace KleeneReal.Nbe
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach LcnfProof.PassB.N

theorem run.young : run.S.map (fun a => (a, youngB cl.at0.B a.1)) = run.at := by krfl
theorem run.dec : decEnv (natTest? run.lenv) run.lenv = some run.lu := by krfl
theorem run.sub : declsIn nfP run.ds = run.ds := by krfl
theorem run.main : walkC true ⟨run.ds, run.lu, run.S ++ opsAt run.lu, .nil, .nil, none⟩ Erasure.travFuel .nil .nil 0 nfU.src.e run.ub = true := by decide +kernel
theorem run.ubOf : (decC (natTest? run.lenv) run.tb).map (·.1) = some run.ub := by krfl
theorem run.res : (axResOKB run.lenv && axResOKB run.lu && natCk run.ds run.lu && opsCk run.ds run.lu) = true := by decide +kernel

-- the elaborator does not have to look into the literals
attribute [local irreducible] run.decls run.lenv run.tb run.lu run.ub run.ds run.S run.sws run.at cl.at0

theorem run.all : RunM nfP (youngB cl.at0.B) nfU.src.view nfU.src.cfg nfU.src.e run.lenv run.tb := by
  have h := run.res
  simp only [Bool.and_eq_true] at h
  exact runM_of_parts run.deps run.out run.dec run.ubOf h.1.1.1 h.1.1.2 run.sub h.1.2 h.2 run.young
    (atsB_cut 20 run.atA (atsB_cut 20 run.atB run.atC)) run.main
end KleeneReal.Nbe
