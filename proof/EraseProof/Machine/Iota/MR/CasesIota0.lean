import EraseProof.Machine.CasesProof
import EraseProof.Simulation.Iota
import EraseProof.Machine.CasesIota0
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof

/-!
# Erasure of an alternative applied to erasable fields

`erasesM_mkAppN_boxes`: if `alt` is no special spine and erases to `alt'`, then `alt` applied to
erasable arguments erases to `alt'` applied to one `□` per argument. The reduced form of a
`casesOn` (`ErasesMR.casesReduced`) is such an application.

Counterpart: used in the `eval_iota` case of MetaRocq's `erases_correct`
(`MR E/ErasureCorrectness.v:182`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq EnvWF WHRedS)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}


/-- An alternative that is no special spine applied to erasable arguments erases, by
`ErasesMR.app`, to its erasure applied to `□` for each argument. -/
theorem erasesM_mkAppN_boxes :
    ∀ (fs : List Lean.Expr) {alt : Lean.Expr} {alt' : LBTerm}, ¬ SpecialSpine σ alt →
      ErasesMR E B lps σ .nil List.nil alt alt' →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f) →
      ErasesMR E B lps σ .nil List.nil (mkAppN alt fs.toArray)
        (mkApps alt' (List.replicate fs.length .box))
  | [], _, _, _, h, _ => h
  | f :: fs, alt, alt', hns, h, hfs => by
    have hns' : ¬ SpecialSpine σ (.app alt f) := fun ⟨c, us, hc, hs⟩ => hns ⟨c, us, hc, hs⟩
    have := erasesM_mkAppN_boxes fs hns' (.app hns h (.box (hfs f (List.mem_cons_self ..))))
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    rw [SimIota.mkAppN_cons, List.length_cons, List.replicate_succ]
    exact this



end EraseProof.MachineMR
