import EraseProof.Machine.CasesNat
import EraseProof.Partial.DepsLift11
import EraseProof.Simulation.Ind
import EraseProof.Machine.Deps
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat

/-!
# Dependencies under lifting

`erasesDepsM_of_lbLift`: if a lifted λ□ term satisfies `ErasesDepsMR` (the λ□ environment contains
its erased dependencies), so does the term. `deps_casesNatT` applies this to the erasure of
`Nat.casesOn`, whose alternatives occur lifted under the `let` of the discriminant (`casesNatT`).

Counterpart: MetaRocq's `erases_deps_lift` (`erasure/theories/EDeps.v`) is the other direction.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open Pipeline.Spec

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {L : GlobalDeclarations}

/-- **Lifting reflects the dependencies** (`ErasesDepsMR`). -/
theorem erasesDepsM_of_lbLift {n : Nat} {t : LBTerm} (h : ErasesDepsMR E B σ L t) :
    ∀ {k : Nat} {a : LBTerm}, t = lbLift n k a → ErasesDepsMR E B σ L a := by
  induction h with
  | box =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    exact .box
  | bvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> first | exact .bvar | cases he
  | fvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .fvar
  | lambda _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .lambda (ih rfl)
  | letIn _ _ ihv ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .letIn (ihv rfl) (ihb rfl)
  | app _ _ ihf iha =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .app (ihf rfl) (iha rfl)
  | const hc hl hd hbody hnr =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .const hc hl hd hbody hnr
  | construct hi hind _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .construct hi hind fun y hy => ih _ (mem_lbLiftL11.2 ⟨y, hy, rfl⟩) rfl
  | case hi hind _ _ ihd ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .case hi hind (ihd rfl) fun br hbr => ihb _ (mem_lbLiftB11.2 ⟨br, hbr, rfl⟩) rfl
  | proj hi hind _ ihd =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .proj hi hind (ihd rfl)
  | fix _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .fix fun d hd => ih _ (mem_lbLiftD11.2 ⟨d, hd, rfl⟩) rfl
  | prim =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .prim
  | natRec h1 h2 h3 h4 h5 =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .natRec h1 h2 h3 h4 h5

/-- The dependencies of the branches of the `Nat.casesOn` erasure. -/
theorem deps_casesNatT {nn : BinderName} {d z s : LBTerm}
    (h : ErasesDepsMR E B σ L (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s))) :
    ErasesDepsMR E B σ L d ∧ ErasesDepsMR E B σ L z ∧ ErasesDepsMR E B σ L s := by
  unfold casesNatT at h
  cases h with
  | letIn hd hb =>
  cases hb with
  | case _ _ _ hbrs =>
  refine ⟨hd, erasesDepsM_of_lbLift (hbrs ([], lbLift 1 0 z) (by simp)) rfl, ?_⟩
  have h1 := hbrs ([], .app (lbLift 1 0 s) (app2K ``Nat.sub (.bvar 0) (primN 1))) (by simp)
  cases h1 with
  | app hs _ => exact erasesDepsM_of_lbLift hs rfl

variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}


end EraseProof.MachineMR
