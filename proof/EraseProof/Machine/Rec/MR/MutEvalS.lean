import EraseProof.Machine.Rec.MutEvalS
import EraseProof.Machine.Rec.MR.Iota
import EraseProof.Machine.Iota.MR.Transfer7
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.CasesQuot

/-!
# Erased dependencies of a block's fixpoint

`deps_innerSMM`: if the body of a member of the λ□ fixpoint of a mutual block has erased
dependencies (`ErasesDepsMR`), so have the erased minors that occur in it.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec hiding deps_innerSMM

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- The dependencies of the body of a member give those of the minors' erasures. -/
theorem deps_innerSMM {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm} {fixv : Nat → Nat → LBTerm}
    (h : ErasesDepsMR E B σ lenv (innerS direct indid npars cs
      (altGM (fun gi _ => ws.getD gi .box) fixv))) :
    ∀ c ∈ cs, ErasesDepsMR E B σ lenv (ws.getD c.1 .box) := by
  have hhead : ∀ (gi n : Nat) (fv : Nat → LBTerm) (ihs : List RecIH),
      ErasesDepsMR E B σ lenv (recAltSM (ws.getD gi .box) n fv ihs) →
        ErasesDepsMR E B σ lenv (ws.getD gi .box) := fun gi B fv ihs h =>
    (ErasesDepsMR.mkApps_iff.1 h).1
  unfold innerS at h
  split at h
  · rename_i _ c'
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    obtain ⟨gi, mi, mask⟩ := c
    rw [foldl_app_eq_mkApps] at h
    have h1 := (ErasesDepsMR.mkApps_iff.1 h).1
    simp only [altGM] at h1
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDepsMR E B σ lenv (xs.foldr .lambda b) →
        ErasesDepsMR E B σ lenv b := by
      intro xs
      induction xs with
      | nil => exact fun _ h => h
      | cons x xs ih => intro b h; cases h with | lambda h => exact ih b h
    exact hhead _ _ _ _ (this _ _ h1)
  · cases h with
    | case _ _ _ hbrs =>
    intro c hc
    obtain ⟨gi, mi, mask⟩ := c
    exact hhead _ _ _ _ (hbrs _ (List.mem_map.2 ⟨_, hc, rfl⟩))

end

end EraseProof.MachineMR.Rec
