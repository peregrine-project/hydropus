import Middle.ComposeK.Word.Unb.Pass

/-!
# A structure as its field, except the primitive types

`unbStage` represents a structure of which the program reads one field by this field. So a machine word is a number. An array is such a structure too,
around its list, but the interface needs its constructor: the primitive types have an object of their own. `unbStageX keep` is the stage without the types
`keep`.
-/

open Lean Erasure EraseProof
open LcnfProof.PassB.N (LBEvalS RNatS)
open AsmNat (enc)
open Pipeline Pipeline.Spec
open Middle.Word Middle.LBoxNat

namespace Middle.Inline.Arr

/-- `unbProg` without the types `keep`. -/
def unbProgX (keep : InductiveId → Bool) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let l := (tyList p).filter fun q => !keep q.1
  if tysOkB p.1 l then (unbAll (setOf l) p).getD p else p

/-- **The pass keeps the number of a program.** -/
theorem unbX_sim (keep : InductiveId → Bool) (p : LProg) (w : LBTerm) (hp : WfLB p) (h : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags (unbProgX keep p).1 (unbProgX keep p).2 w' ∧ ∀ n, w = enc n → w' = enc n := by
  unfold unbProgX
  dsimp only
  generalize (tyList p).filter _ = l
  split
  · rename_i ht
    have hT := tysOK_of_B ht
    cases hu : unbAll (setOf l) p with
    | none => exact ⟨w, h, fun _ e => e⟩
    | some q =>
      simp only [unbAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hu
      obtain ⟨L', hL, t', ht', rfl⟩ := hu
      have hn := hp.noLimbs
      simp only [noLimbsProg, Bool.and_eq_true] at hn
      obtain ⟨w', hw, sw⟩ := ub_eval hp.bodies hT (unbAll_env hT.pos (envNoLimbs_of_B hn.2) hL) h hp.closed (unb_ub hT.pos hn.1 ht')
      exact ⟨w', hw, fun n e => by subst e; exact UB.decS_eq hT.pos sw (LcnfProof.PassB.N.decS_enc n)⟩
  · exact ⟨w, h, fun _ e => e⟩

/-- **The stage**: the pass where its result passes the checks of `WfLB`. -/
def unbStageX (keep : InductiveId → Bool) : Stage := ⟨checkedStage (unbProgX keep), checkedStage_ok fun p w hp _ h => unbX_sim keep p w hp h⟩

end Middle.Inline.Arr
