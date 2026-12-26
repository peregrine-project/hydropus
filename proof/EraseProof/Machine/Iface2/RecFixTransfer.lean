import EraseProof.Machine.Rec.FixSubst
import EraseProof.Machine.Rec.MutEvalS

/-!
# The transfer of a block's fixpoint from the minors' values to their terms

`fixDefsM_transferS`: an evaluation of the fixpoint of a block (`fixDefsM`) with the minors'
values `vs` substituted, applied to a closed argument, gives one of the fixpoint with the minors'
terms `ws` substituted (`ws[i] ⇓ vs[i]`), with the same result. The proof is a strong induction
on the size of the evaluation (`LBEvalSN`), using `evalSN_recFIXM_inv` (unfolding),
`innerSD_transferS` (the member's body) and `evalS_recFIXM` (folding). The members of the block must
be in the simple shape (`MembersOK`). The step from `RecFixOf` to
`fixDefsM` (`substl_recFixM`) needs `MembersOK` too, which comes from the recursor's declaration; it
is made in `Iface2/RecFixSubstM.lean` (`recFixSubstSM_holds`).

Counterpart: none (MetaRocq has no recursors; compare MetaRocq's `eval_fix`, with values substituted).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.Machine.Rec

variable {lenv : GlobalDeclarations}

/-- At an index outside the block the fixpoint applied to an argument has no evaluation. -/
theorem not_evalSN_fixDefsM_out {npars : Nat} {direct : Bool} {members : List RecMember}
    {H : Nat → Nat → LBTerm} {j : Nat} (hj : members[j]? = none) {a r : LBTerm} {n : Nat}
    (h : LBEvalSN RNatS defaultFlags lenv
      (.app (.fix (fixDefsM direct npars H (callM members.length) members) j) a) r n) : False := by
  have hnone : cunfoldFix (fixDefsM direct npars H (callM members.length) members) j = none := by
    simp [cunfoldFix, fixDefsM, hj]
  cases h with
  | fix _ h1 _ h3 _ =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1.toS)
    cases hfx
    rw [hnone] at h3
    cases h3
  | fixValue _ h1 _ h3 _ =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1.toS)
    cases hfx
    rw [hnone] at h3
    cases h3
  | fix' g => cases g
  | box h1 => cases evalS_fix_only h1.toS
  | beta h1 => cases evalS_fix_only h1.toS
  | construct _ _ h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1.toS)
    simp [headOf] at this
  | appCong h1 h2 =>
    cases evalS_fix_only h1.toS
    simp [isLambdaT, isFixApp, defaultFlags, headOf, isFixT] at h2
  | axPartial h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1.toS)
    simp [headOf] at this
  | axFull h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1.toS)
    simp [headOf] at this
  | atom h1 => simp [lbAtom] at h1

/-- **The fixpoint of a block with the minors' values, transferred to the minors' terms**. -/
theorem fixDefsM_transferS (hR : Middle.LBoxNat.RGoodS lenv)
    (hBC : Middle.BodiesClosed lenv) {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws vs : List LBTerm}
    (hwsc : ∀ w ∈ ws, closedn 0 w = true) (hvsc : ∀ v ∈ vs, closedn 0 v = true)
    (hclW : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    (hclV : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => vs.getD gi .box)
      (callM members.length) members) 0) = true)
    (hwv : ∀ gi, LBEvalS RNatS defaultFlags lenv (ws.getD gi .box) (vs.getD gi .box))
    (hvv : ∀ gi, LBEvalS RNatS defaultFlags lenv (vs.getD gi .box) (vs.getD gi .box)) :
    ∀ (n j : Nat) (a r : LBTerm), closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (.fix (fixDefsM direct npars
        (fun gi _ => vs.getD gi .box) (callM members.length) members) j) a) r n →
      LBEvalS RNatS defaultFlags lenv (.app (.fix (fixDefsM direct npars
        (fun gi _ => ws.getD gi .box) (callM members.length) members) j) a) r := by
  have hclmV : ∀ m, closedn 0 (.fix (fixDefsM direct npars (fun gi _ => vs.getD gi .box)
      (callM members.length) members) m) = true := fun m => by simpa [closedn] using hclV
  have hclmW : ∀ m, closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) m) = true := fun m => by simpa [closedn] using hclW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j a r ha h
    cases hj : members[j]? with
    | none => exact (not_evalSN_fixDefsM_out hj h).elim
    | some mem =>
      obtain ⟨v, k, hav, hkn, hbody⟩ := evalSN_recFIXM_inv hok hvsc hclV hj hR h
      have hvv' := Middle.LBoxNat.evalS_idem hR hav
      have hvc : closedn 0 v = true :=
        Middle.LBoxNat.evalS_closed hBC Middle.LBoxNat.rNatS_closed hav ha
      obtain ⟨-, hc⟩ := hok mem (List.mem_of_getElem? hj)
      have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
        fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
      have hW := innerSD_transferS hR hvv' hvc (Hv := fun gi _ => vs.getD gi .box)
        (Hw := fun gi _ => ws.getD gi .box)
        (fixV := fun _ m => .fix (fixDefsM direct npars (fun gi _ => vs.getD gi .box)
          (callM members.length) members) m)
        (fixW := fun _ m => .fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
          (callM members.length) members) m)
        (fun gi _ => closedn_getDM hvsc gi) (fun gi _ => closedn_getDM hwsc gi)
        (fun gi _ => hwv gi) (fun gi _ => hvv gi) (fun _ m => hclmV m) (fun _ m => hclmW m) hcs
        (fun _ m a' x k' hk' ha' h' => ih k' (by omega) m a' x ha' h') hbody
      exact evalS_recFIXM hok hwsc hclW hj hav hvv' hW

end EraseProof.Machine.Rec
