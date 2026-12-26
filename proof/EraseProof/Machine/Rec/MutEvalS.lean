import EraseProof.Machine.Rec.Iota
import EraseProof.Simulation.RecMut

/-!
# λ□ evaluation of the fixpoint of a block recursor at `.machine`

The recursors of a mutual block erase to one mutual fixpoint of λ□. `evalS_recFIXM`: for the
evaluation `LBEvalS`, the member `j` of this fixpoint, applied to a major argument, evaluates as its
body with the minors' values substituted, at the major's value; the recursive calls into the member
`m` are the fixpoint at `m`. The β rule of `LBEvalS` needs the unfolded λ not to encode a number
(`headOf_innerSM_ne`).

Counterpart: MetaRocq's `eval_fix` and `eval_beta` (MetaRocq's `EWcbvEval.v`) at a mutual fixpoint.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.Machine.Rec

variable {R : LcnfProof.Sim.Realizer} {L : GlobalDeclarations}

/-- The head of `innerS` over `altGM` at closed heads is no `bvar 0`. -/
theorem headOf_innerSM_ne {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {H : Nat → Nat → LBTerm}
    {fixv : Nat → Nat → LBTerm} (hH : ∀ c B, closedn 0 (H c B) = true) :
    headOf (innerS direct indid npars cs (altGM H fixv)) ≠ .bvar 0 := by
  unfold innerS
  split
  · rename_i c
    rw [foldl_app_eq_mkApps, headOf_mkApps]
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altGM]
    cases hn : altNames mi with
    | nil =>
      simp only [List.foldr_nil, recAltSM, headOf_mkApps]
      exact headOf_ne_bvar0_of_closed (hH _ _)
    | cons y ys => simp [headOf]
  · simp [headOf]

/-- If the major argument evaluates to the value `mb`, and the body of the member `j` at `mb`, with
the minors' values `ws` substituted, evaluates to `r`, then the member `j` of the block's fixpoint
applied to the major argument evaluates to `r`. -/
theorem evalS_recFIXM {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    {j : Nat} {mem : RecMember} (hmem : members[j]? = some mem) {maj' mb r : LBTerm}
    (hmaj : LBEvalS R defaultFlags L maj' mb) (hmb : LBEvalS R defaultFlags L mb mb)
    (h : LBEvalS R defaultFlags L (innerSD direct mem.indid npars mem.minors
      (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix (fixDefsM direct npars
        (fun gi _ => ws.getD gi .box) (callM members.length) members) m) mb) r) :
    LBEvalS R defaultFlags L (.app (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) j) maj') r := by
  set defs := fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length) members
    with hdefs
  have hlen : defs.length = members.length := by simp [hdefs, fixDefsM]
  have hdj : defs[j]? = some ⟨fixDefName (mkRecName mem.name),
      .lambda (binderNameOf (mem.binders.headD .anonymous))
        (innerS direct mem.indid npars mem.minors
          (altGM (fun gi _ => ws.getD gi .box) (callM members.length))), 0⟩ := by
    simp [hdefs, fixDefsM, hmem]
  obtain ⟨-, hc⟩ := hok mem (List.mem_of_getElem? hmem)
  have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
  have hclm : ∀ m, closedn 0 (.fix defs m) = true := fun m => by
    simpa [closedn] using hcl
  have hfs : ∀ u ∈ fixSubst defs, closedn 0 u = true := by
    intro u hu
    unfold fixSubst at hu
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hu
    exact hclm m
  refine .fix (mfix := defs) (idx := j) (argsv := []) (fn := substl (fixSubst defs)
    (.lambda (binderNameOf (mem.binders.headD .anonymous))
      (innerS direct mem.indid npars mem.minors
        (altGM (fun gi _ => ws.getD gi .box) (callM members.length))))) rfl (.atom rfl) hmaj
    (by rw [cunfoldFix, hdj]; rfl) ?_
  rw [mkApps, substl_lambda]
  rw [foldl_csubst_innerSM _ _ _ _ _ (by omega) hcs]
  have hH : ∀ gi B, (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (ws.getD gi .box) =
      ws.getD gi .box := fun gi B => foldl_csubst_closed (closedn_getDM hws gi) _ _
  have hC : ∀ B m, m < members.length → (fixSubst defs).foldl (fun b u => csubst u (1 + B) b)
      (callM members.length B m) = .fix defs m := by
    intro B m hm
    unfold callM
    rw [show B + 1 + (members.length - 1 - m) = (1 + B) + (members.length - 1 - m) by omega,
      foldl_csubst_bvar _ _ _ hfs]
    have hlt : members.length - 1 - m < (fixSubst defs).length := by
      simp [fixSubst, hlen]; omega
    simp only [hlt, ↓reduceDIte]
    simp only [fixSubst, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
      hlen]
    congr 1
    omega
  rw [show innerS direct mem.indid npars mem.minors (altGM
      (fun c B => (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (ws.getD c .box))
      (fun B m => (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (callM members.length B m))) =
      innerS direct mem.indid npars mem.minors
        (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m) from
    innerS_congr fun c hc' => by
      obtain ⟨gi, mi, mask⟩ := c
      simp only [altGM, hH]
      congr 1
      unfold recAltSM
      congr 1
      congr 1
      refine List.map_congr_left fun ih hih => ?_
      show LBTerm.app _ _ = LBTerm.app _ _
      beta_reduce
      rw [hC _ _ ((hc _ hc').1.2 ih hih).2.1]]
  refine .beta (.atom rfl) (encLit_none_of_head (headOf_innerSM_ne fun c _ => closedn_getDM hws c))
    hmb ?_
  rwa [csubst0_innerSM _ _ _ _ _ _ (fun c _ => closedn_getDM hws c) (fun _ m => hclm m) hcs]


section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- The dependencies of the body of a member give those of the minors' erasures
(`SimRec.deps_innerSM` for `ErasesDepsM`). -/
theorem deps_innerSMM {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm} {fixv : Nat → Nat → LBTerm}
    (h : ErasesDepsM E B σ lenv (innerS direct indid npars cs
      (altGM (fun gi _ => ws.getD gi .box) fixv))) :
    ∀ c ∈ cs, ErasesDepsM E B σ lenv (ws.getD c.1 .box) := by
  have hhead : ∀ (gi n : Nat) (fv : Nat → LBTerm) (ihs : List RecIH),
      ErasesDepsM E B σ lenv (recAltSM (ws.getD gi .box) n fv ihs) →
        ErasesDepsM E B σ lenv (ws.getD gi .box) := fun gi B fv ihs h =>
    (ErasesDepsM.mkApps_iff.1 h).1
  unfold innerS at h
  split at h
  · rename_i _ c'
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    obtain ⟨gi, mi, mask⟩ := c
    rw [foldl_app_eq_mkApps] at h
    have h1 := (ErasesDepsM.mkApps_iff.1 h).1
    simp only [altGM] at h1
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDepsM E B σ lenv (xs.foldr .lambda b) →
        ErasesDepsM E B σ lenv b := by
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

end EraseProof.Machine.Rec
