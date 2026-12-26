import EraseProof.Machine.Rec.Statement9
import EraseProof.Machine.Rec.EvalSN

/-!
# Replacing the minors of a recursor's fixpoint by their values

The λ□ fixpoint of a recursor contains the erased minor premises. The results here compare its
evaluation for the minors' values with its evaluation for the minors' terms.

* An evaluated application can be rebuilt at the value of its argument (`evalS_app_value`), and
  arguments of a spine may be replaced by terms that evaluate at least like them
  (`evalS_spine_replace`).
* `unfold_recFIXM` is the unfolding equation of a block's fixpoint, `evalSN_recFIXM_inv` the
  inversion of `evalS_recFIXM` with sizes of derivations.
* `alt_transferS`, `case_transferS`, `caseBox_transferS`, `direct_transferS` and
  `innerSD_transferS` carry an evaluation of the fixpoint's body from the values to the terms.

Counterpart: MetaRocq's `eval_app_cong` and the argument premises of MetaRocq's application rules
(`EWcbvEval.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Rec

variable {lenv : GlobalDeclarations}

/-- **An evaluated application at the value of its argument**: the argument has a value that
evaluates to itself, and the application to that value evaluates to the same result. -/
theorem evalS_app_value (hR : Middle.LBoxNat.RGoodS lenv) {f c r : LBTerm}
    (h : LBEvalS RNatS defaultFlags lenv (.app f c) r) :
    ∃ cv, LBEvalS RNatS defaultFlags lenv c cv ∧ LBEvalS RNatS defaultFlags lenv cv cv ∧
      LBEvalS RNatS defaultFlags lenv (.app f cv) r := by
  cases h with
  | box h1 h2 =>
    have hs := Middle.LBoxNat.evalS_idem hR h2
    exact ⟨_, h2, hs, .box h1 hs⟩
  | beta h1 h2 h3 h4 =>
    have hs := Middle.LBoxNat.evalS_idem hR h3
    exact ⟨_, h3, hs, .beta h1 h2 hs h4⟩
  | fix h0 h1 h2 h3 h4 =>
    have hs := Middle.LBoxNat.evalS_idem hR h2
    exact ⟨_, h2, hs, .fix h0 h1 hs h3 h4⟩
  | fixValue h0 h1 h2 h3 h4 =>
    have hs := Middle.LBoxNat.evalS_idem hR h2
    refine ⟨_, h2, hs, ?_⟩
    exact .fixValue h0 h1 hs h3 h4
  | fix' h0 h1 h2 h3 h4 =>
    have hs := Middle.LBoxNat.evalS_idem hR h3
    exact ⟨_, h3, hs, .fix' h0 h1 h2 hs h4⟩
  | construct h0 h1 h2 h3 h4 =>
    have hs := Middle.LBoxNat.evalS_idem hR h4
    refine ⟨_, h4, hs, ?_⟩
    exact .construct h0 h1 h2 h3 hs
  | appCong h1 h2 h3 =>
    have hs := Middle.LBoxNat.evalS_idem hR h3
    refine ⟨_, h3, hs, ?_⟩
    exact .appCong h1 h2 hs
  | axPartial h1 h2 h3 h4 h5 =>
    have hs := Middle.LBoxNat.evalS_idem hR h5
    refine ⟨_, h5, hs, ?_⟩
    exact .axPartial h1 h2 h3 h4 hs
  | axFull h1 h2 h3 h4 h5 h6 =>
    have hs := Middle.LBoxNat.evalS_idem hR h5
    exact ⟨_, h5, hs, .axFull h1 h2 h3 h4 hs h6⟩
  | atom h1 => simp [lbAtom] at h1

/-- **Arguments of a spine may be replaced by terms that evaluate at least like them.** -/
theorem evalS_spine_replace (hR : Middle.LBoxNat.RGoodS lenv) {Hd : LBTerm} :
    ∀ {bs cs : List LBTerm},
      List.Forall₂ (fun b c => ∀ x, LBEvalS RNatS defaultFlags lenv c x →
        LBEvalS RNatS defaultFlags lenv b x) bs cs →
      ∀ (pre : List LBTerm) (r : LBTerm), LBEvalS RNatS defaultFlags lenv (mkApps Hd (pre ++ cs)) r →
        LBEvalS RNatS defaultFlags lenv (mkApps Hd (pre ++ bs)) r := by
  intro bs cs h
  induction h with
  | nil => exact fun _ _ h => h
  | @cons b c bs cs hbc _ ih =>
    intro pre r hr
    have h1 := ih (pre ++ [c]) r (by simpa using hr)
    rw [show pre ++ [c] ++ bs = (pre ++ [c]) ++ bs from rfl, RecEval.mkApps_append,
      RecEval.mkApps_snoc] at h1
    rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp, RecEval.mkApps_append, RecEval.mkApps_snoc]
    refine evalS_mkApps_head (fun f' hf' => ?_) bs r h1
    obtain ⟨cv, hc, hcv, hf''⟩ := evalS_app_value hR hf'
    exact evalS_app_argM hf'' hcv (hbc cv hc)

/-- A fixpoint evaluates to itself only. -/
theorem evalS_fix_only {fl : WcbvFlags} {d : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : LBEvalS RNatS fl lenv (.fix d i) x) : x = .fix d i := by
  cases h with
  | atom => rfl

/-- A λ evaluates to itself only. -/
theorem evalS_lambda_only {fl : WcbvFlags} {n : BinderName} {b x : LBTerm}
    (h : LBEvalS RNatS fl lenv (.lambda n b) x) : x = .lambda n b := by
  cases h with
  | atom => rfl

/-- A spine has the head of its head. -/
theorem headOf_eq_of_mkApps {f t : LBTerm} {args : List LBTerm} (h : mkApps f args = t) :
    headOf f = headOf t := by
  rw [← h, headOf_mkApps]

/-- A spine equal to a fixpoint node has no arguments. -/
theorem mkApps_eq_fix {f : LBTerm} {args : List LBTerm} {d : List (@FixDef LBTerm)} {i : Nat}
    (h : mkApps f args = .fix d i) : args = [] ∧ f = .fix d i := by
  cases args using List.reverseRecOn with
  | nil => exact ⟨rfl, h⟩
  | append_singleton l x _ => rw [RecEval.mkApps_snoc] at h; cases h

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- The unfolding of the fixpoint of a block at the member `j`, with the minors' terms `ws`
substituted: a λ over the body of the member, whose recursive calls are the fixpoint
(the equation inside `evalS_recFIXM`). -/
theorem unfold_recFIXM {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    {j : Nat} {mem : RecMember} (hmem : members[j]? = some mem) :
    cunfoldFix (fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length) members)
      j = some (0, .lambda (binderNameOf (mem.binders.headD .anonymous))
        (innerS direct mem.indid npars mem.minors
          (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix (fixDefsM direct npars
            (fun gi _ => ws.getD gi .box) (callM members.length) members) m))) := by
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
  rw [cunfoldFix, hdj]
  simp only [Option.map_some]
  congr 2
  rw [substl_lambda]
  congr 1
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
    simp only [fixSubst, List.getElem_map, List.getElem_reverse, List.getElem_range,
      List.length_range, hlen]
    congr 1
    omega
  exact innerS_congr fun c hc' => by
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altGM, hH]
    congr 1
    unfold recAltSM
    congr 1
    congr 1
    refine List.map_congr_left fun ih hih => ?_
    show LBTerm.app _ _ = LBTerm.app _ _
    beta_reduce
    rw [hC _ _ ((hc _ hc').1.2 ih hih).2.1]

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **The inversion of `evalS_recFIXM`**: an evaluation of the fixpoint at the member `j`
applied to a value is one of the member's body at the value. -/
theorem evalS_recFIXM_inv {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    {j : Nat} {mem : RecMember} (hmem : members[j]? = some mem) {v r : LBTerm}
    (hv : LBEvalS RNatS defaultFlags lenv v v)
    (h : LBEvalS RNatS defaultFlags lenv (.app (.fix (fixDefsM direct npars
      (fun gi _ => ws.getD gi .box) (callM members.length) members) j) v) r) :
    LBEvalS RNatS defaultFlags lenv (innerSD direct mem.indid npars mem.minors
      (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix (fixDefsM direct npars
        (fun gi _ => ws.getD gi .box) (callM members.length) members) m) v) r := by
  set defs := fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length) members
    with hdefs
  have hunf := unfold_recFIXM hok hws hcl hmem
  rw [← hdefs] at hunf
  obtain ⟨-, hc⟩ := hok mem (List.mem_of_getElem? hmem)
  have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
  have hclm : ∀ m, closedn 0 (.fix defs m) = true := fun m => by
    simpa [closedn] using hcl
  have det : ∀ {x}, LBEvalS RNatS defaultFlags lenv v x → x = v := fun h' =>
    AsmNat.LBEvalD.deterministic h'.toD hv.toD
  cases h with
  | fix _ h1 h2 h3 h4 =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1)
    cases hfx
    obtain rfl := det h2
    rw [hunf] at h3
    cases h3
    simp only [mkApps] at h4
    cases h4 with
    | beta f1 _ f3 f4 =>
      cases evalS_lambda_only f1
      obtain rfl := det f3
      rwa [csubst0_innerSM _ _ _ _ _ _ (fun c _ => closedn_getDM hws c) (fun _ m => hclm m) hcs]
        at f4
    | box f1 => cases evalS_lambda_only f1
    | fix _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1)
      simp [headOf] at this
    | fixValue _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1)
      simp [headOf] at this
    | fix' g => cases g
    | construct _ _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1)
      simp [headOf] at this
    | appCong f1 f2 =>
      cases evalS_lambda_only f1
      simp [isLambdaT] at f2
    | axPartial f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1)
      simp [headOf] at this
    | axFull f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1)
      simp [headOf] at this
    | atom f1 => simp [lbAtom] at f1
  | fixValue _ h1 _ h3 h4 =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1)
    cases hfx
    rw [hunf] at h3
    cases h3
    simp at h4
  | fix' g => cases g
  | box h1 => cases evalS_fix_only h1
  | beta h1 => cases evalS_fix_only h1
  | construct _ _ h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1)
    simp [headOf] at this
  | appCong h1 h2 =>
    cases evalS_fix_only h1
    simp [isLambdaT, isFixApp, defaultFlags, headOf, isFixT] at h2
  | axPartial h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1)
    simp [headOf] at this
  | axFull h1 =>
    have := headOf_eq_of_mkApps (evalS_fix_only h1)
    simp [headOf] at this
  | atom h1 => simp [lbAtom] at h1

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **The inversion of `evalS_recFIXM` with sizes**: an evaluation of size `n` of the fixpoint at
the member `j` applied to `a` is one of the member's body at the value of `a`, of smaller size. -/
theorem evalSN_recFIXM_inv {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    {j : Nat} {mem : RecMember} (hmem : members[j]? = some mem) {a r : LBTerm} {n : Nat}
    (hR : Middle.LBoxNat.RGoodS lenv)
    (h : LBEvalSN RNatS defaultFlags lenv (.app (.fix (fixDefsM direct npars
      (fun gi _ => ws.getD gi .box) (callM members.length) members) j) a) r n) :
    ∃ v m, LBEvalS RNatS defaultFlags lenv a v ∧ m < n ∧
      LBEvalSN RNatS defaultFlags lenv (innerSD direct mem.indid npars mem.minors
      (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix (fixDefsM direct npars
        (fun gi _ => ws.getD gi .box) (callM members.length) members) m) v) r m := by
  set defs := fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length) members
    with hdefs
  have hunf := unfold_recFIXM hok hws hcl hmem
  rw [← hdefs] at hunf
  obtain ⟨-, hc⟩ := hok mem (List.mem_of_getElem? hmem)
  have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
  have hclm : ∀ m, closedn 0 (.fix defs m) = true := fun m => by
    simpa [closedn] using hcl
  cases h with
  | fix _ h1 h2 h3 h4 =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1.toS)
    cases hfx
    have hv := Middle.LBoxNat.evalS_idem hR h2.toS
    rw [hunf] at h3
    cases h3
    simp only [mkApps] at h4
    cases h4 with
    | beta f1 _ f3 f4 =>
      cases evalS_lambda_only f1.toS
      obtain rfl := AsmNat.LBEvalD.deterministic f3.toS.toD hv.toD
      rw [csubst0_innerSM _ _ _ _ _ _ (fun c _ => closedn_getDM hws c) (fun _ m => hclm m) hcs]
        at f4
      exact ⟨_, _, h2.toS, by omega, f4⟩
    | box f1 => cases evalS_lambda_only f1.toS
    | fix _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1.toS)
      simp [headOf] at this
    | fixValue _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1.toS)
      simp [headOf] at this
    | fix' g => cases g
    | construct _ _ f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1.toS)
      simp [headOf] at this
    | appCong f1 f2 =>
      cases evalS_lambda_only f1.toS
      simp [isLambdaT] at f2
    | axPartial f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1.toS)
      simp [headOf] at this
    | axFull f1 =>
      have := headOf_eq_of_mkApps (evalS_lambda_only f1.toS)
      simp [headOf] at this
    | atom f1 => simp [lbAtom] at f1
  | fixValue _ h1 _ h3 h4 =>
    obtain ⟨rfl, hfx⟩ := mkApps_eq_fix (evalS_fix_only h1.toS)
    cases hfx
    rw [hunf] at h3
    cases h3
    simp at h4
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

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **An alternative of the fixpoint with the minors' values, transferred to the substituted
minors**: the selected alternative is the minor applied to the fields and to the recursive calls
(`substl_recAltSM`). Each call has a smaller derivation (`LBEvalSN.mkApps_arg`), so the induction
hypothesis `IH` of a strong induction on sizes carries it over; the minor's term evaluates to its
value at the head (`evalS_mkApps_head`). -/
theorem alt_transferS (hR : Middle.LBoxNat.RGoodS lenv) {Hv Hw : LBTerm}
    {fixV fixW : Nat → LBTerm} {us : List LBTerm} {ihs : List RecIH} {r : LBTerm} {k : Nat}
    (hHvc : closedn 0 Hv = true) (hHwc : closedn 0 Hw = true)
    (hfV : ∀ m, closedn 0 (fixV m) = true) (hfW : ∀ m, closedn 0 (fixW m) = true)
    (hus : ∀ u ∈ us, closedn 0 u = true) (hih : ∀ h ∈ ihs, h.field < us.length)
    (hHw : LBEvalS RNatS defaultFlags lenv Hw Hv) (hHv : LBEvalS RNatS defaultFlags lenv Hv Hv)
    (IH : ∀ m a x k', k' < k → closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (fixV m) a) x k' →
      LBEvalS RNatS defaultFlags lenv (.app (fixW m) a) x)
    (h : LBEvalSN RNatS defaultFlags lenv (substl us.reverse (recAltSM Hv us.length fixV ihs)) r k) :
    LBEvalS RNatS defaultFlags lenv (substl us.reverse (recAltSM Hw us.length fixW ihs)) r := by
  rw [substl_recAltSM hHvc hfV hus ihs hih] at h
  rw [substl_recAltSM hHwc hfW hus ihs hih]
  have hcalls : List.Forall₂ (fun b c => ∀ x, LBEvalS RNatS defaultFlags lenv c x →
      LBEvalS RNatS defaultFlags lenv b x)
      (ihs.map fun h => .app (fixW h.member) (us.getD h.field .box))
      (ihs.map fun h => .app (fixV h.member) (us.getD h.field .box)) := by
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    intro x hx
    have hmem : LBTerm.app (fixV (ihs[i]'(by simpa using h1)).member)
        (us.getD (ihs[i]'(by simpa using h1)).field .box) ∈
        us ++ ihs.map fun h => .app (fixV h.member) (us.getD h.field .box) :=
      List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    obtain ⟨x', k', hk', hx'⟩ := h.mkApps_arg _ hmem
    obtain rfl := AsmNat.LBEvalD.deterministic hx.toD hx'.toS.toD
    have hcl : closedn 0 (us.getD (ihs[i]'(by simpa using h1)).field .box) = true := by
      rw [List.getD_eq_getElem?_getD]
      cases hg : us[(ihs[i]'(by simpa using h1)).field]? with
      | none => rfl
      | some u => exact hus u (List.mem_of_getElem? hg)
    exact IH _ _ _ _ hk' hcl hx'
  have h1 := evalS_spine_replace hR hcalls us r h.toS
  exact evalS_mkApps_head (fun f' hf' => by
    obtain rfl := AsmNat.LBEvalD.deterministic hf'.toD hHv.toD
    exact hHw) _ r h1

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **The `case` of a member's body on a constructor value, transferred**: the `iota` step selects
the same alternative on both sides, and `alt_transferS` carries its evaluation over. -/
theorem case_transferS (hR : Middle.LBoxNat.RGoodS lenv) {ind : InductiveId} {pars c : Nat}
    {xargs : List LBTerm} {cs : List (Nat × RecMinor × ConstructorArgMask)}
    {Hv Hw fixV fixW : Nat → Nat → LBTerm} {r : LBTerm} {k : Nat}
    (hv : LBEvalS RNatS defaultFlags lenv (mkApps (.construct ind c List.nil) xargs)
      (mkApps (.construct ind c List.nil) xargs))
    (hHvc : ∀ gi B, closedn 0 (Hv gi B) = true) (hHwc : ∀ gi B, closedn 0 (Hw gi B) = true)
    (hHw : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hw gi B) (Hv gi B))
    (hHv : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hv gi B) (Hv gi B))
    (hfV : ∀ B m, closedn 0 (fixV B m) = true) (hfW : ∀ B m, closedn 0 (fixW B m) = true)
    (hcs : ∀ x ∈ cs, ∀ h ∈ x.2.1.ihs, h.field < x.2.1.fields.length)
    (hxc : ∀ u ∈ xargs, closedn 0 u = true)
    (IH : ∀ B m a x k', k' < k → closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (fixV B m) a) x k' →
      LBEvalS RNatS defaultFlags lenv (.app (fixW B m) a) x)
    (h : LBEvalSN RNatS defaultFlags lenv
      (.case (ind, pars) (mkApps (.construct ind c List.nil) xargs) (cs.map (altGM Hv fixV))) r k) :
    LBEvalS RNatS defaultFlags lenv
      (.case (ind, pars) (mkApps (.construct ind c List.nil) xargs) (cs.map (altGM Hw fixW))) r := by
  cases h with
  | iota hb h1 h2 h3 h4 h5 h6 =>
    have e := AsmNat.LBEvalD.deterministic h1.toS.toD hv.toD
    have hh := congrArg headOf e
    simp only [headOf_mkApps, headOf] at hh
    obtain ⟨-, hc, -⟩ := LBTerm.construct.inj hh
    subst hc
    have hxa := (SimInd.mkApps_construct_inj e).symm
    subst hxa
    rw [List.getElem?_map] at h3
    obtain ⟨⟨gi, mi, mask⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h3
    simp only [altGM, length_altNames] at h5 h6 ⊢
    have hB : (xargs.drop pars).length = mi.fields.length := h5
    unfold iotaRed at h6
    rw [← hB] at h6
    have hus : ∀ u ∈ xargs.drop pars, closedn 0 u = true :=
      fun u hu => hxc u (List.mem_of_mem_drop hu)
    have hih : ∀ h ∈ mi.ihs, h.field < (xargs.drop pars).length := fun h' hh' => by
      rw [hB]; exact hcs _ (List.mem_of_getElem? hx) h' hh'
    have h7 := alt_transferS hR (hHvc gi _) (hHwc gi _) (hfV _) (hfW _) hus hih (hHw gi _) (hHv gi _)
      (fun m a x k' hk' => IH _ m a x k' (by omega)) h6
    refine LBEvalS.iota hb hv h2 (by rw [List.getElem?_map, hx]; rfl) h4
      (by simp only [altGM, length_altNames]; exact h5) ?_
    unfold iotaRed
    simp only [altGM]
    rw [← hB]
    exact h7
  | iotaSing _ h1 =>
    have e := AsmNat.LBEvalD.deterministic h1.toS.toD hv.toD
    exact absurd e.symm SimInd.mkApps_construct_ne_box
  | atom h1 => simp [lbAtom] at h1

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **The `case` of a member's body on `□`, transferred**: the rule `iotaSing` takes the single
alternative at `□` for every field, and `alt_transferS` carries its evaluation over. -/
theorem caseBox_transferS (hR : Middle.LBoxNat.RGoodS lenv) {ind : InductiveId} {pars : Nat}
    {d : LBTerm} {cs : List (Nat × RecMinor × ConstructorArgMask)}
    {Hv Hw fixV fixW : Nat → Nat → LBTerm} {r : LBTerm} {k : Nat}
    (hd : LBEvalS RNatS defaultFlags lenv d .box)
    (hHvc : ∀ gi B, closedn 0 (Hv gi B) = true) (hHwc : ∀ gi B, closedn 0 (Hw gi B) = true)
    (hHw : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hw gi B) (Hv gi B))
    (hHv : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hv gi B) (Hv gi B))
    (hfV : ∀ B m, closedn 0 (fixV B m) = true) (hfW : ∀ B m, closedn 0 (fixW B m) = true)
    (hcs : ∀ x ∈ cs, ∀ h ∈ x.2.1.ihs, h.field < x.2.1.fields.length)
    (IH : ∀ B m a x k', k' < k → closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (fixV B m) a) x k' →
      LBEvalS RNatS defaultFlags lenv (.app (fixW B m) a) x)
    (h : LBEvalSN RNatS defaultFlags lenv (.case (ind, pars) d (cs.map (altGM Hv fixV))) r k) :
    LBEvalS RNatS defaultFlags lenv (.case (ind, pars) d (cs.map (altGM Hw fixW))) r := by
  cases h with
  | iota _ h1 =>
    have e := AsmNat.LBEvalD.deterministic h1.toS.toD hd.toD
    exact absurd e SimInd.mkApps_construct_ne_box
  | iotaSing hb h1 h2 h3 h4 =>
    rename_i n1 n2
    obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
      match cs, h3 with
      | [c0], _ => exact ⟨c0, rfl⟩
    obtain ⟨gi, mi, mask⟩ := c0
    simp only [List.map_cons, List.map_nil, altGM, List.cons.injEq, Prod.mk.injEq, and_true]
      at h3
    obtain ⟨rfl, rfl⟩ := h3
    rw [length_altNames] at h4
    have hus : ∀ u ∈ List.replicate mi.fields.length LBTerm.box, closedn 0 u = true :=
      fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl
    have hih : ∀ h ∈ mi.ihs, h.field < (List.replicate mi.fields.length LBTerm.box).length :=
      fun h' hh' => by rw [List.length_replicate]; exact hcs _ (List.mem_singleton_self _) h' hh'
    have h7 := alt_transferS (us := List.replicate mi.fields.length LBTerm.box) (k := n2) hR (hHvc gi _)
      (hHwc gi _) (hfV _) (hfW _) hus hih (hHw gi _) (hHv gi _)
      (fun m a x k' hk' => IH _ m a x k' (by omega))
      (by rw [List.reverse_replicate, List.length_replicate]; exact h4)
    rw [List.reverse_replicate, List.length_replicate] at h7
    refine LBEvalS.iotaSing hb h1.toS h2 rfl ?_
    rw [length_altNames]
    exact h7
  | atom h1 => simp [lbAtom] at h1

open TargetSubst TargetLift RecEval in
/-- **The inversion of `evalS_lams_boxes`, with sizes**: an evaluation of a λ-chain applied to `□`
for each binder is one of the body with `□` substituted, no larger. -/
theorem evalSN_lams_boxes_inv {fl : WcbvFlags} :
    ∀ (xs : List BinderName) (b r : LBTerm) (n : Nat),
      LBEvalSN RNatS fl lenv (mkApps (xs.foldr .lambda b) (List.replicate xs.length .box)) r n →
      ∃ m, m ≤ n ∧ LBEvalSN RNatS fl lenv (substl (List.replicate xs.length .box) b) r m
  | List.nil, b, r, n, h => ⟨n, Nat.le_refl _, h⟩
  | x :: xs, b, r, n, h => by
    change LBEvalSN RNatS fl lenv (mkApps (.app (.lambda x (xs.foldr .lambda b)) .box)
      (List.replicate xs.length .box)) r n at h
    obtain ⟨n1, hn1, h1⟩ := LBEvalSN.mkApps_head (Y := csubst .box 0 (xs.foldr .lambda b))
      (fun f' k hf => hf.beta_box_inv) _ r n h
    rw [csubst_foldr_lambda' .box xs 0 b, Nat.zero_add] at h1
    obtain ⟨m, hm, h2⟩ := evalSN_lams_boxes_inv xs _ r n1 h1
    refine ⟨m, by omega, ?_⟩
    have hb : ∀ g ∈ List.replicate xs.length LBTerm.box, closedn 0 g = true := fun g hg => by
      rw [List.eq_of_mem_replicate hg]; rfl
    have : substl (List.replicate (xs.length + 1) .box) b =
        substl (List.replicate xs.length .box) (csubst .box xs.length b) := by
      rw [List.replicate_succ', substl, List.foldl_append]
      show csubst .box 0 (substl (List.replicate xs.length .box) b) = _
      rw [csubst_substl rfl _ b hb, List.length_replicate]
    rw [List.length_cons, this]
    exact h2

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **The direct form of a member's body, transferred**: the alternative applied to `□` for each
field (`innerSD` at `direct` and one constructor) evaluates like its body with `□` substituted
(`evalSN_lams_boxes_inv`, `evalS_lams_boxes`), and `alt_transferS` carries that over. -/
theorem direct_transferS (hR : Middle.LBoxNat.RGoodS lenv) {indid : InductiveId} {npars : Nat}
    {gi : Nat} {mi : RecMinor} {mask : ConstructorArgMask} {d : LBTerm}
    {Hv Hw fixV fixW : Nat → Nat → LBTerm} {r : LBTerm} {k : Nat}
    (hHvc : ∀ gi B, closedn 0 (Hv gi B) = true) (hHwc : ∀ gi B, closedn 0 (Hw gi B) = true)
    (hHw : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hw gi B) (Hv gi B))
    (hHv : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hv gi B) (Hv gi B))
    (hfV : ∀ B m, closedn 0 (fixV B m) = true) (hfW : ∀ B m, closedn 0 (fixW B m) = true)
    (hih : ∀ h ∈ mi.ihs, h.field < mi.fields.length)
    (IH : ∀ B m a x k', k' < k → closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (fixV B m) a) x k' →
      LBEvalS RNatS defaultFlags lenv (.app (fixW B m) a) x)
    (h : LBEvalSN RNatS defaultFlags lenv
      (innerSD true indid npars (List.cons (gi, mi, mask) List.nil) (altGM Hv fixV) d) r k) :
    LBEvalS RNatS defaultFlags lenv
      (innerSD true indid npars (List.cons (gi, mi, mask) List.nil) (altGM Hw fixW) d) r := by
  simp only [innerSD, altGM] at h ⊢
  rw [foldl_app_eq_mkApps] at h ⊢
  obtain ⟨m, hm, h1⟩ := evalSN_lams_boxes_inv _ _ r k h
  rw [length_altNames] at h1 ⊢
  have hus : ∀ u ∈ List.replicate mi.fields.length LBTerm.box, closedn 0 u = true :=
    fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl
  have hih' : ∀ h ∈ mi.ihs, h.field < (List.replicate mi.fields.length LBTerm.box).length :=
    fun h' hh' => by rw [List.length_replicate]; exact hih h' hh'
  have h7 := alt_transferS (us := List.replicate mi.fields.length LBTerm.box) (k := m) hR
    (hHvc gi _) (hHwc gi _) (hfV _) (hfW _) hus hih' (hHw gi _) (hHv gi _)
    (fun m' a x k' hk' => IH _ m' a x k' (by omega))
    (by rw [List.reverse_replicate, List.length_replicate]; exact h1)
  rw [List.reverse_replicate, List.length_replicate] at h7
  have h8 := evalS_lams_boxes (altNames mi)
    (recAltSM (Hw gi mi.fields.length) mi.fields.length (fixW mi.fields.length) mi.ihs) r (by
    simp only [recAltSM, headOf_mkApps]
    exact closedn_headOf (hHwc gi _)) (by rw [length_altNames]; exact h7)
  rw [length_altNames] at h8
  exact h8

open TargetSubst TargetLift RecEval RecFix SimRec MutFrag in
/-- **A member's body on a value, transferred**: the direct form (`direct_transferS`), or a `case`
whose scrutinee, a value, is a constructor application (`case_transferS`) or `□`
(`caseBox_transferS`). -/
theorem innerSD_transferS (hR : Middle.LBoxNat.RGoodS lenv) {direct : Bool} {indid : InductiveId}
    {npars : Nat} {cs : List (Nat × RecMinor × ConstructorArgMask)} {v : LBTerm}
    {Hv Hw fixV fixW : Nat → Nat → LBTerm} {r : LBTerm} {k : Nat}
    (hv : LBEvalS RNatS defaultFlags lenv v v) (hvc : closedn 0 v = true)
    (hHvc : ∀ gi B, closedn 0 (Hv gi B) = true) (hHwc : ∀ gi B, closedn 0 (Hw gi B) = true)
    (hHw : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hw gi B) (Hv gi B))
    (hHv : ∀ gi B, LBEvalS RNatS defaultFlags lenv (Hv gi B) (Hv gi B))
    (hfV : ∀ B m, closedn 0 (fixV B m) = true) (hfW : ∀ B m, closedn 0 (fixW B m) = true)
    (hcs : ∀ x ∈ cs, ∀ h ∈ x.2.1.ihs, h.field < x.2.1.fields.length)
    (IH : ∀ B m a x k', k' < k → closedn 0 a = true →
      LBEvalSN RNatS defaultFlags lenv (.app (fixV B m) a) x k' →
      LBEvalS RNatS defaultFlags lenv (.app (fixW B m) a) x)
    (h : LBEvalSN RNatS defaultFlags lenv (innerSD direct indid npars cs (altGM Hv fixV) v) r k) :
    LBEvalS RNatS defaultFlags lenv (innerSD direct indid npars cs (altGM Hw fixW) v) r := by
  by_cases hd : direct = true ∧ cs.length = 1
  · obtain ⟨rfl, hl⟩ := hd
    obtain ⟨⟨gi, mi, mask⟩, rfl⟩ := List.length_eq_one_iff.1 hl
    exact direct_transferS hR hHvc hHwc hHw hHv hfV hfW
      (hcs _ (List.mem_singleton_self _)) IH h
  · have hcase : ∀ (alt : Nat × RecMinor × ConstructorArgMask → List BinderName × LBTerm),
        innerSD direct indid npars cs alt v = .case (indid, npars) v (cs.map alt) := by
      intro alt
      unfold innerSD
      split
      · rename_i c
        exact absurd ⟨rfl, rfl⟩ hd
      · rfl
    rw [hcase] at h ⊢
    cases h with
    | iota hb h1 h2 h3 h4 h5 h6 =>
      have e := AsmNat.LBEvalD.deterministic hv.toD h1.toS.toD
      subst e
      refine case_transferS hR hv hHvc hHwc hHw hHv hfV hfW hcs ?_ IH
        (.iota hb h1 h2 h3 h4 h5 h6)
      intro u hu
      have := hvc
      rw [RecLam.closedn_mkApps] at this
      exact this.2 u hu
    | iotaSing hb h1 h2 h3 h4 =>
      exact caseBox_transferS hR h1.toS hHvc hHwc hHw hHv hfV hfW hcs IH
        (.iotaSing hb h1 h2 h3 h4)
    | atom h1 => simp [lbAtom] at h1

/-- **`RecFixSubstS` without recursors**: in a source environment without declarations no
recursor has a fixpoint (`RecFixOf` reads the major inductive's declaration), so the field holds
there. It is the only inhabitant given; one at an environment with a recursor needs the proof of
the field. -/
theorem recFixSubstS_nil {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    (ax : ConstantInfo → Bool) (pre : ConstantInfo → Option Lean.Expr) :
    RecFixSubstS E B ⟨List.nil, ax, pre⟩ lenv := by
  intro rv us minors F ws ws' hRF
  obtain ⟨_, _, _, _, _, ivT, _, _, _, _, _, _, _, hT, _⟩ := hRF
  simp [findDecl] at hT

/-- **`RecFixSubstS` at minors that are values**: when every substituted term evaluates to itself,
its value is itself (determinism), and the two fixpoints are equal. The field is needed only for
minors whose erasures are not values. -/
theorem recFixSubstS_of_self {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {rv : RecursorVal} {us : List Level} {minors : List RecMinor} {F : LBTerm}
    {ws ws' : List LBTerm} (_hRF : RecFixOf E B σ rv us minors F) (hl : ws.length = ws'.length)
    (hev : ∀ (i : Nat) w w', ws[i]? = some w → ws'[i]? = some w' →
      LBEvalS RNatS defaultFlags lenv w w')
    (hself : ∀ w ∈ ws, LBEvalS RNatS defaultFlags lenv w w) (a r : LBTerm)
    (h : LBEvalS RNatS defaultFlags lenv (.app (substl ws'.reverse F) a) r) :
    LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) a) r := by
  have hws : ws = ws' := by
    apply List.ext_getElem?
    intro i
    cases h1 : ws[i]? with
    | none =>
      have : ws.length ≤ i := List.getElem?_eq_none_iff.1 h1
      exact (List.getElem?_eq_none_iff.2 (by omega)).symm
    | some w =>
      have hi : i < ws'.length := by
        have := (List.getElem?_eq_some_iff.1 h1).1; omega
      obtain ⟨w', h2⟩ : ∃ w', ws'[i]? = some w' := ⟨_, List.getElem?_eq_getElem hi⟩
      rw [h2]
      exact congrArg some (AsmNat.LBEvalD.deterministic
        (hself w (List.mem_of_getElem? h1)).toD (hev i w w' h1 h2).toD)
  subst hws
  exact h

end EraseProof.Machine.Rec
