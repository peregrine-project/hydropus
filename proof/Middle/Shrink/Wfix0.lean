import Middle.Shrink.Fun
import LcnfProof.PassB5.GuardedRepr0

/-!
# Shrinking preserves `G0.wfix`

`G0.wfix` (`LcnfProof/PassB5/GuardedRepr0.lean`, a condition of the bridge
`lbeval_to_evalEnv`): every fixpoint definition with a positive `principalArgIdx` begins with at
least `principalArgIdx + 1` λs. Lifting and `subst` keep it (`wfix0_lbLift`, `wfix0_subst`), and `Sim`
keeps it when the bodies of the environment have it (`Sim.wfix0`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift LcnfProof.LBEnv.G0

namespace Middle

theorem lamsAtLeast0_lbLift (n : Nat) : ∀ (r : Nat) (b : LBTerm) (k : Nat),
    lamsAtLeast r (lbLift n k b) = lamsAtLeast r b
  | 0, b, k => by
    cases b with
    | bvar m => simp only [lbLift]; split <;> rfl
    | _ => rfl
  | r + 1, b, k => by
    cases b with
    | lambda na b => simp only [lbLift, lamsAtLeast]; exact lamsAtLeast0_lbLift n r b (k + 1)
    | bvar m => simp only [lbLift]; split <;> rfl
    | _ => rfl

theorem lamsAtLeast0_subst (v : LBTerm) : ∀ (r : Nat) (b : LBTerm) (j : Nat),
    lamsAtLeast r b = true → lamsAtLeast r (subst v j b) = true
  | 0, b, j, h => by cases b <;> first | rfl | simp [lamsAtLeast] at h
  | r + 1, b, j, h => by
    cases b with
    | lambda na b =>
      simp only [subst, lamsAtLeast] at h ⊢; exact lamsAtLeast0_subst v r b (j + 1) h
    | _ => simp [lamsAtLeast] at h

theorem or_lams0_subst (v : LBTerm) (r : Nat) (b : LBTerm) (j : Nat)
    (h : (r == 0 || lamsAtLeast r b) = true) : (r == 0 || lamsAtLeast r (subst v j b)) = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp [h]
  · simp [lamsAtLeast0_subst v r b j h]

mutual
theorem wfix0_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), wfix (lbLift n k t) = wfix t
  | .box, _ => rfl
  | .bvar m, k => by simp only [lbLift]; split <;> rfl
  | .fvar _, _ => rfl
  | .lambda _ b, k => by simp only [lbLift, wfix, wfix0_lbLift n b (k + 1)]
  | .letIn _ b b', k => by simp only [lbLift, wfix, wfix0_lbLift n b k, wfix0_lbLift n b' (k + 1)]
  | .app f a, k => by simp only [lbLift, wfix, wfix0_lbLift n f k, wfix0_lbLift n a k]
  | .const _, _ => rfl
  | .construct _ _ as, k => by simp only [lbLift, wfix, wfix0L_lbLift n as k]
  | .case _ c bs, k => by simp only [lbLift, wfix, wfix0_lbLift n c k, wfix0B_lbLift n bs k]
  | .proj _ c, k => by simp only [lbLift, wfix, wfix0_lbLift n c k]
  | .fix ds _, k => by simp only [lbLift, wfix, wfix0D_lbLift n ds (k + ds.length)]
  | .prim _, _ => rfl
theorem wfix0L_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), wfixL (lbLiftL n k as) = wfixL as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, wfixL, wfix0_lbLift n a k, wfix0L_lbLift n as k]
theorem wfix0B_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    wfixB (lbLiftB n k bs) = wfixB bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, wfixB, wfix0_lbLift n b (k + ns.length), wfix0B_lbLift n bs k]
theorem wfix0D_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    wfixD (lbLiftD n k ds) = wfixD ds
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, k => by
    simp only [lbLiftD, wfixD, wfix0_lbLift n b k, wfix0D_lbLift n ds k, lamsAtLeast0_lbLift n r b k]
end

mutual
theorem wfix0_subst {v : LBTerm} (hv : wfix v = true) : ∀ (t : LBTerm) (j : Nat), wfix t = true →
    wfix (subst v j t) = true
  | .box, _, _ => rfl
  | .bvar m, j, _ => by
    simp only [subst]
    split
    · rw [wfix0_lbLift]; exact hv
    · split <;> rfl
  | .fvar _, _, _ => rfl
  | .lambda _ b, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix0_subst hv b (j + 1) h
  | .letIn _ b b', j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix0_subst hv b j h.1, wfix0_subst hv b' (j + 1) h.2⟩
  | .app f a, j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix0_subst hv f j h.1, wfix0_subst hv a j h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix0L_substL hv as j h
  | .case _ c bs, j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix0_subst hv c j h.1, wfix0B_substB hv bs j h.2⟩
  | .proj _ c, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix0_subst hv c j h
  | .fix ds _, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix0D_substD hv ds _ h
  | .prim _, _, _ => rfl
theorem wfix0L_substL {v : LBTerm} (hv : wfix v = true) : ∀ (as : List LBTerm) (j : Nat),
    wfixL as = true → wfixL (substL v j as) = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [wfixL, Bool.and_eq_true] at h; simp only [substL, wfixL, Bool.and_eq_true]
    exact ⟨wfix0_subst hv a j h.1, wfix0L_substL hv as j h.2⟩
theorem wfix0B_substB {v : LBTerm} (hv : wfix v = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), wfixB bs = true →
      wfixB (substB v j bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, j, h => by
    simp only [wfixB, Bool.and_eq_true] at h; simp only [substB, wfixB, Bool.and_eq_true]
    exact ⟨wfix0_subst hv b _ h.1, wfix0B_substB hv bs j h.2⟩
theorem wfix0D_substD {v : LBTerm} (hv : wfix v = true) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    wfixD ds = true → wfixD (substD v j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, r⟩ :: ds, j, h => by
    simp only [wfixD, Bool.and_eq_true] at h; simp only [substD, wfixD, Bool.and_eq_true]
    exact ⟨⟨or_lams0_subst v r b j h.1.1, wfix0_subst hv b j h.1.2⟩, wfix0D_substD hv ds j h.2⟩
end

variable {lenv : GlobalDeclarations}

theorem lamsAtLeast0_sim : ∀ (r : Nat) {b b' : LBTerm}, Sim lenv b b' → lamsAtLeast r b = true →
    lamsAtLeast r b' = true
  | r, b, b', hs, h => by
    cases b with
    | lambda na b0 =>
      obtain ⟨b0', rfl, hs'⟩ := sim_lambda_inv hs
      cases r with
      | zero => rfl
      | succ r => simp only [lamsAtLeast] at h ⊢; exact lamsAtLeast0_sim r hs' h
    | _ => cases r <;> simp [lamsAtLeast] at h

theorem or_lams0_sim (r : Nat) {b b' : LBTerm} (hs : Sim lenv b b')
    (h : (r == 0 || lamsAtLeast r b) = true) : (r == 0 || lamsAtLeast r b') = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp [h]
  · simp [lamsAtLeast0_sim r hs h]

mutual
/-- **`Sim` keeps `wfix`**, when the bodies of the environment have it. -/
theorem Sim.wfix0 (hw : LenvWfix lenv) {t t' : LBTerm} :
    Sim lenv t t' → LcnfProof.LBEnv.G0.wfix t = true → LcnfProof.LBEnv.G0.wfix t' = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda hb, h => by
    simp only [LcnfProof.LBEnv.G0.wfix] at h ⊢; exact Sim.wfix0 hw hb h
  | .letIn hb hc, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix0 hw hb h.1, Sim.wfix0 hw hc h.2⟩
  | .app hf ha, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix0 hw hf h.1, Sim.wfix0 hw ha h.2⟩
  | .const _, h => h
  | .construct has, h => by
    simp only [LcnfProof.LBEnv.G0.wfix] at h ⊢; exact SimL.wfix0 hw has h
  | .case hd hbs, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix0 hw hd h.1, SimB.wfix0 hw hbs h.2⟩
  | .proj hd, h => by
    simp only [LcnfProof.LBEnv.G0.wfix] at h ⊢; exact Sim.wfix0 hw hd h
  | .fix hds, h => by
    simp only [LcnfProof.LBEnv.G0.wfix] at h ⊢; exact SimD.wfix0 hw hds h
  | .prim _, h => h
  | .inline hl hb hs _, _ => Sim.wfix0 hw hs (hw _ _ _ hl hb)
  | .betaLet hf ha, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h ⊢
    have := Sim.wfix0 hw hf h.1
    simp only [LcnfProof.LBEnv.G0.wfix] at this
    exact ⟨Sim.wfix0 hw ha h.2, this⟩
  | .betaSubst hf ha _, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h
    have := Sim.wfix0 hw hf h.1
    simp only [LcnfProof.LBEnv.G0.wfix] at this
    exact wfix0_subst (Sim.wfix0 hw ha h.2) _ 0 this
  | .letSubst _ hb hc, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h
    exact wfix0_subst (Sim.wfix0 hw hb h.1) _ 0 (Sim.wfix0 hw hc h.2)
  | .letDead _ hc, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h
    rw [← subst_closed (v := .box) rfl]
    exact wfix0_subst rfl _ 0 (Sim.wfix0 hw hc h.2)
  | .caseCtor _ hbs hbr, h => by
    simp only [LcnfProof.LBEnv.G0.wfix, Bool.and_eq_true] at h
    exact wfixB_get (SimB.wfix0 hw hbs h.2) hbr
theorem SimL.wfix0 (hw : LenvWfix lenv) {as as' : List LBTerm} :
    SimL lenv as as' → wfixL as = true → wfixL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [wfixL, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix0 hw ha h.1, SimL.wfix0 hw has h.2⟩
theorem SimB.wfix0 (hw : LenvWfix lenv) {bs bs' : List (List BinderName × LBTerm)} :
    SimB lenv bs bs' → wfixB bs = true → wfixB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [wfixB, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix0 hw hb h.1, SimB.wfix0 hw hbs h.2⟩
theorem SimD.wfix0 (hw : LenvWfix lenv) {ds ds' : List (@FixDef LBTerm)} :
    SimD lenv ds ds' → wfixD ds = true → wfixD ds' = true
  | .nil, h => h
  | @SimD.cons _ _ _ _ r _ _ hb hds, h => by
    simp only [wfixD, Bool.and_eq_true] at h ⊢
    exact ⟨⟨or_lams0_sim r hb h.1.1, Sim.wfix0 hw hb h.1.2⟩, SimD.wfix0 hw hds h.2⟩
end

/-- A round keeps `wfix` of the term and of the bodies. -/
theorem shrRound_wfix0 (cfg : Cfg) {p : GlobalDeclarations × LBTerm} (hw : LenvWfix p.1)
    (ht : LcnfProof.LBEnv.G0.wfix p.2 = true) :
    LenvWfix (shrRound cfg p).1 ∧ LcnfProof.LBEnv.G0.wfix (shrRound cfg p).2 = true := by
  refine ⟨?_, Sim.wfix0 hw (shr_sim cfg p.2) ht⟩
  intro kn cb b hl hb
  unfold lookupConst at hl
  simp only [shrRound] at hl
  rw [find?_shrEnv] at hl
  cases h : p.1.find? (·.1 == kn) with
  | none => rw [h] at hl; cases hl
  | some d =>
    rw [h] at hl
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => cases hl
    | constantDecl cb0 =>
      obtain ⟨body⟩ := cb0
      cases body with
      | none => cases hl; cases hb
      | some b0 =>
        simp only [Option.map_some, shrDecl, Option.some.injEq] at hl
        subst hl
        cases hb
        have hl0 : lookupConst p.1 kn = some ⟨some b0⟩ := by
          unfold lookupConst; rw [h]
        exact Sim.wfix0 hw (shr_sim cfg b0) (hw _ _ _ hl0 rfl)

/-- **`n` rounds keep `wfix`** of the term and of the bodies. -/
theorem shrIter_wfix0 (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm},
    LenvWfix p.1 → LcnfProof.LBEnv.G0.wfix p.2 = true →
    LenvWfix (shrIter cfg n p).1 ∧ LcnfProof.LBEnv.G0.wfix (shrIter cfg n p).2 = true
  | 0, _, hw, ht => ⟨hw, ht⟩
  | n + 1, _, hw, ht => by
    obtain ⟨h1, h2⟩ := shrRound_wfix0 cfg hw ht
    exact shrIter_wfix0 cfg n h1 h2

end Middle
