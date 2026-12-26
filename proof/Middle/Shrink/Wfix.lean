import Middle.Shrink.Fun
import LcnfProof.LBEnv.GuardedRepr

/-!
# Shrinking preserves `wfix`

`wfix` (`LcnfProof/LBEnv/GuardedRepr.lean`, a condition of `envCheck`): every fixpoint definition
begins with at least `principalArgIdx + 1` λs. Lifting and `subst` keep it (`wfix_lbLift`,
`wfix_subst`), `Sim` keeps it when the bodies of the environment have it (`Sim.wfix`), and so do
the shrink function and its rounds (`shrIter_wfix`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift LcnfProof.LBEnv

namespace Middle

theorem lamsAtLeast_lbLift (n : Nat) : ∀ (r : Nat) (b : LBTerm) (k : Nat),
    lamsAtLeast r (lbLift n k b) = lamsAtLeast r b
  | 0, b, k => by
    cases b with
    | bvar m => simp only [lbLift]; split <;> rfl
    | _ => rfl
  | r + 1, b, k => by
    cases b with
    | lambda na b => simp only [lbLift, lamsAtLeast]; exact lamsAtLeast_lbLift n r b (k + 1)
    | bvar m => simp only [lbLift]; split <;> rfl
    | _ => rfl

theorem lamsAtLeast_subst (v : LBTerm) : ∀ (r : Nat) (b : LBTerm) (j : Nat),
    lamsAtLeast r b = true → lamsAtLeast r (subst v j b) = true
  | 0, b, j, h => by cases b <;> first | rfl | simp [lamsAtLeast] at h
  | r + 1, b, j, h => by
    cases b with
    | lambda na b =>
      simp only [subst, lamsAtLeast] at h ⊢; exact lamsAtLeast_subst v r b (j + 1) h
    | _ => simp [lamsAtLeast] at h

mutual
theorem wfix_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), wfix (lbLift n k t) = wfix t
  | .box, _ => rfl
  | .bvar m, k => by simp only [lbLift]; split <;> rfl
  | .fvar _, _ => rfl
  | .lambda _ b, k => by simp only [lbLift, wfix, wfix_lbLift n b (k + 1)]
  | .letIn _ b b', k => by simp only [lbLift, wfix, wfix_lbLift n b k, wfix_lbLift n b' (k + 1)]
  | .app f a, k => by simp only [lbLift, wfix, wfix_lbLift n f k, wfix_lbLift n a k]
  | .const _, _ => rfl
  | .construct _ _ as, k => by simp only [lbLift, wfix, wfixL_lbLift n as k]
  | .case _ c bs, k => by simp only [lbLift, wfix, wfix_lbLift n c k, wfixB_lbLift n bs k]
  | .proj _ c, k => by simp only [lbLift, wfix, wfix_lbLift n c k]
  | .fix ds _, k => by simp only [lbLift, wfix, wfixD_lbLift n ds (k + ds.length)]
  | .prim _, _ => rfl
theorem wfixL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), wfixL (lbLiftL n k as) = wfixL as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, wfixL, wfix_lbLift n a k, wfixL_lbLift n as k]
theorem wfixB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    wfixB (lbLiftB n k bs) = wfixB bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, wfixB, wfix_lbLift n b (k + ns.length), wfixB_lbLift n bs k]
theorem wfixD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    wfixD (lbLiftD n k ds) = wfixD ds
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, k => by
    simp only [lbLiftD, wfixD, wfix_lbLift n b k, wfixD_lbLift n ds k, lamsAtLeast_lbLift n r b k]
end

mutual
theorem wfix_subst {v : LBTerm} (hv : wfix v = true) : ∀ (t : LBTerm) (j : Nat), wfix t = true →
    wfix (subst v j t) = true
  | .box, _, _ => rfl
  | .bvar m, j, _ => by
    simp only [subst]
    split
    · rw [wfix_lbLift]; exact hv
    · split <;> rfl
  | .fvar _, _, _ => rfl
  | .lambda _ b, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix_subst hv b (j + 1) h
  | .letIn _ b b', j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix_subst hv b j h.1, wfix_subst hv b' (j + 1) h.2⟩
  | .app f a, j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix_subst hv f j h.1, wfix_subst hv a j h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfixL_substL hv as j h
  | .case _ c bs, j, h => by
    simp only [wfix, Bool.and_eq_true] at h; simp only [subst, wfix, Bool.and_eq_true]
    exact ⟨wfix_subst hv c j h.1, wfixB_substB hv bs j h.2⟩
  | .proj _ c, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfix_subst hv c j h
  | .fix ds _, j, h => by
    simp only [wfix] at h; simp only [subst, wfix]; exact wfixD_substD hv ds _ h
  | .prim _, _, _ => rfl
theorem wfixL_substL {v : LBTerm} (hv : wfix v = true) : ∀ (as : List LBTerm) (j : Nat),
    wfixL as = true → wfixL (substL v j as) = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [wfixL, Bool.and_eq_true] at h; simp only [substL, wfixL, Bool.and_eq_true]
    exact ⟨wfix_subst hv a j h.1, wfixL_substL hv as j h.2⟩
theorem wfixB_substB {v : LBTerm} (hv : wfix v = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), wfixB bs = true →
      wfixB (substB v j bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, j, h => by
    simp only [wfixB, Bool.and_eq_true] at h; simp only [substB, wfixB, Bool.and_eq_true]
    exact ⟨wfix_subst hv b _ h.1, wfixB_substB hv bs j h.2⟩
theorem wfixD_substD {v : LBTerm} (hv : wfix v = true) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    wfixD ds = true → wfixD (substD v j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, r⟩ :: ds, j, h => by
    simp only [wfixD, Bool.and_eq_true] at h; simp only [substD, wfixD, Bool.and_eq_true]
    exact ⟨⟨lamsAtLeast_subst v r b j h.1.1, wfix_subst hv b j h.1.2⟩, wfixD_substD hv ds j h.2⟩
end

variable {lenv : GlobalDeclarations}

theorem lamsAtLeast_sim : ∀ (r : Nat) {b b' : LBTerm}, Sim lenv b b' → lamsAtLeast r b = true →
    lamsAtLeast r b' = true
  | r, b, b', hs, h => by
    cases b with
    | lambda na b0 =>
      obtain ⟨b0', rfl, hs'⟩ := sim_lambda_inv hs
      cases r with
      | zero => rfl
      | succ r => simp only [lamsAtLeast] at h ⊢; exact lamsAtLeast_sim r hs' h
    | _ => cases r <;> simp [lamsAtLeast] at h

mutual
/-- **`Sim` keeps `wfix`**, when the bodies of the environment have it. -/
theorem Sim.wfix (hw : LenvWfix lenv) {t t' : LBTerm} :
    Sim lenv t t' → LcnfProof.LBEnv.wfix t = true → LcnfProof.LBEnv.wfix t' = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda hb, h => by
    simp only [LcnfProof.LBEnv.wfix] at h ⊢; exact Sim.wfix hw hb h
  | .letIn hb hc, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix hw hb h.1, Sim.wfix hw hc h.2⟩
  | .app hf ha, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix hw hf h.1, Sim.wfix hw ha h.2⟩
  | .const _, h => h
  | .construct has, h => by
    simp only [LcnfProof.LBEnv.wfix] at h ⊢; exact SimL.wfix hw has h
  | .case hd hbs, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix hw hd h.1, SimB.wfix hw hbs h.2⟩
  | .proj hd, h => by
    simp only [LcnfProof.LBEnv.wfix] at h ⊢; exact Sim.wfix hw hd h
  | .fix hds, h => by
    simp only [LcnfProof.LBEnv.wfix] at h ⊢; exact SimD.wfix hw hds h
  | .prim _, h => h
  | .inline hl hb hs _, _ => Sim.wfix hw hs (hw _ _ _ hl hb)
  | .betaLet hf ha, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h ⊢
    have := Sim.wfix hw hf h.1
    simp only [LcnfProof.LBEnv.wfix] at this
    exact ⟨Sim.wfix hw ha h.2, this⟩
  | .betaSubst hf ha _, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h
    have := Sim.wfix hw hf h.1
    simp only [LcnfProof.LBEnv.wfix] at this
    exact wfix_subst (Sim.wfix hw ha h.2) _ 0 this
  | .letSubst _ hb hc, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h
    exact wfix_subst (Sim.wfix hw hb h.1) _ 0 (Sim.wfix hw hc h.2)
  | .letDead _ hc, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h
    rw [← subst_closed (v := .box) rfl]
    exact wfix_subst rfl _ 0 (Sim.wfix hw hc h.2)
  | .caseCtor _ hbs hbr, h => by
    simp only [LcnfProof.LBEnv.wfix, Bool.and_eq_true] at h
    exact wfixB_get (SimB.wfix hw hbs h.2) hbr
theorem SimL.wfix (hw : LenvWfix lenv) {as as' : List LBTerm} :
    SimL lenv as as' → wfixL as = true → wfixL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [wfixL, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix hw ha h.1, SimL.wfix hw has h.2⟩
theorem SimB.wfix (hw : LenvWfix lenv) {bs bs' : List (List BinderName × LBTerm)} :
    SimB lenv bs bs' → wfixB bs = true → wfixB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [wfixB, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.wfix hw hb h.1, SimB.wfix hw hbs h.2⟩
theorem SimD.wfix (hw : LenvWfix lenv) {ds ds' : List (@FixDef LBTerm)} :
    SimD lenv ds ds' → wfixD ds = true → wfixD ds' = true
  | .nil, h => h
  | @SimD.cons _ _ _ _ r _ _ hb hds, h => by
    simp only [wfixD, Bool.and_eq_true] at h ⊢
    exact ⟨⟨lamsAtLeast_sim r hb h.1.1, Sim.wfix hw hb h.1.2⟩, SimD.wfix hw hds h.2⟩
end

/-- A round keeps `wfix` of the term and of the bodies. -/
theorem shrRound_wfix (cfg : Cfg) {p : GlobalDeclarations × LBTerm} (hw : LenvWfix p.1)
    (ht : LcnfProof.LBEnv.wfix p.2 = true) :
    LenvWfix (shrRound cfg p).1 ∧ LcnfProof.LBEnv.wfix (shrRound cfg p).2 = true := by
  refine ⟨?_, Sim.wfix hw (shr_sim cfg p.2) ht⟩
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
        exact Sim.wfix hw (shr_sim cfg b0) (hw _ _ _ hl0 rfl)

/-- **`n` rounds keep `wfix`** of the term and of the bodies. -/
theorem shrIter_wfix (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm},
    LenvWfix p.1 → LcnfProof.LBEnv.wfix p.2 = true →
    LenvWfix (shrIter cfg n p).1 ∧ LcnfProof.LBEnv.wfix (shrIter cfg n p).2 = true
  | 0, _, hw, ht => ⟨hw, ht⟩
  | n + 1, _, hw, ht => by
    obtain ⟨h1, h2⟩ := shrRound_wfix cfg hw ht
    exact shrIter_wfix cfg n h1 h2

end Middle
