import Middle.LBoxNat.Composite

/-!
# The checks of the route from the front's output

`m5CheckR R K n` checks closedness, the absence of the binder `limbs` (`noLimbs`) and the check of
the realizer `R` at the stages of `m4ProgK K n`. This file proves that the stages preserve these
properties. So the check follows from the single check `frontCheckR R` on the front's output and
the success of the removal of parameters (`m5CheckR_of_front`; `pgCheckR_of_front` for the stages
of `pgProg n`).

* closedness: `SS.closedn` (recursor inlining, shrinking), `DPK.closedn` (removal of parameters),
  and one lemma per `PS`-pass, together with the absence of `limbs` (`alT_keeps`, …);
* no binder `limbs`: `SS.noLimbs`, `DPK.noLimbs` and the same lemmas;
* the realizer's check depends only on the inductives and the axioms
  (`RealizerCheck.good_congr`), which every stage before the removal of parameters keeps
  (`EnvSame`).

The environment checks are lists of per-body tests (`allBodies`); a stage maps the bodies and may
append constants (`allBodies_map₂`, `allBodies_append`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS)

namespace Middle.LBoxNat

/-! ## Binders and substitution -/

mutual
theorem noLimbs_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), noLimbs t = true →
    noLimbs (lbLift n k t) = true
  | .box, _, _ => rfl
  | .bvar _, _, _ => by simp only [lbLift]; split <;> rfl
  | .fvar _, _, _ => rfl
  | .lambda _ b, _, h => by
    simp only [lbLift, noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noLimbs_lbLift n b _ h.2⟩
  | .letIn _ b c, _, h => by
    simp only [lbLift, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n b _ h.1, noLimbs_lbLift n c _ h.2⟩
  | .app f a, _, h => by
    simp only [lbLift, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n f _ h.1, noLimbs_lbLift n a _ h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, k, h => by
    simp only [lbLift, noLimbs] at h ⊢; exact noLimbsL_lbLift n as k h
  | .case _ d bs, k, h => by
    simp only [lbLift, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n d _ h.1, noLimbsB_lbLift n bs k h.2⟩
  | .proj _ d, _, h => by simp only [lbLift, noLimbs] at h ⊢; exact noLimbs_lbLift n d _ h
  | .fix ds _, _, h => by simp only [lbLift, noLimbs] at h ⊢; exact noLimbsD_lbLift n ds _ h
  | .prim _, _, _ => rfl
theorem noLimbsL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), noLimbsL as = true →
    noLimbsL (lbLiftL n k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [lbLiftL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n a _ h.1, noLimbsL_lbLift n as k h.2⟩
theorem noLimbsB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    noLimbsB bs = true → noLimbsB (lbLiftB n k bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [lbLiftB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n b _ h.1, noLimbsB_lbLift n bs k h.2⟩
theorem noLimbsD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), noLimbsD ds = true →
    noLimbsD (lbLiftD n k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [lbLiftD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_lbLift n b _ h.1, noLimbsD_lbLift n ds k h.2⟩
end

mutual
theorem noLimbs_csubst {u : LBTerm} (hu : noLimbs u = true) : ∀ (t : LBTerm) (k : Nat),
    noLimbs t = true → noLimbs (csubst u k t) = true
  | .box, _, _ => rfl
  | .bvar _, _, _ => by
    simp only [csubst]; split
    · exact hu
    · split <;> rfl
  | .fvar _, _, _ => rfl
  | .lambda _ b, _, h => by
    simp only [csubst, noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noLimbs_csubst hu b _ h.2⟩
  | .letIn _ b c, _, h => by
    simp only [csubst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu b _ h.1, noLimbs_csubst hu c _ h.2⟩
  | .app f a, _, h => by
    simp only [csubst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu f _ h.1, noLimbs_csubst hu a _ h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, k, h => by
    simp only [csubst, noLimbs] at h ⊢; exact noLimbsL_csubst hu as k h
  | .case _ d bs, k, h => by
    simp only [csubst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu d _ h.1, noLimbsB_csubst hu bs k h.2⟩
  | .proj _ d, _, h => by simp only [csubst, noLimbs] at h ⊢; exact noLimbs_csubst hu d _ h
  | .fix ds _, _, h => by simp only [csubst, noLimbs] at h ⊢; exact noLimbsD_csubst hu ds _ h
  | .prim _, _, _ => rfl
theorem noLimbsL_csubst {u : LBTerm} (hu : noLimbs u = true) : ∀ (as : List LBTerm) (k : Nat),
    noLimbsL as = true → noLimbsL (csubstL u k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [csubstL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu a _ h.1, noLimbsL_csubst hu as k h.2⟩
theorem noLimbsB_csubst {u : LBTerm} (hu : noLimbs u = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    noLimbsB bs = true → noLimbsB (csubstB u k bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [csubstB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu b _ h.1, noLimbsB_csubst hu bs k h.2⟩
theorem noLimbsD_csubst {u : LBTerm} (hu : noLimbs u = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), noLimbsD ds = true →
    noLimbsD (csubstD u k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [csubstD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_csubst hu b _ h.1, noLimbsD_csubst hu ds k h.2⟩
end

mutual
theorem noLimbs_subst {u : LBTerm} (hu : noLimbs u = true) : ∀ (t : LBTerm) (k : Nat),
    noLimbs t = true → noLimbs (Middle.subst u k t) = true
  | .box, _, _ => rfl
  | .bvar _, k, _ => by
    simp only [Middle.subst]; split
    · exact noLimbs_lbLift k u 0 hu
    · split <;> rfl
  | .fvar _, _, _ => rfl
  | .lambda _ b, _, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noLimbs_subst hu b _ h.2⟩
  | .letIn _ b c, _, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu b _ h.1, noLimbs_subst hu c _ h.2⟩
  | .app f a, _, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu f _ h.1, noLimbs_subst hu a _ h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, k, h => by
    simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbsL_subst hu as k h
  | .case _ d bs, k, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu d _ h.1, noLimbsB_subst hu bs k h.2⟩
  | .proj _ d, _, h => by simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbs_subst hu d _ h
  | .fix ds _, _, h => by simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbsD_subst hu ds _ h
  | .prim _, _, _ => rfl
theorem noLimbsL_subst {u : LBTerm} (hu : noLimbs u = true) : ∀ (as : List LBTerm) (k : Nat),
    noLimbsL as = true → noLimbsL (Middle.substL u k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [Middle.substL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu a _ h.1, noLimbsL_subst hu as k h.2⟩
theorem noLimbsB_subst {u : LBTerm} (hu : noLimbs u = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    noLimbsB bs = true → noLimbsB (Middle.substB u k bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [Middle.substB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu b _ h.1, noLimbsB_subst hu bs k h.2⟩
theorem noLimbsD_subst {u : LBTerm} (hu : noLimbs u = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), noLimbsD ds = true →
    noLimbsD (Middle.substD u k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [Middle.substD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_subst hu b _ h.1, noLimbsD_subst hu ds k h.2⟩
end

mutual
/-- The converse direction of `closedn_subst` for the variable: a term whose substitution at
`j ≤ k` is closed below `k` is closed below `k + 1`. -/
theorem closedn_of_subst (u : LBTerm) : ∀ (t : LBTerm) (j k : Nat),
    closedn k (Middle.subst u j t) = true → j ≤ k → closedn (k + 1) t = true
  | .box, _, _, _, _ => rfl
  | .bvar m, j, k, h, hj => by
    simp only [Middle.subst] at h
    simp only [closedn, decide_eq_true_eq]
    split at h
    · omega
    · split at h
      · simp only [closedn, decide_eq_true_eq] at h; omega
      · simp only [closedn, decide_eq_true_eq] at h; omega
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, j, k, h, hj => by
    simp only [Middle.subst, closedn] at h ⊢; exact closedn_of_subst u b _ _ h (by omega)
  | .letIn _ b c, j, k, h, hj => by
    simp only [Middle.subst, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_of_subst u b _ _ h.1 hj, closedn_of_subst u c _ _ h.2 (by omega)⟩
  | .app f a, j, k, h, hj => by
    simp only [Middle.subst, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_of_subst u f _ _ h.1 hj, closedn_of_subst u a _ _ h.2 hj⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ as, j, k, h, hj => by
    simp only [Middle.subst, closedn] at h ⊢; exact closednL_of_subst u as j k h hj
  | .case _ d bs, j, k, h, hj => by
    simp only [Middle.subst, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_of_subst u d _ _ h.1 hj, closednB_of_subst u bs j k h.2 hj⟩
  | .proj _ d, j, k, h, hj => by
    simp only [Middle.subst, closedn] at h ⊢; exact closedn_of_subst u d _ _ h hj
  | .fix ds _, j, k, h, hj => by
    simp only [Middle.subst, closedn, Middle.length_substD] at h ⊢
    have := closednD_of_subst u ds _ _ h (by omega)
    rw [show k + 1 + ds.length = k + ds.length + 1 by omega]
    exact this
  | .prim _, _, _, _, _ => rfl
theorem closednL_of_subst (u : LBTerm) : ∀ (as : List LBTerm) (j k : Nat),
    closednL k (Middle.substL u j as) = true → j ≤ k → closednL (k + 1) as = true
  | [], _, _, _, _ => rfl
  | a :: as, j, k, h, hj => by
    simp only [Middle.substL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_of_subst u a _ _ h.1 hj, closednL_of_subst u as j k h.2 hj⟩
theorem closednB_of_subst (u : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (j k : Nat),
    closednB k (Middle.substB u j bs) = true → j ≤ k → closednB (k + 1) bs = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, j, k, h, hj => by
    simp only [Middle.substB, closednB, Bool.and_eq_true] at h ⊢
    have := closedn_of_subst u b _ _ h.1 (by omega)
    rw [show k + 1 + ns.length = k + ns.length + 1 by omega]
    exact ⟨this, closednB_of_subst u bs j k h.2 hj⟩
theorem closednD_of_subst (u : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (j k : Nat),
    closednD k (Middle.substD u j ds) = true → j ≤ k → closednD (k + 1) ds = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, k, h, hj => by
    simp only [Middle.substD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_of_subst u b _ _ h.1 hj, closednD_of_subst u ds j k h.2 hj⟩
end

theorem noLimbsB_get : ∀ {bs : List (List BinderName × LBTerm)} {c : Nat} {ns : List BinderName}
    {b : LBTerm}, noLimbsB bs = true → bs[c]? = some (ns, b) → noLimbs b = true
  | [], _, _, _, _, h => by simp at h
  | (_, b') :: bs, 0, _, _, hn, h => by
    simp only [noLimbsB, Bool.and_eq_true] at hn
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hn.1
  | _ :: bs, c + 1, _, _, hn, h => by
    simp only [noLimbsB, Bool.and_eq_true] at hn
    simp only [List.getElem?_cons_succ] at h
    exact noLimbsB_get hn.2 h

/-! ## The relation of the shrinking keeps `noLimbs` -/

section
variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

mutual
theorem SS.noLimbs (hL : EnvNoLimbs lenv) {t t' : LBTerm} :
    SS R lenv lenv' t t' → noLimbs t = true → noLimbs t' = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .enc _ _, h => h
  | .lambda hb _, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, SS.noLimbs hL hb h.2⟩
  | .letIn hb hc, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL hb h.1, SS.noLimbs hL hc h.2⟩
  | .app hf ha, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL hf h.1, SS.noLimbs hL ha h.2⟩
  | .const _, h => h
  | .construct has, h => by
    simp only [Middle.LBoxNat.noLimbs] at h ⊢; exact SSL.noLimbs hL has h
  | .case hd hbs, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL hd h.1, SSB.noLimbs hL hbs h.2⟩
  | .proj hd, h => by simp only [Middle.LBoxNat.noLimbs] at h ⊢; exact SS.noLimbs hL hd h
  | .fix hds, h => by simp only [Middle.LBoxNat.noLimbs] at h ⊢; exact SSD.noLimbs hL hds h
  | .prim _, h => h
  | .inline hl hb hs _, _ => SS.noLimbs hL hs (hL _ _ _ hl hb)
  | .betaLet hf ha, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    have := SS.noLimbs hL hf h.1
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at this
    exact ⟨SS.noLimbs hL ha h.2, this.2⟩
  | .betaSubst hf ha _, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    have := SS.noLimbs hL hf h.1
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at this
    exact noLimbs_subst (SS.noLimbs hL ha h.2) _ 0 this.2
  | .letSubst _ hb hc, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    exact noLimbs_subst (SS.noLimbs hL hb h.1) _ 0 (SS.noLimbs hL hc h.2)
  | .letDead _ hc, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    exact noLimbs_csubst rfl _ 0 (SS.noLimbs hL hc h.2)
  | .caseCtor _ hbs hbr, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    exact noLimbsB_get (SSB.noLimbs hL hbs h.2) hbr
theorem SSL.noLimbs (hL : EnvNoLimbs lenv) {as as' : List LBTerm} :
    SSL R lenv lenv' as as' → noLimbsL as = true → noLimbsL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL ha h.1, SSL.noLimbs hL has h.2⟩
theorem SSB.noLimbs (hL : EnvNoLimbs lenv) {bs bs' : List (List BinderName × LBTerm)} :
    SSB R lenv lenv' bs bs' → noLimbsB bs = true → noLimbsB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL hb h.1, SSB.noLimbs hL hbs h.2⟩
theorem SSD.noLimbs (hL : EnvNoLimbs lenv) {ds ds' : List (@FixDef LBTerm)} :
    SSD R lenv lenv' ds ds' → noLimbsD ds = true → noLimbsD ds' = true
  | .nil, h => h
  | .cons hb hds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨SS.noLimbs hL hb h.1, SSD.noLimbs hL hds h.2⟩
end

end

/-! ## Helpers of the `PS`-passes -/

theorem closednB_pushB {a : LBTerm} : ∀ {bs : List (List BinderName × LBTerm)} {k : Nat},
    closednB k bs = true → closedn k a = true → closednB k (PG.pushB a bs) = true
  | [], _, _, _ => rfl
  | (ns, _) :: _, k, h, ha => by
    simp only [PG.pushB, closednB, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, closedn_lbLift ns.length a k 0 ha (Nat.zero_le _)⟩, closednB_pushB h.2 ha⟩

theorem noLimbsB_pushB {a : LBTerm} : ∀ {bs : List (List BinderName × LBTerm)},
    noLimbsB bs = true → noLimbs a = true → noLimbsB (PG.pushB a bs) = true
  | [], _, _ => rfl
  | (ns, _) :: _, h, ha => by
    simp only [PG.pushB, noLimbsB, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, noLimbs_lbLift ns.length a 0 ha⟩, noLimbsB_pushB h.2 ha⟩

theorem floatApp_closedn {f a : LBTerm} {k : Nat} (hf : closedn k f = true)
    (ha : closedn k a = true) : closedn k (PG.floatApp f a) = true := by
  unfold PG.floatApp
  split
  · simp only [closedn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, hf.2, closedn_lbLift 1 a k 0 ha (Nat.zero_le _)⟩
  · split
    · simp only [closedn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, closednB_pushB hf.2 ha⟩
    · simp only [closedn, Bool.and_eq_true] at hf ⊢; exact ⟨hf, ha⟩
  · simp only [closedn, Bool.and_eq_true]; exact ⟨hf, ha⟩

theorem floatApp_noLimbs {f a : LBTerm} (hf : noLimbs f = true) (ha : noLimbs a = true) :
    noLimbs (PG.floatApp f a) = true := by
  unfold PG.floatApp
  split
  · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, hf.2, noLimbs_lbLift 1 a 0 ha⟩
  · split
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, noLimbsB_pushB hf.2 ha⟩
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hf ⊢; exact ⟨hf, ha⟩
  · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]; exact ⟨hf, ha⟩

theorem cfOk_isLimbs {L : GlobalDeclarations} {ip : InductiveId × Nat} {d : LBTerm}
    {bs : List (List BinderName × LBTerm)} {na : BinderName} (h : PG.cfOk L ip d bs = some na)
    (hb : noLimbsB bs = true) : isLimbs na = false := by
  cases d with
  | bvar i =>
    cases bs with
    | nil => simp [PG.cfOk] at h
    | cons br bs =>
      obtain ⟨ns, b⟩ := br
      simp only [PG.cfOk] at h
      split at h
      · cases b with
        | lambda na' e =>
          simp only [PG.lamName?, Option.some.injEq] at h
          subst h
          simp only [noLimbsB, Middle.LBoxNat.noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true] at hb
          exact hb.1.1
        | _ => simp [PG.lamName?] at h
      · cases h
  | _ => simp [PG.cfOk] at h

/-! ## Applied lets -/

theorem alD_length : ∀ ds : List (@FixDef LBTerm), (PG.alD ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.alD, List.length_cons, alD_length ds]

mutual
theorem alT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.alT t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.alT, closedn] at h ⊢; exact alT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.alT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨alT_closedn b _ h.1, alT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [PG.alT, closedn, Bool.and_eq_true] at h ⊢
    exact floatApp_closedn (alT_closedn f _ h.1) (alT_closedn a _ h.2)
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.alT, closedn] at h ⊢; exact alL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [PG.alT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨alT_closedn d _ h.1, alB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.alT, closedn] at h ⊢; exact alT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.alT, closedn, alD_length] at h ⊢; exact alD_closedn ds _ h
  | .prim _, _, h => h
theorem alL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.alL as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.alL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨alT_closedn a _ h.1, alL_closedn as k h.2⟩
theorem alB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.alB bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.alB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨alT_closedn b _ h.1, alB_closedn bs k h.2⟩
theorem alD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.alD ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.alD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨alT_closedn b _ h.1, alD_closedn ds k h.2⟩
end

mutual
theorem alT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.alT t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, alT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨alT_noLimbs b h.1, alT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact floatApp_noLimbs (alT_noLimbs f h.1) (alT_noLimbs a h.2)
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs] at h ⊢; exact alL_noLimbs as h
  | .case _ d bs, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨alT_noLimbs d h.1, alB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs] at h ⊢; exact alT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.alT, Middle.LBoxNat.noLimbs] at h ⊢; exact alD_noLimbs ds h
  | .prim _, h => h
theorem alL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.alL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.alL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨alT_noLimbs a h.1, alL_noLimbs as h.2⟩
theorem alB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.alB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.alB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨alT_noLimbs b h.1, alB_noLimbs bs h.2⟩
theorem alD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.alD ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.alD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨alT_noLimbs b h.1, alD_noLimbs ds h.2⟩
end

/-! ## Case/function permutation -/

section
variable {L : GlobalDeclarations}

theorem cfD_length : ∀ ds : List (@FixDef LBTerm), (PG.cfD L ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.cfD, List.length_cons, cfD_length ds]

mutual
theorem cfT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.cfT L t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.cfT, closedn] at h ⊢; exact cfT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.cfT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_closedn b _ h.1, cfT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [PG.cfT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_closedn f _ h.1, cfT_closedn a _ h.2⟩
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.cfT, closedn] at h ⊢; exact cfL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    rw [PG.cfT]
    split
    · rename_i na hok
      obtain ⟨-, -, -, h3⟩ := PG.cfOk_spec hok
      simp only [closedn, Bool.and_eq_true]
      exact ⟨closedn_lbLift 1 _ k 0 (cfT_closedn d k h.1) (Nat.zero_le _), cfF_closedn bs h3 k h.2⟩
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨cfT_closedn d k h.1, cfB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.cfT, closedn] at h ⊢; exact cfT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.cfT, closedn, cfD_length] at h ⊢; exact cfD_closedn ds _ h
  | .prim _, _, h => h
theorem cfL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.cfL L as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.cfL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_closedn a _ h.1, cfL_closedn as k h.2⟩
theorem cfB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.cfB L bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.cfB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_closedn b _ h.1, cfB_closedn bs k h.2⟩
theorem cfD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.cfD L ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.cfD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_closedn b _ h.1, cfD_closedn ds k h.2⟩
theorem cfF_closedn : ∀ bs : List (List BinderName × LBTerm), PG.cfBrs bs = true → ∀ k : Nat,
    closednB k bs = true → closednB (k + 1) (PG.cfF L bs) = true
  | [], _, _, _ => rfl
  | ([], .lambda _ e) :: bs, hc, k, h => by
    simp only [PG.cfBrs, Bool.and_eq_true] at hc
    simp only [closednB, closedn, Bool.and_eq_true, List.length_nil, Nat.add_zero] at h
    rw [PG.cfF]
    simp only [closednB, Bool.and_eq_true, List.length_nil, Nat.add_zero]
    exact ⟨cfT_closedn e _ h.1, cfF_closedn bs hc.2 k h.2⟩
  | (_ :: _, _) :: _, hc, _, _ => by simp [PG.cfBrs] at hc
  | ([], .box) :: _, hc, _, _
  | ([], .bvar _) :: _, hc, _, _
  | ([], .fvar _) :: _, hc, _, _
  | ([], .letIn ..) :: _, hc, _, _
  | ([], .app ..) :: _, hc, _, _
  | ([], .const _) :: _, hc, _, _
  | ([], .construct ..) :: _, hc, _, _
  | ([], .case ..) :: _, hc, _, _
  | ([], .proj ..) :: _, hc, _, _
  | ([], .fix ..) :: _, hc, _, _
  | ([], .prim _) :: _, hc, _, _ => by simp [PG.cfBrs, PG.lamName?] at hc
end

mutual
theorem cfT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.cfT L t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, cfT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_noLimbs b h.1, cfT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_noLimbs f h.1, cfT_noLimbs a h.2⟩
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs] at h ⊢; exact cfL_noLimbs as h
  | .case _ d bs, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.cfT]
    split
    · rename_i na hok
      obtain ⟨-, -, -, h3⟩ := PG.cfOk_spec hok
      simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true, cfOk_isLimbs hok h.2, Bool.not_false,
        true_and]
      exact ⟨noLimbs_lbLift 1 _ 0 (cfT_noLimbs d h.1), cfF_noLimbs bs h3 h.2⟩
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]
      exact ⟨cfT_noLimbs d h.1, cfB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs] at h ⊢; exact cfT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.cfT, Middle.LBoxNat.noLimbs] at h ⊢; exact cfD_noLimbs ds h
  | .prim _, h => h
theorem cfL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.cfL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.cfL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_noLimbs a h.1, cfL_noLimbs as h.2⟩
theorem cfB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.cfB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.cfB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_noLimbs b h.1, cfB_noLimbs bs h.2⟩
theorem cfD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.cfD L ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.cfD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_noLimbs b h.1, cfD_noLimbs ds h.2⟩
theorem cfF_noLimbs : ∀ bs : List (List BinderName × LBTerm), PG.cfBrs bs = true →
    noLimbsB bs = true → noLimbsB (PG.cfF L bs) = true
  | [], _, _ => rfl
  | ([], .lambda _ e) :: bs, hc, h => by
    simp only [PG.cfBrs, Bool.and_eq_true] at hc
    simp only [noLimbsB, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.cfF]
    simp only [noLimbsB, Bool.and_eq_true]
    exact ⟨cfT_noLimbs e h.1.2, cfF_noLimbs bs hc.2 h.2⟩
  | (_ :: _, _) :: _, hc, _ => by simp [PG.cfBrs] at hc
  | ([], .box) :: _, hc, _
  | ([], .bvar _) :: _, hc, _
  | ([], .fvar _) :: _, hc, _
  | ([], .letIn ..) :: _, hc, _
  | ([], .app ..) :: _, hc, _
  | ([], .const _) :: _, hc, _
  | ([], .construct ..) :: _, hc, _
  | ([], .case ..) :: _, hc, _
  | ([], .proj ..) :: _, hc, _
  | ([], .fix ..) :: _, hc, _
  | ([], .prim _) :: _, hc, _ => by simp [PG.cfBrs, PG.lamName?] at hc
end

end

/-! ## Common subexpressions -/

theorem cseD_length : ∀ ds : List (@FixDef LBTerm), (PG.cseD ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.cseD, List.length_cons, cseD_length ds]

mutual
theorem cseT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.cseT t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.cseT, closedn] at h ⊢; exact cseT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.cseT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_closedn b _ h.1, cseT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    rw [PG.cseT]
    split
    · rename_i F hF
      have e := PG.cseAbs?_spec hF
      have hF' : closedn (k + 1) F = true :=
        closedn_of_subst a F 0 k (by rw [← e]; exact h.1) (Nat.zero_le _)
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cseT_closedn a k h.2, hF', by simp⟩
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨cseT_closedn f k h.1, cseT_closedn a k h.2⟩
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.cseT, closedn] at h ⊢; exact cseL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [PG.cseT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_closedn d _ h.1, cseB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.cseT, closedn] at h ⊢; exact cseT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.cseT, closedn, cseD_length] at h ⊢; exact cseD_closedn ds _ h
  | .prim _, _, h => h
theorem cseL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.cseL as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.cseL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_closedn a _ h.1, cseL_closedn as k h.2⟩
theorem cseB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.cseB bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.cseB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_closedn b _ h.1, cseB_closedn bs k h.2⟩
theorem cseD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.cseD ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.cseD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_closedn b _ h.1, cseD_closedn ds k h.2⟩
end

mutual
theorem cseT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.cseT t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, cseT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_noLimbs b h.1, cseT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.cseT]
    split
    · rename_i F hF
      have e := PG.cseAbs?_spec hF
      have hFn : noLimbs F = true := noLimbs_of_subst a F 0 (by rw [← e]; exact h.1)
      simp [Middle.LBoxNat.noLimbs, cseT_noLimbs a h.2, hFn]
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]
      exact ⟨cseT_noLimbs f h.1, cseT_noLimbs a h.2⟩
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs] at h ⊢; exact cseL_noLimbs as h
  | .case _ d bs, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_noLimbs d h.1, cseB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs] at h ⊢; exact cseT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.cseT, Middle.LBoxNat.noLimbs] at h ⊢; exact cseD_noLimbs ds h
  | .prim _, h => h
theorem cseL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.cseL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.cseL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_noLimbs a h.1, cseL_noLimbs as h.2⟩
theorem cseB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.cseB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.cseB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_noLimbs b h.1, cseB_noLimbs bs h.2⟩
theorem cseD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.cseD ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.cseD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨cseT_noLimbs b h.1, cseD_noLimbs ds h.2⟩
end

/-! ## Dead arguments -/

section
variable {L N : GlobalDeclarations} {Tb : List (Kername × Kername)}

theorem deD_length : ∀ ds : List (@FixDef LBTerm), (PG.deD L N Tb ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.deD, List.length_cons, deD_length ds]

mutual
theorem deT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.deT L N Tb t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.deT, closedn] at h ⊢; exact deT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.deT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨deT_closedn b _ h.1, deT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    rw [PG.deT]
    split
    · rfl
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨deT_closedn f k h.1, deT_closedn a k h.2⟩
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.deT, closedn] at h ⊢; exact deL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [PG.deT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨deT_closedn d _ h.1, deB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.deT, closedn] at h ⊢; exact deT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.deT, closedn, deD_length] at h ⊢; exact deD_closedn ds _ h
  | .prim _, _, h => h
theorem deL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.deL L N Tb as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.deL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨deT_closedn a _ h.1, deL_closedn as k h.2⟩
theorem deB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.deB L N Tb bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.deB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨deT_closedn b _ h.1, deB_closedn bs k h.2⟩
theorem deD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.deD L N Tb ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.deD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨deT_closedn b _ h.1, deD_closedn ds k h.2⟩
end

mutual
theorem deT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.deT L N Tb t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, deT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨deT_noLimbs b h.1, deT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.deT]
    split
    · rfl
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]
      exact ⟨deT_noLimbs f h.1, deT_noLimbs a h.2⟩
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs] at h ⊢; exact deL_noLimbs as h
  | .case _ d bs, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨deT_noLimbs d h.1, deB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs] at h ⊢; exact deT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.deT, Middle.LBoxNat.noLimbs] at h ⊢; exact deD_noLimbs ds h
  | .prim _, h => h
theorem deL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.deL L N Tb as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.deL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨deT_noLimbs a h.1, deL_noLimbs as h.2⟩
theorem deB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.deB L N Tb bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.deB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨deT_noLimbs b h.1, deB_noLimbs bs h.2⟩
theorem deD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.deD L N Tb ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.deD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨deT_noLimbs b h.1, deD_noLimbs ds h.2⟩
end

end

/-! ## Identity cases -/

section
variable {L : GlobalDeclarations}

theorem cidD_length : ∀ ds : List (@FixDef LBTerm), (PG.cidD L ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.cidD, List.length_cons, cidD_length ds]

mutual
theorem cidT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.cidT L t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.cidT, closedn] at h ⊢; exact cidT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.cidT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_closedn b _ h.1, cidT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [PG.cidT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_closedn f _ h.1, cidT_closedn a _ h.2⟩
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.cidT, closedn] at h ⊢; exact cidL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    rw [PG.cidT]
    split
    · exact cidT_closedn d k h.1
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨cidT_closedn d k h.1, cidB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.cidT, closedn] at h ⊢; exact cidT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.cidT, closedn, cidD_length] at h ⊢; exact cidD_closedn ds _ h
  | .prim _, _, h => h
theorem cidL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.cidL L as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.cidL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_closedn a _ h.1, cidL_closedn as k h.2⟩
theorem cidB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.cidB L bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.cidB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_closedn b _ h.1, cidB_closedn bs k h.2⟩
theorem cidD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.cidD L ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.cidD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_closedn b _ h.1, cidD_closedn ds k h.2⟩
end

mutual
theorem cidT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.cidT L t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, cidT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_noLimbs b h.1, cidT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_noLimbs f h.1, cidT_noLimbs a h.2⟩
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs] at h ⊢; exact cidL_noLimbs as h
  | .case _ d bs, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.cidT]
    split
    · exact cidT_noLimbs d h.1
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]
      exact ⟨cidT_noLimbs d h.1, cidB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs] at h ⊢; exact cidT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.cidT, Middle.LBoxNat.noLimbs] at h ⊢; exact cidD_noLimbs ds h
  | .prim _, h => h
theorem cidL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.cidL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.cidL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_noLimbs a h.1, cidL_noLimbs as h.2⟩
theorem cidB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.cidB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.cidB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_noLimbs b h.1, cidB_noLimbs bs h.2⟩
theorem cidD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.cidD L ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.cidD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨cidT_noLimbs b h.1, cidD_noLimbs ds h.2⟩
end

end

/-! ## Constant lifting -/

section
variable {L N : GlobalDeclarations} {Tb : List (LBTerm × Kername)}

theorem liftD_length : ∀ ds : List (@FixDef LBTerm), (PG.liftD L N Tb ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [PG.liftD, List.length_cons, liftD_length ds]

mutual
theorem liftT_closedn : ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (PG.liftT L N Tb t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [PG.liftT, closedn] at h ⊢; exact liftT_closedn b _ h
  | .letIn _ b c, k, h => by
    simp only [PG.liftT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_closedn b _ h.1, liftT_closedn c _ h.2⟩
  | .app f a, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    rw [PG.liftT]
    split
    · rfl
    · simp only [closedn, Bool.and_eq_true]
      exact ⟨liftT_closedn f k h.1, liftT_closedn a k h.2⟩
  | .const _, _, h => h
  | .construct _ _ as, k, h => by
    simp only [PG.liftT, closedn] at h ⊢; exact liftL_closedn as k h
  | .case _ d bs, k, h => by
    simp only [PG.liftT, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_closedn d _ h.1, liftB_closedn bs k h.2⟩
  | .proj _ d, k, h => by
    simp only [PG.liftT, closedn] at h ⊢; exact liftT_closedn d _ h
  | .fix ds _, k, h => by
    simp only [PG.liftT, closedn, liftD_length] at h ⊢; exact liftD_closedn ds _ h
  | .prim _, _, h => h
theorem liftL_closedn : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (PG.liftL L N Tb as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [PG.liftL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_closedn a _ h.1, liftL_closedn as k h.2⟩
theorem liftB_closedn : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
    closednB k (PG.liftB L N Tb bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [PG.liftB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_closedn b _ h.1, liftB_closedn bs k h.2⟩
theorem liftD_closedn : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD k (PG.liftD L N Tb ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [PG.liftD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_closedn b _ h.1, liftD_closedn ds k h.2⟩
end

mutual
theorem liftT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (PG.liftT L N Tb t) = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda _ b, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, liftT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_noLimbs b h.1, liftT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h
    rw [PG.liftT]
    split
    · rfl
    · simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true]
      exact ⟨liftT_noLimbs f h.1, liftT_noLimbs a h.2⟩
  | .const _, h => h
  | .construct _ _ as, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs] at h ⊢; exact liftL_noLimbs as h
  | .case _ d bs, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_noLimbs d h.1, liftB_noLimbs bs h.2⟩
  | .proj _ d, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs] at h ⊢; exact liftT_noLimbs d h
  | .fix ds _, h => by
    simp only [PG.liftT, Middle.LBoxNat.noLimbs] at h ⊢; exact liftD_noLimbs ds h
  | .prim _, h => h
theorem liftL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (PG.liftL L N Tb as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [PG.liftL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_noLimbs a h.1, liftL_noLimbs as h.2⟩
theorem liftB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    noLimbsB (PG.liftB L N Tb bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [PG.liftB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_noLimbs b h.1, liftB_noLimbs bs h.2⟩
theorem liftD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    noLimbsD (PG.liftD L N Tb ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [PG.liftD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨liftT_noLimbs b h.1, liftD_noLimbs ds h.2⟩
end

end


/-! ## Environment checks as per-body tests -/

/-- `P` holds for every stored body. -/
def allBodies (P : LBTerm → Bool) (L : GlobalDeclarations) : Bool :=
  L.all fun d => match d.2 with
    | .constantDecl ⟨some b⟩ => P b
    | _ => true

theorem bodiesClosedB_eq (L : GlobalDeclarations) :
    NaturalModel.LBEvalFuel.bodiesClosedB L = allBodies (closedn 0) L := by
  unfold NaturalModel.LBEvalFuel.bodiesClosedB allBodies
  congr 1
  funext d
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb => obtain ⟨_ | b⟩ := cb <;> rfl

theorem envNoLimbsB_eq (L : GlobalDeclarations) : envNoLimbsB L = allBodies noLimbs L := by
  unfold envNoLimbsB allBodies
  rfl

theorem allBodies_append (P : LBTerm → Bool) (L M : GlobalDeclarations) :
    allBodies P (L ++ M) = (allBodies P L && allBodies P M) := List.all_append

theorem allBodies_map₂ {P P' Q : LBTerm → Bool} {g : LBTerm → LBTerm}
    {m : Kername × GlobalDecl → Kername × GlobalDecl} (hm : ∀ d, m d = PG.mapDecl g d)
    (hg : ∀ b, P b = true → P' b = true → Q (g b) = true) {L : GlobalDeclarations}
    (h : allBodies P L = true) (h' : allBodies P' L = true) : allBodies Q (L.map m) = true := by
  unfold allBodies at h h' ⊢
  rw [List.all_map]
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  have h1' := List.all_eq_true.mp h' e he
  simp only [Function.comp_apply, hm]
  obtain ⟨kn, d⟩ := e
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb =>
    obtain ⟨_ | b⟩ := cb
    · rfl
    · exact hg b h1 h1'

theorem recDecl_eq (L : GlobalDeclarations) : ∀ d, PG.recDecl L d = PG.mapDecl (PG.recT L) d
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem cidDecl_eq (L : GlobalDeclarations) : ∀ d, PG.cidDecl L d = PG.mapDecl (PG.cidT L) d
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem liftDecl_eq (L N : GlobalDeclarations) (Tb : List (LBTerm × Kername)) :
    ∀ d, PG.liftDecl L N Tb d = PG.mapDecl (PG.liftT L N Tb) d
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

theorem shrDecl_eq (cfg : Cfg) (L : GlobalDeclarations) :
    ∀ d, shrDecl cfg L d = PG.mapDecl (shr cfg L) d
  | (_, .inductiveDecl _) => rfl
  | (_, .constantDecl ⟨none⟩) => rfl
  | (_, .constantDecl ⟨some _⟩) => rfl

/-! ## The invariant of the stages -/

/-- Closed term and bodies, no binder `limbs`. -/
def inv0 (q : GlobalDeclarations × LBTerm) : Bool := shrinkCheck q && noLimbsProg q

theorem inv0_spec {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    shrinkCheck q = true ∧ noLimbsProg q = true := by
  simpa only [inv0, Bool.and_eq_true] using h

theorem inv0_envNoLimbs {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) : EnvNoLimbs q.1 := by
  simp only [inv0, noLimbsProg, Bool.and_eq_true] at h
  exact envNoLimbs_of_B h.2.2

theorem inv0_bodiesClosed {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    BodiesClosed q.1 := by
  simp only [inv0, shrinkCheck, Bool.and_eq_true] at h
  exact NaturalModel.LBEvalFuel.bodiesClosed_of_B h.1.2

theorem inv0_map {L : GlobalDeclarations} {t : LBTerm} {g : LBTerm → LBTerm}
    {m : Kername × GlobalDecl → Kername × GlobalDecl} (hm : ∀ d, m d = PG.mapDecl g d)
    (hc : ∀ b, closedn 0 b = true → noLimbs b = true → closedn 0 (g b) = true)
    (hn : ∀ b, closedn 0 b = true → noLimbs b = true → noLimbs (g b) = true)
    (h : inv0 (L, t) = true) : inv0 (L.map m, g t) = true := by
  simp only [inv0, shrinkCheck, noLimbsProg, Bool.and_eq_true, bodiesClosedB_eq,
    envNoLimbsB_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨hc _ h1 h3, allBodies_map₂ hm hc h2 h4⟩, hn _ h1 h3, allBodies_map₂ hm hn h2 h4⟩

theorem inv0_append {L new : GlobalDeclarations} {t : LBTerm} (h : inv0 (L, t) = true)
    (hc : allBodies (closedn 0) new = true) (hn : allBodies noLimbs new = true) :
    inv0 (L ++ new, t) = true := by
  simp only [inv0, shrinkCheck, noLimbsProg, Bool.and_eq_true, bodiesClosedB_eq,
    envNoLimbsB_eq, allBodies_append] at h ⊢
  exact ⟨⟨h.1.1, h.1.2, hc⟩, h.2.1, h.2.2, hn⟩

/-! ## The stages -/

/-- The same inductives and the same axioms: what a check `RealizerCheck.good` depends on
(`RealizerCheck.good_congr`, `rgoodB_congr`). -/
def EnvSame (L L' : GlobalDeclarations) : Prop :=
  (∀ i, lookupInd L' i = lookupInd L i) ∧ AxSame L L'

theorem EnvSame.refl (L : GlobalDeclarations) : EnvSame L L := ⟨fun _ => rfl, fun _ => rfl⟩

theorem EnvSame.trans {L L' L'' : GlobalDeclarations} (h : EnvSame L L') (h' : EnvSame L' L'') :
    EnvSame L L'' := ⟨fun i => (h'.1 i).trans (h.1 i), fun c => (h'.2 c).trans (h.2 c)⟩

theorem EnvSame.good {R : LcnfProof.Sim.Realizer} [RealizerCheck R] {L L' : GlobalDeclarations}
    (h : EnvSame L L') : RealizerCheck.good R L' = RealizerCheck.good R L :=
  RealizerCheck.good_congr h.1 h.2

theorem stage_rec {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.recProg q) = true ∧ EnvSame q.1 (PG.recProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (recDecl_eq q.1)
    (fun b hc hn => SS.closedn (recT_ss (R := RNatS) (lenv' := q.1) hL b hn) 0 hc)
    (fun b _ hn => SS.noLimbs hL (recT_ss (R := RNatS) (lenv' := q.1) hL b hn) hn) h, ?_⟩
  have hE := recProg_envSS (R := RNatS) (p := q) hL
  exact ⟨hE.ind, hE.ax⟩

theorem stage_shrRound (cfg : Cfg) {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (shrRound cfg q) = true ∧ EnvSame q.1 (shrRound cfg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (shrDecl_eq cfg q.1)
    (fun b hc hn => SS.closedn (shr_ss (R := RNatS) (lenv' := q.1) cfg hL b hn) 0 hc)
    (fun b _ hn => SS.noLimbs hL (shr_ss (R := RNatS) (lenv' := q.1) cfg hL b hn) hn) h, ?_⟩
  have hE := shrEnv_ss (R := RNatS) cfg hL
  exact ⟨hE.ind, hE.ax⟩

theorem stage_shrIter (cfg : Cfg) : ∀ (n : Nat) {q : GlobalDeclarations × LBTerm},
    inv0 q = true → inv0 (shrIter cfg n q) = true ∧ EnvSame q.1 (shrIter cfg n q).1
  | 0, q, h => ⟨h, EnvSame.refl q.1⟩
  | n + 1, q, h => by
    obtain ⟨h1, e1⟩ := stage_shrRound cfg h
    obtain ⟨h2, e2⟩ := stage_shrIter cfg n h1
    exact ⟨h2, e1.trans e2⟩

theorem noLimbsStages_of_inv0 {cfg : Cfg} {n : Nat} {q : GlobalDeclarations × LBTerm}
    (h : inv0 q = true) : noLimbsStages cfg n q = true :=
  List.all_eq_true.mpr fun i _ => (inv0_spec (stage_shrIter cfg i h).1).2

theorem stage_al {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.alProg q) = true ∧ EnvSame q.1 (PG.alProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (fun _ => rfl) (fun b hc _ => alT_closedn b 0 hc) (fun b _ hn => alT_noLimbs b hn) h, ?_⟩
  have hE : PEnvR RNatS q.1 (PG.alProg q).1 := mapBodies_envS hL fun b hb => alT_pss b hb
  exact ⟨hE.ind, hE.ax⟩

theorem stage_cf {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.cfProg q) = true ∧ EnvSame q.1 (PG.cfProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (fun _ => rfl) (fun b hc _ => cfT_closedn b 0 hc) (fun b _ hn => cfT_noLimbs b hn) h, ?_⟩
  have hE : PEnvR RNatS q.1 (PG.cfProg q).1 := mapBodies_envS hL fun b hb => cfT_pss b hb
  exact ⟨hE.ind, hE.ax⟩

theorem stage_cse {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.cseProg q) = true ∧ EnvSame q.1 (PG.cseProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (fun _ => rfl) (fun b hc _ => cseT_closedn b 0 hc)
    (fun b _ hn => cseT_noLimbs b hn) h, ?_⟩
  have hE : PEnvR RNatS q.1 (PG.cseProg q).1 := mapBodies_envS hL fun b hb => cseT_pss b hb
  exact ⟨hE.ind, hE.ax⟩

theorem allBodies_deargNew {P : LBTerm → Bool} {L : GlobalDeclarations}
    {tbl : List (Kername × Kername)}
    (hP : ∀ f na b, lookupConst L f = some ⟨some (.lambda na b)⟩ → P (csubst .box 0 b) = true) :
    allBodies P (PG.deargNew L tbl) = true := by
  unfold allBodies PG.deargNew
  refine List.all_eq_true.mpr fun e he => ?_
  rw [List.mem_filterMap] at he
  obtain ⟨⟨f, g⟩, -, h⟩ := he
  simp only at h
  split at h
  · rename_i na b e1
    cases h
    exact hP f na b e1
  · cases h

theorem stage_dearg {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.deargProg q) = true ∧ EnvSame q.1 (PG.deargProg q).1 := by
  have hL := inv0_envNoLimbs h
  have hB := inv0_bodiesClosed h
  refine ⟨inv0_append (inv0_map (fun _ => rfl) (fun b hc _ => deT_closedn b 0 hc)
    (fun b _ hn => deT_noLimbs b hn) h) (allBodies_deargNew fun f na b e => ?_)
    (allBodies_deargNew fun f na b e => ?_), ?_⟩
  · have := hB _ _ _ e rfl
    simp only [closedn] at this
    exact closedn_csubst rfl b 0 0 this (Nat.le_refl _)
  · have := hL _ _ _ e rfl
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at this
    exact noLimbs_csubst rfl b 0 this.2
  · have hE : PEnvR RNatS q.1 (PG.deargProg q).1 :=
      mapBodies_app_envS hL (fun b hb => deT_pss hL b hb) (deargNew_some _ _)
    exact ⟨hE.ind, hE.ax⟩

theorem stage_cid {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.cidProg q) = true ∧ EnvSame q.1 (PG.cidProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_map (cidDecl_eq q.1) (fun b hc _ => cidT_closedn b 0 hc)
    (fun b _ hn => cidT_noLimbs b hn) h, ?_⟩
  have hE := cidProg_envS (R := RNatS) (p := q) hL
  exact ⟨hE.ind, hE.ax⟩

/-! ### The lifted constants -/

mutual
theorem collect_ct : ∀ (t : LBTerm) (acc : List LBTerm), (∀ v ∈ acc, PG.CT v = true) →
    ∀ v ∈ PG.collect acc t, PG.CT v = true
  | .box, _, h => by simp only [PG.collect]; exact h
  | .bvar _, _, h => by simp only [PG.collect]; exact h
  | .fvar _, _, h => by simp only [PG.collect]; exact h
  | .lambda _ b, acc, h => by rw [PG.collect]; exact collect_ct b acc h
  | .letIn _ b c, acc, h => by rw [PG.collect]; exact collect_ct c _ (collect_ct b acc h)
  | .app f a, acc, h => by
    rw [PG.collect]
    split
    · rename_i hl
      intro v hv
      unfold PG.addUniq at hv
      split at hv
      · exact h v hv
      · rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact h v hv
        · simp only [PG.liftable, Bool.and_eq_true] at hl; exact hl.1
    · exact collect_ct a _ (collect_ct f acc h)
  | .const _, _, h => by simp only [PG.collect]; exact h
  | .construct _ _ as, acc, h => by rw [PG.collect]; exact collectL_ct as acc h
  | .case _ d bs, acc, h => by rw [PG.collect]; exact collectB_ct bs _ (collect_ct d acc h)
  | .proj _ d, acc, h => by rw [PG.collect]; exact collect_ct d acc h
  | .fix ds _, acc, h => by rw [PG.collect]; exact collectD_ct ds acc h
  | .prim _, _, h => by simp only [PG.collect]; exact h
theorem collectL_ct : ∀ (as : List LBTerm) (acc : List LBTerm), (∀ v ∈ acc, PG.CT v = true) →
    ∀ v ∈ PG.collectL acc as, PG.CT v = true
  | [], _, h => by rw [PG.collectL]; exact h
  | a :: as, acc, h => by rw [PG.collectL]; exact collectL_ct as _ (collect_ct a acc h)
theorem collectB_ct : ∀ (bs : List (List BinderName × LBTerm)) (acc : List LBTerm),
    (∀ v ∈ acc, PG.CT v = true) → ∀ v ∈ PG.collectB acc bs, PG.CT v = true
  | [], _, h => by rw [PG.collectB]; exact h
  | (_, b) :: bs, acc, h => by rw [PG.collectB]; exact collectB_ct bs _ (collect_ct b acc h)
theorem collectD_ct : ∀ (ds : List (@FixDef LBTerm)) (acc : List LBTerm),
    (∀ v ∈ acc, PG.CT v = true) → ∀ v ∈ PG.collectD acc ds, PG.CT v = true
  | [], _, h => by rw [PG.collectD]; exact h
  | ⟨_, b, _⟩ :: ds, acc, h => by rw [PG.collectD]; exact collectD_ct ds _ (collect_ct b acc h)
end

theorem foldl_inv {α β : Type} (P : α → Prop) (F : α → β → α) (hF : ∀ a b, P a → P (F a b)) :
    ∀ (L : List β) (a : α), P a → P (L.foldl F a)
  | [], _, h => h
  | b :: L, a, h => foldl_inv P F hF L (F a b) (hF a b h)

theorem collectProg_ct (q : GlobalDeclarations × LBTerm) :
    ∀ v ∈ PG.collectProg q, PG.CT v = true := by
  simp only [PG.collectProg]
  refine collect_ct _ _ (foldl_inv (fun acc : List LBTerm => ∀ v ∈ acc, PG.CT v = true) _ ?_ _ _
    (by simp))
  intro acc x hacc
  obtain ⟨kn, d⟩ := x
  cases d with
  | inductiveDecl _ => exact hacc
  | constantDecl cb =>
    obtain ⟨_ | b⟩ := cb
    · exact hacc
    · exact collect_ct b acc hacc

theorem allBodies_newDecls {P : LBTerm → Bool} {vs : List LBTerm} (h : ∀ v ∈ vs, P v = true) :
    allBodies P (PG.newDecls (PG.mkTable vs)) = true := by
  unfold allBodies PG.newDecls
  refine List.all_eq_true.mpr fun e he => ?_
  rw [List.mem_map] at he
  obtain ⟨⟨v, k⟩, hv, rfl⟩ := he
  unfold PG.mkTable at hv
  rw [List.mem_map] at hv
  obtain ⟨⟨i, v'⟩, hz, he⟩ := hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact h _ (List.of_mem_zip hz).2

theorem stage_lift {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) :
    inv0 (PG.liftProg q) = true ∧ EnvSame q.1 (PG.liftProg q).1 := by
  have hL := inv0_envNoLimbs h
  refine ⟨inv0_append (inv0_map (liftDecl_eq _ _ _) (fun b hc _ => liftT_closedn b 0 hc)
    (fun b _ hn => liftT_noLimbs b hn) h)
    (allBodies_newDecls fun v hv => PG.CT.closedn (collectProg_ct q v hv) 0)
    (allBodies_newDecls fun v hv => ct_noLimbs (collectProg_ct q v hv)), ?_⟩
  have hE := liftProg_envS (R := RNatS) (p := q) hL
  exact ⟨hE.ind, hE.ax⟩

/-! ## The removal of parameters -/

section
variable {K : Keep} {lenv lenv' : GlobalDeclarations}

theorem noLimbsL_append : ∀ (ps as : List LBTerm),
    noLimbsL (ps ++ as) = (noLimbsL ps && noLimbsL as)
  | [], _ => by simp [noLimbsL]
  | p :: ps, as => by simp only [List.cons_append, noLimbsL, noLimbsL_append ps as, Bool.and_assoc]

theorem noLimbs_mkApps : ∀ (f : LBTerm) (xs : List LBTerm),
    noLimbs (mkApps f xs) = (noLimbs f && noLimbsL xs)
  | f, [] => by simp [mkApps, noLimbsL]
  | f, x :: xs => by
    rw [mkApps, noLimbs_mkApps (.app f x) xs]
    simp only [Middle.LBoxNat.noLimbs, noLimbsL, Bool.and_assoc]

mutual
theorem DPK.noLimbs {t t' : LBTerm} : DPK K lenv lenv' t t' → noLimbs t = true → noLimbs t' = true
  | .box, h => h
  | .bvar _, h => h
  | .fvar _, h => h
  | .lambda hb, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢; exact ⟨h.1, DPK.noLimbs hb h.2⟩
  | .letIn hb hc, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs hb h.1, DPK.noLimbs hc h.2⟩
  | .app hf ha, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs hf h.1, DPK.noLimbs ha h.2⟩
  | .const _, h => h
  | .ctorApp _ has, h => by
    rw [noLimbs_mkApps, noLimbsL_append] at h
    rw [noLimbs_mkApps]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, DPKL.noLimbs has h.2.2⟩
  | .caseP _ hd hbs, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs hd h.1, DPKB.noLimbs hbs h.2⟩
  | .projP _ hd, h => by
    simp only [Middle.LBoxNat.noLimbs] at h ⊢; exact DPK.noLimbs hd h
  | .fix hds, h => by
    simp only [Middle.LBoxNat.noLimbs] at h ⊢; exact DPKD.noLimbs hds h
  | .prim _, h => h
theorem DPKL.noLimbs {as as' : List LBTerm} : DPKL K lenv lenv' as as' → noLimbsL as = true →
    noLimbsL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs ha h.1, DPKL.noLimbs has h.2⟩
theorem DPKB.noLimbs {bs bs' : List (List BinderName × LBTerm)} : DPKB K lenv lenv' bs bs' →
    noLimbsB bs = true → noLimbsB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs hb h.1, DPKB.noLimbs hbs h.2⟩
theorem DPKD.noLimbs {ds ds' : List (@FixDef LBTerm)} : DPKD K lenv lenv' ds ds' →
    noLimbsD ds = true → noLimbsD ds' = true
  | .nil, h => h
  | .cons hb hds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨DPK.noLimbs hb h.1, DPKD.noLimbs hds h.2⟩
end

theorem allBodies_forall₂ {P Q : LBTerm → Bool} {L₀ : GlobalDeclarations}
    (hPQ : ∀ b b', dp0K K L₀ b = some b' → P b = true → Q b' = true) :
    ∀ {L L' : GlobalDeclarations}, List.Forall₂ (fun d d' => dpDeclK K L₀ d = some d') L L' →
    allBodies P L = true → allBodies Q L' = true
  | [], [], .nil, _ => rfl
  | d :: L, d' :: L', .cons hd hL, h => by
    simp only [allBodies, List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, allBodies_forall₂ hPQ hL h.2⟩
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl m => simp only [dpDeclK, Option.some.injEq] at hd; subst hd; rfl
    | constantDecl cb =>
      obtain ⟨_ | b⟩ := cb
      · simp only [dpDeclK, Option.some.injEq] at hd; subst hd; rfl
      · simp only [dpDeclK, Option.map_eq_some_iff] at hd
        obtain ⟨b', hb', rfl⟩ := hd
        exact hPQ b b' hb' h.1

theorem inv0_dpProgK {p q : GlobalDeclarations × LBTerm} (hq : dpProgK K p = some q)
    (h : inv0 p = true) : inv0 q = true := by
  simp only [dpProgK, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hq
  obtain ⟨env', he, t', ht, rfl⟩ := hq
  have hf := mapMK_forall₂ he
  have hr : DPK K p.1 env' p.2 t' := dp0K_spec ht
  simp only [inv0, shrinkCheck, noLimbsProg, Bool.and_eq_true, bodiesClosedB_eq,
    envNoLimbsB_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨DPK.closedn hr 0 h1,
      allBodies_forall₂ (fun b b' e hb => DPK.closedn (dp0K_spec (lenv' := env') e) 0 hb) hf h2⟩,
    DPK.noLimbs hr h3,
      allBodies_forall₂ (fun b b' e hb => DPK.noLimbs (dp0K_spec (lenv' := env') e) hb) hf h4⟩

end

/-! ## The checks from the front's output -/

/-- The check on the front's output for the realizer `RNatS`: the main term and the stored bodies
are closed, no binder is named `limbs`, and `Bool` and `Decidable` are declared as the realised
operations need. -/
def frontCheckS (p : GlobalDeclarations × LBTerm) : Bool := inv0 p && rgoodB p.1

/-- The check on the front's output for a realizer with a check (`frontCheckS` for `RNatS`). -/
def frontCheckR (R : LcnfProof.Sim.Realizer) [RealizerCheck R] (p : GlobalDeclarations × LBTerm) :
    Bool :=
  inv0 p && RealizerCheck.good R p.1

theorem frontCheckS_eq (p : GlobalDeclarations × LBTerm) : frontCheckS p = frontCheckR RNatS p :=
  rfl

theorem psCheckR_of {R : LcnfProof.Sim.Realizer} [RealizerCheck R]
    {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (hq : inv0 q = true) (hf : inv0 (f q) = true)
    (hr : RealizerCheck.good R (f q).1 = true) : psCheckR R f q = true := by
  have a := inv0_spec hq
  have b := inv0_spec hf
  simp only [psCheckR, Bool.and_eq_true]
  exact ⟨⟨⟨a.1, b.1⟩, a.2⟩, hr⟩

theorem psCheckS_of {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (hq : inv0 q = true) (hf : inv0 (f q) = true)
    (hr : rgoodB (f q).1 = true) : psCheckS f q = true :=
  psCheckR_of (R := RNatS) hq hf hr

/-- **The checks of the stages of `pgProg n` from the check of its input**, and the invariant at
its output, for a realizer with a check. -/
theorem pgCheckR_of_front {R : LcnfProof.Sim.Realizer} [RealizerCheck R] {n : Nat}
    {p : GlobalDeclarations × LBTerm} (h : frontCheckR R p = true) :
    pgCheckR R n p = true ∧ inv0 (PG.pgProg n p) = true := by
  simp only [frontCheckR, Bool.and_eq_true] at h
  obtain ⟨h0, g0⟩ := h
  obtain ⟨h1, e1⟩ := stage_rec h0
  obtain ⟨h2, e2⟩ := stage_shrIter {} n h1
  obtain ⟨h3, e3⟩ := stage_al h2
  obtain ⟨h4, e4⟩ := stage_cf h3
  obtain ⟨h5, e5⟩ := stage_shrIter {} n h4
  obtain ⟨h6, e6⟩ := stage_cse h5
  obtain ⟨h7, e7⟩ := stage_dearg h6
  obtain ⟨h8, e8⟩ := stage_cid h7
  obtain ⟨h9, e9⟩ := stage_lift h8
  have g3 : RealizerCheck.good R (PG.alProg (shrIter {} n (PG.recProg p))).1 = true := by
    rw [(e1.trans (e2.trans e3)).good]; exact g0
  have g4 := (e4.good (R := R)).trans g3
  have g6 : RealizerCheck.good R (PG.cseProg (shrIter {} n (PG.cfProg (PG.alProg (shrIter {} n
      (PG.recProg p)))))).1 = true := by
    rw [(e5.trans e6).good]; exact g4
  have g7 := (e7.good (R := R)).trans g6
  have g8 := (e8.good (R := R)).trans g7
  have g9 := (e9.good (R := R)).trans g8
  refine ⟨?_, h9⟩
  simp only [pgCheckR, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(inv0_spec h0).1, (inv0_spec h0).2⟩, (inv0_spec h1).1⟩,
    noLimbsStages_of_inv0 h1⟩, psCheckR_of h2 h3 g3⟩, psCheckR_of h3 h4 g4⟩, (inv0_spec h4).1⟩,
    noLimbsStages_of_inv0 h4⟩, psCheckR_of h5 h6 g6⟩, psCheckR_of h6 h7 g7⟩,
    psCheckR_of h7 h8 g8⟩, psCheckR_of h8 h9 g9⟩

/-- **The checks of the stages of `pgProg n` from the check of its input**, and the invariant at
its output. -/
theorem pgCheckS_of_front {n : Nat} {p : GlobalDeclarations × LBTerm} (h : frontCheckS p = true) :
    pgCheckS n p = true ∧ inv0 (PG.pgProg n p) = true :=
  pgCheckR_of_front (R := RNatS) h

/-- **`m5CheckR` from the check of the front's output**, when the removal of parameters
succeeds. -/
theorem m5CheckR_of_front {R : LcnfProof.Sim.Realizer} [RealizerCheck R] {K : Keep} {n : Nat}
    {p q : GlobalDeclarations × LBTerm}
    (h : frontCheckR R p = true) (hdp : dpProgK K (PG.pgProg n p) = some q) :
    m5CheckR R K n p = true := by
  obtain ⟨hpg, hinv⟩ := pgCheckR_of_front (n := n) h
  have hq := inv0_dpProgK hdp hinv
  simp only [m5CheckR, hpg, hdp, Bool.true_and, Bool.and_eq_true]
  exact ⟨(inv0_spec hinv).1, (inv0_spec hq).1, noLimbsStages_of_inv0 hq⟩

/-- **`m5Check` from the check of the front's output**, when the removal of parameters
succeeds. -/
theorem m5Check_of_front {n : Nat} {p q : GlobalDeclarations × LBTerm}
    (h : frontCheckS p = true) (hdp : dpProgK natKeep (PG.pgProg n p) = some q) :
    m5Check n p = true :=
  m5CheckR_of_front (R := RNatS) h hdp

theorem m4ProgK_dp {K : Keep} {n : Nat} {p pq' : GlobalDeclarations × LBTerm}
    (hm : m4ProgK K n p = some pq') : ∃ q, dpProgK K (PG.pgProg n p) = some q := by
  unfold m4ProgK at hm
  cases e : dpProgK K (PG.pgProg n p) with
  | none => rw [e] at hm; cases hm
  | some q => exact ⟨q, rfl⟩

theorem m4Prog_dp {n : Nat} {p pq' : GlobalDeclarations × LBTerm} (hm : M4.m4Prog n p = some pq') :
    ∃ q, dpProgK natKeep (PG.pgProg n p) = some q := by
  unfold M4.m4Prog at hm
  cases e : dpProgK natKeep (PG.pgProg n p) with
  | none => rw [e] at hm; cases hm
  | some q => exact ⟨q, rfl⟩

end Middle.LBoxNat
