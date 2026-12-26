import Middle.LBoxNat.PSPasses
import Middle.Peregrine.Mid

/-!
# Dead arguments and constant lifting over the strict binary semantics

The two `PS`-passes that append constants to the environment. `deargProg` and
`liftProg` relate their output to their input by `PSS` on programs without the binder `limbs`
(`deT_pss`, `liftT_pss`; for every realizer); the environments are related by `PEnvR R`, because
every appended declaration is a constant with a body (`deargNew_some`, `newDecls_some`), so the
axioms of the target are those of the source (`AxSame`). `psStageV` gives the stages
`deargProg_stageV` and `liftProg_stageV`: each pass preserves the strict evaluation to argument
values, for a realizer with a check.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS)
open LcnfProof.PassB (tEq_sound)

namespace Middle.LBoxNat

variable {R : Realizer}

open Middle.PG (mapBodies mapDecl find?_mapBodies_app lookupConst_mapBodies_fresh deargProg deT deL
  deB deD deargRef deargRef_spec deargOk deargNew liftProg liftT liftL liftB liftD liftRef
  liftRef_spec okName liftable liftDecl newDecls find?_target lookupConst_target
  lookupConst_target_fresh lookupInd_target)

/-- A declaration list of constants with bodies has no axiom. -/
theorem lookupConst_any_none_of {new : GlobalDeclarations}
    (hnew : ∀ e ∈ new, ∃ b, e.2 = .constantDecl ⟨some b⟩) (c : Kername) :
    (lookupConst new c).any (·.cst_body.isNone) = false := by
  unfold lookupConst
  cases h : new.find? (·.1 == c) with
  | none => rfl
  | some d =>
    obtain ⟨b, hb⟩ := hnew d (List.mem_of_find?_eq_some h)
    obtain ⟨kn, d⟩ := d
    simp only at hb
    subst hb
    rfl

/-! ## Dead arguments -/

theorem mapBodies_app_envS {g : LBTerm → LBTerm} {lenv new : GlobalDeclarations}
    (hL : EnvNoLimbs lenv)
    (hg : ∀ b, noLimbs b = true → PSS R lenv (mapBodies g lenv ++ new) b (g b))
    (hnew : ∀ e ∈ new, ∃ b, e.2 = .constantDecl ⟨some b⟩) :
    PEnvR R lenv (mapBodies g lenv ++ new) where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    unfold lookupConst at hl ⊢
    rw [find?_mapBodies_app]
    revert hl
    cases e : lenv.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, hg b hn⟩
  ind i := by
    unfold lookupInd
    rw [find?_mapBodies_app]
    cases e : lenv.find? (·.1 == i.mutualBlockName) with
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
    | none =>
      simp only
      cases h : new.find? (·.1 == i.mutualBlockName) with
      | none => rfl
      | some d =>
        obtain ⟨b, hc⟩ := hnew d (List.mem_of_find?_eq_some h)
        obtain ⟨kn, d⟩ := d
        simp only at hc
        subst hc
        rfl
  ax c := by
    cases e : lenv.find? (·.1 == c) with
    | none =>
      have h1 : lookupConst lenv c = none := by unfold lookupConst; rw [e]
      have h2 : lookupConst (mapBodies g lenv ++ new) c = lookupConst new c :=
        lookupConst_mapBodies_fresh (by simp [e])
      rw [h2, h1, lookupConst_any_none_of hnew]
      rfl
    | some d =>
      unfold lookupConst
      rw [find?_mapBodies_app, e]
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

section
variable {lenv new : GlobalDeclarations} {tbl : List (Kername × Kername)}

theorem dearg_pss (hL : EnvNoLimbs lenv) {t : LBTerm} {g : Kername}
    (h : deargRef lenv new tbl t = some g) :
    PSS R lenv (mapBodies (deT lenv new tbl) lenv ++ new) t (.const g) := by
  obtain ⟨f, a, rfl, hok⟩ := deargRef_spec h
  unfold deargOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hf, hm⟩ := hok
  have hlk := lookupConst_mapBodies_fresh (g := deT lenv new tbl) (new := new) hf
  split at hm
  · rename_i na b B e1 e2
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hn, hB⟩ := hm
    have eB := tEq_sound _ _ hB
    have hb : noLimbs b = true := by
      have := hL _ _ _ e1 rfl
      simp only [noLimbs, Bool.and_eq_true] at this
      exact this.2
    exact .deargC e1 rfl (by rw [hlk, e2]) (by rw [eB]) (PSS.refl b hb) hn hn
  · cases hm

mutual
theorem deT_pss (hL : EnvNoLimbs lenv) : ∀ t : LBTerm, noLimbs t = true →
    PSS R lenv (mapBodies (deT lenv new tbl) lenv ++ new) t (deT lenv new tbl t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [deT]; exact .lambda (deT_pss hL b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [deT]; exact .letIn (deT_pss hL b h.1) (deT_pss hL c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [deT]
    split
    · rename_i g hg; exact dearg_pss hL hg
    · exact .app (deT_pss hL f h.1) (deT_pss hL a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by
    rw [deT]; exact .construct (deL_pss hL as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [deT]; exact .case (deT_pss hL d h.1) (deB_pss hL bs h.2)
  | .proj _ d, h => by rw [deT]; exact .proj (deT_pss hL d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [deT]; exact .fix (deD_pss hL ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem deL_pss (hL : EnvNoLimbs lenv) : ∀ as : List LBTerm, noLimbsL as = true →
    PSSL R lenv (mapBodies (deT lenv new tbl) lenv ++ new) as (deL lenv new tbl as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (deT_pss hL a h.1) (deL_pss hL as h.2)
theorem deB_pss (hL : EnvNoLimbs lenv) : ∀ bs : List (List BinderName × LBTerm),
    noLimbsB bs = true →
    PSSB R lenv (mapBodies (deT lenv new tbl) lenv ++ new) bs (deB lenv new tbl bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (deT_pss hL b h.1) (deB_pss hL bs h.2)
theorem deD_pss (hL : EnvNoLimbs lenv) : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv (mapBodies (deT lenv new tbl) lenv ++ new) ds (deD lenv new tbl ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (deT_pss hL b h.1) (deD_pss hL ds h.2)
end

end

theorem deargNew_some (lenv : GlobalDeclarations) (tbl : List (Kername × Kername)) :
    ∀ e ∈ deargNew lenv tbl, ∃ b, e.2 = .constantDecl ⟨some b⟩ := by
  intro e he
  unfold deargNew at he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨f, g⟩, -, h⟩ := he
  simp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- **Dead-argument elimination preserves the strict evaluation to argument values.** -/
theorem deargProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R deargProg q = true) : StageV R I deargProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  have hL := envNoLimbs_of_B h4
  exact psStageV (mapBodies_app_envS hL (fun b hb => deT_pss hL b hb) (deargNew_some _ _))
    (deT_pss hL _ h3) h1 h2 (RealizerCheck.good_sound h5)

theorem deargProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R deargProg q = true) : StageR R deargProg q :=
  (deargProg_stageV (I := fun _ => false) hc).enc

/-! ## Constant lifting -/

section
variable {lenv new : GlobalDeclarations} {tbl : List (LBTerm × Kername)}

theorem lift_pss {t : LBTerm} {k : Kername} (h : liftRef lenv new tbl t = some k) :
    PSS R lenv (lenv.map (liftDecl lenv new tbl) ++ new) t (.const k) := by
  obtain ⟨hl, hok⟩ := liftRef_spec h
  unfold okName at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hf, hb⟩ := hok
  have hlk := lookupConst_target_fresh (new := new) (tbl := tbl) hf
  split at hb
  · rename_i b e
    have e2 := tEq_sound _ _ hb
    rw [e2] at e
    cases t with
    | app f a =>
      simp only [liftable, Bool.and_eq_true] at hl
      exact .lift hl.1 (by rw [hlk, e]) rfl
    | _ => simp [liftable] at hl
  · cases hb

mutual
theorem liftT_pss : ∀ t : LBTerm, noLimbs t = true →
    PSS R lenv (lenv.map (liftDecl lenv new tbl) ++ new) t (liftT lenv new tbl t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [liftT]; exact .lambda (liftT_pss b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [liftT]; exact .letIn (liftT_pss b h.1) (liftT_pss c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [liftT]
    split
    · rename_i k hk; exact lift_pss hk
    · exact .app (liftT_pss f h.1) (liftT_pss a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by
    rw [liftT]; exact .construct (liftL_pss as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [liftT]; exact .case (liftT_pss d h.1) (liftB_pss bs h.2)
  | .proj _ d, h => by rw [liftT]; exact .proj (liftT_pss d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [liftT]; exact .fix (liftD_pss ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem liftL_pss : ∀ as : List LBTerm, noLimbsL as = true →
    PSSL R lenv (lenv.map (liftDecl lenv new tbl) ++ new) as (liftL lenv new tbl as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (liftT_pss a h.1) (liftL_pss as h.2)
theorem liftB_pss : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv (lenv.map (liftDecl lenv new tbl) ++ new) bs (liftB lenv new tbl bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (liftT_pss b h.1) (liftB_pss bs h.2)
theorem liftD_pss : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv (lenv.map (liftDecl lenv new tbl) ++ new) ds (liftD lenv new tbl ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (liftT_pss b h.1) (liftD_pss ds h.2)
end

end

theorem newDecls_some (tbl : List (LBTerm × Kername)) :
    ∀ e ∈ newDecls tbl, ∃ b, e.2 = .constantDecl ⟨some b⟩ := by
  intro e he
  unfold newDecls at he
  rw [List.mem_map] at he
  obtain ⟨⟨v, k⟩, -, rfl⟩ := he
  exact ⟨v, rfl⟩

theorem liftProg_envS {p : GlobalDeclarations × LBTerm} (hL : EnvNoLimbs p.1) :
    PEnvR R p.1 (liftProg p).1 where
  const c cb b hl hb :=
    ⟨_, _, lookupConst_target hl, by rw [hb]; rfl, liftT_pss b (hL _ _ _ hl hb)⟩
  ind i := lookupInd_target i
  ax c := by
    cases e : p.1.find? (·.1 == c) with
    | none =>
      have h1 : lookupConst p.1 c = none := by unfold lookupConst; rw [e]
      have h2 := lookupConst_target_fresh (lenv := p.1)
        (new := newDecls (Middle.PG.mkTable (Middle.PG.collectProg p)))
        (tbl := Middle.PG.mkTable (Middle.PG.collectProg p)) (k := c) (by simp [e])
      simp only [liftProg]
      rw [h2, h1, lookupConst_any_none_of (newDecls_some _)]
      rfl
    | some d =>
      simp only [liftProg]
      unfold lookupConst
      rw [find?_target, e]
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-- **Constant lifting preserves the strict evaluation to encodings.** -/
theorem liftProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R liftProg q = true) : StageV R I liftProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  exact psStageV (liftProg_envS (envNoLimbs_of_B h4)) (liftT_pss _ h3) h1 h2 (RealizerCheck.good_sound h5)

theorem liftProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R liftProg q = true) : StageR R liftProg q :=
  (liftProg_stageV (I := fun _ => false) hc).enc

/-! ## The stages for `RNatS` -/

theorem deargProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS deargProg q = true) :
    StageS deargProg q :=
  deargProg_stageR hc

theorem liftProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS liftProg q = true) :
    StageS liftProg q :=
  liftProg_stageR hc

end Middle.LBoxNat
