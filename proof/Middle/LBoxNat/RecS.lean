import Middle.LBoxNat.PgStages

/-!
# Recursor inlining over the strict binary semantics

`recProg` replaces recursor constants with closed bodies by those bodies. On programs without the
binder `limbs` its output is related to its input by `SS` (`recT_ss`, rule `inline`), and the
environments by `EnvSS` (`recProg_envSS`). So `ss_evalR` gives `recProg_stageV`: for a well-formed
realizer, recursor inlining preserves the strict evaluation to an argument value, for a closed
program with closed bodies without the binder `limbs`.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS_enc)

namespace Middle.LBoxNat

open Middle.PG (recProg recT recL recB recD recDecl recBody recBody_spec find?_map_recDecl
  recDecl_fst)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

mutual
theorem recT_ss (hL : EnvNoLimbs lenv) :
    ∀ t : LBTerm, noLimbs t = true → SS R lenv lenv' t (recT lenv t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [recT]; exact .lambda (recT_ss hL b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [recT]; exact .letIn (recT_ss hL b h.1) (recT_ss hL c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [recT]; exact .app (recT_ss hL f h.1) (recT_ss hL a h.2)
  | .const k, _ => by
    rw [recT]
    split
    · rename_i b h
      obtain ⟨hl, hc⟩ := recBody_spec h
      exact .inline hl rfl (SS.refl b (hL _ _ _ hl rfl)) hc
    · exact .const k
  | .construct _ _ as, h => by
    rw [recT]; exact .construct (recL_ss hL as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [recT]; exact .case (recT_ss hL d h.1) (recB_ss hL bs h.2)
  | .proj _ d, h => by rw [recT]; exact .proj (recT_ss hL d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [recT]; exact .fix (recD_ss hL ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem recL_ss (hL : EnvNoLimbs lenv) :
    ∀ as : List LBTerm, noLimbsL as = true → SSL R lenv lenv' as (recL lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (recT_ss hL a h.1) (recL_ss hL as h.2)
theorem recB_ss (hL : EnvNoLimbs lenv) : ∀ bs : List (List BinderName × LBTerm),
    noLimbsB bs = true → SSB R lenv lenv' bs (recB lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (recT_ss hL b h.1) (recB_ss hL bs h.2)
theorem recD_ss (hL : EnvNoLimbs lenv) : ∀ ds : List (@FixDef LBTerm),
    noLimbsD ds = true → SSD R lenv lenv' ds (recD lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (recT_ss hL b h.1) (recD_ss hL ds h.2)
end

theorem recProg_envSS {p : GlobalDeclarations × LBTerm} (hL : EnvNoLimbs p.1) :
    EnvSS R p.1 (recProg p).1 where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    simp only [recProg]
    unfold lookupConst at hl ⊢
    rw [find?_map_recDecl]
    revert hl
    cases e : p.1.find? (·.1 == c) with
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
        exact ⟨_, _, rfl, rfl, recT_ss hL b hn⟩
  ind i := by
    simp only [recProg]
    unfold lookupInd
    rw [find?_map_recDecl]
    cases p.1.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  ax c := by
    simp only [recProg]
    unfold lookupConst
    rw [find?_map_recDecl]
    cases p.1.find? (·.1 == c) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-- **Recursor inlining preserves the strict evaluation to an argument value**, for a
well-formed realizer. -/
theorem recProg_stageV {R : LcnfProof.Sim.Realizer} [RealizerWF R] {I : InductiveId → Bool}
    {p : GlobalDeclarations × LBTerm} (hc : shrinkCheck p = true) (hL : noLimbsProg p = true) :
    StageV R I recProg p := by
  intro w hw hv
  simp only [shrinkCheck, Bool.and_eq_true] at hc
  simp only [noLimbsProg, Bool.and_eq_true] at hL
  have hE := envNoLimbs_of_B hL.2
  obtain ⟨v', ev, sv, -⟩ := ss_evalR (NaturalModel.LBEvalFuel.bodiesClosed_of_B hc.2)
    (recProg_envSS hE) hv hc.1 (recT_ss hE p.2 hL.1)
  rw [hw.ss_eq sv] at ev
  exact ev

/-- **Recursor inlining preserves the strict evaluation to the encoding of a number**, for a
well-formed realizer. -/
theorem recProg_stageR {R : LcnfProof.Sim.Realizer} [RealizerWF R] {p : GlobalDeclarations × LBTerm}
    (hc : shrinkCheck p = true) (hL : noLimbsProg p = true) : StageR R recProg p :=
  (recProg_stageV (I := fun _ => false) hc hL).enc

/-- **Recursor inlining preserves the strict evaluation to the encoding of a number.** -/
theorem recProg_stageS {p : GlobalDeclarations × LBTerm} (hc : shrinkCheck p = true)
    (hL : noLimbsProg p = true) : StageS recProg p :=
  recProg_stageR hc hL

end Middle.LBoxNat
