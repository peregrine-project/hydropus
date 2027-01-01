import Middle.InstSpec.Redirect
import Middle.Shrink.Red.Pass

/-!
# The removal of shadowed declarations

A second run of M1–M9 makes some of its names again (`PGLift.lifted_0`), in front of those of the first run. Every lookup finds the
first declaration of a name, but `fcProg` refuses a program with two declarations of one name. `unshadowProg` keeps the first one.

* `find?_unshadow`: every lookup is unchanged;
* `rr_refl`: the relation `RR` of the local reducer is reflexive on terms without the binder `limbs`;
* `unshadowProg_stageV`: hence the values are unchanged, by the simulation of `RR`.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)

namespace Middle.Red

open Middle.InstSpec (kn_beq_iff)
open Middle.LBoxNat

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-- The first declaration of each name. -/
def unshadow : GlobalDeclarations → GlobalDeclarations
  | [] => []
  | d :: L => d :: (unshadow L).filter (·.1 != d.1)

/-- **The program without its shadowed declarations**, if it passes the check `inv0`. -/
def unshadowProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  if inv0 p then (unshadow p.1, p.2) else p

theorem find?_unshadow (k : Kername) : ∀ L : GlobalDeclarations,
    (unshadow L).find? (·.1 == k) = L.find? (·.1 == k)
  | [] => rfl
  | d :: L => by
    simp only [unshadow, List.find?_cons]
    cases h : d.1 == k with
    | true => rfl
    | false =>
      simp only [List.find?_filter, ← find?_unshadow k L]
      congr 1
      funext a
      cases ha : a.1 == k with
      | false => simp
      | true =>
        have e := kn_beq_iff.mp ha
        have : (a.1 == d.1) = false := by
          cases hd : a.1 == d.1 with
          | false => rfl
          | true =>
            have e' := kn_beq_iff.mp hd
            rw [← e', e] at h
            rw [kn_beq_iff.mpr rfl] at h
            cases h
        simp [bne, this]

theorem lookupConst_unshadow (L : GlobalDeclarations) (c : Kername) :
    lookupConst (unshadow L) c = lookupConst L c := by
  simp only [lookupConst, find?_unshadow]

theorem lookupInd_unshadow (L : GlobalDeclarations) (i : InductiveId) :
    lookupInd (unshadow L) i = lookupInd L i := by
  simp only [lookupInd, find?_unshadow]

mutual
/-- **Every term without the binder `limbs` is related to itself.** -/
theorem rr_refl : ∀ t : LBTerm, noLimbs t = true → RR R lenv lenv' t t
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .const kn, _ => .const kn
  | .prim p, _ => .prim p
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (rr_refl b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (rr_refl b h.1) (rr_refl c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .app (rr_refl f h.1) (rr_refl a h.2)
  | .construct _ _ as, h => .construct (rrL_refl as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (rr_refl d h.1) (rrB_refl bs h.2)
  | .proj _ d, h => .proj (rr_refl d (by simpa [noLimbs] using h))
  | .fix ds _, h => .fix (rrD_refl ds (by simpa [noLimbs] using h))
theorem rrL_refl : ∀ as : List LBTerm, noLimbsL as = true → RRL R lenv lenv' as as
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (rr_refl a h.1) (rrL_refl as h.2)
theorem rrB_refl : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → RRB R lenv lenv' bs bs
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (rr_refl b h.1) (rrB_refl bs h.2)
theorem rrD_refl : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → RRD R lenv lenv' ds ds
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (rr_refl b h.1) (rrD_refl ds h.2)
end

theorem unshadow_rr (hL : EnvNoLimbs lenv) : EnvRR R lenv (unshadow lenv) where
  const c cb b hl hb := ⟨cb, b, by rw [lookupConst_unshadow]; exact hl, hb, rr_refl b (hL _ _ _ hl hb)⟩
  ind := lookupInd_unshadow lenv
  ax c := by rw [lookupConst_unshadow]

/-- **The removal preserves the strict evaluation to an argument value.** -/
theorem unshadowProg_stageV [RealizerWF R] {I : InductiveId → Bool} (p : GlobalDeclarations × LBTerm) :
    StageV R I unshadowProg p := by
  intro w hw hv
  unfold unshadowProg
  split
  · rename_i h
    have h1 := inv0_spec h
    simp only [Middle.shrinkCheck, noLimbsProg, Bool.and_eq_true] at h1
    obtain ⟨v', ev, sv, -⟩ := rr_eval (inv0_bodiesClosed h) (unshadow_rr (inv0_envNoLimbs h)) hv h1.1.1
      (rr_refl p.2 h1.2.1)
    rw [rarg_rr_eq hw sv] at ev
    exact ev
  · exact hv

end Middle.Red
