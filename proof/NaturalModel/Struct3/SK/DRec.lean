import NaturalModel.Struct3.SK.DBKC

/-!
# The recursor of `D` in λ□

`recHD = λ z s. fix rec. λ t. case t [z, λ b d. s b d (rec d)]`, its unfolding `fnD`, and its
evaluation at the two constructor values.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ b d. s b d (rec d)]`. -/
def brsD (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: .anon :: List.nil,
    .app (.app (.app s (.bvar 1)) (.bvar 0)) (.app (.bvar 3) (.bvar 0))) :: List.nil

def defsD (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidD, 0) (.bvar 0) (brsD z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ b d. s b d (rec d)]`. -/
def recHD : LBTerm := .lambda .anon (.lambda .anon (.fix (defsD (.bvar 3) (.bvar 4)) 0))

def fixD (zv sv : LBTerm) : LBTerm := .fix (defsD zv sv) 0

/-- The unfolded fixpoint. -/
def fnD (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidD, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: .anon :: List.nil, .app (.app (.app sv (.bvar 1)) (.bvar 0))
      (.app (fixD zv sv) (.bvar 0))) :: List.nil))

section EvD

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHD :
    csubst sv 0 (csubst zv 1 (.fix (defsD (.bvar 3) (.bvar 4)) 0)) = fixD zv sv := by
  simp [csubst, csubstD, csubstB, defsD, brsD, csubst_cl hz, csubst_cl hs, fixD]

theorem closed_fixD : closedn 0 (fixD zv sv) = true := by
  simp [fixD, closedn, closednD, closednB, defsD, brsD, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixD : cunfoldFix (defsD zv sv) 0 = some (0, fnD zv sv) := by
  simp [cunfoldFix, fixSubst, defsD, brsD, fnD, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixD]

theorem ev_fixD_app {f a av r : LBTerm} (hf : Ev ρD f (fixD zv sv)) (ha : Ev ρD a av)
    (hb : Ev ρD (.app (fnD zv sv) av) r) : Ev ρD (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixD hz hs) hb

theorem ev_headD {z s : LBTerm} (hez : Ev ρD z zv) (hes : Ev ρD s sv) :
    Ev ρD (.app (.app recHD z) s) (fixD zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsD (.bvar 3) (.bvar 4)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHD hz hs]; exact .atom rfl

theorem ev_fnD_base (hzf : Final ρD zv) :
    Ev ρD (.app (fnD zv sv) (.construct iidD 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_baseD ?_
  refine LBEval.iota (args := List.nil) rfl ev_baseD rfl rfl rfl rfl ?_
  convert (show LBEval ρD.fl ρD.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnD_step {wa wt r : LBTerm} (haf : Final ρD wa) (hac : closedn 0 wa = true)
    (htf : Final ρD wt) (htc : closedn 0 wt = true)
    (h : Ev ρD (.app (.app (.app sv wa) wt) (.app (fixD zv sv) wt)) r) :
    Ev ρD (.app (fnD zv sv) (stepV wa wt)) r := by
  refine LBEval.beta (.atom rfl) (ev_stepD haf.1 htf.1) ?_
  refine LBEval.iota (args := wa :: wt :: List.nil) rfl (ev_stepD haf.1 htf.1) rfl rfl
    (by simp [bodyD]) rfl ?_
  convert (show LBEval ρD.fl ρD.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixD hz hs), csubst_cl hac,
    csubst_cl htc]

end EvD

end NaturalModel.Struct3.SK.DB
