import NaturalModel.Struct3.SK.VBKC

/-!
# The recursor of `V` in λ□

`recHV = λ z s. fix rec. λ t. case t [z, λ e. s e (rec e)]`, its unfolding `fnV`, and its evaluation
at the two constructor values.
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ e. s e (rec e)]`. -/
def brsV (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: List.nil, .app (.app s (.bvar 0)) (.app (.bvar 2) (.bvar 0))) ::
    List.nil

def defsV (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidV, 0) (.bvar 0) (brsV z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ e. s e (rec e)]`. -/
def recHV : LBTerm := .lambda .anon (.lambda .anon (.fix (defsV (.bvar 3) (.bvar 3)) 0))

def fixV (zv sv : LBTerm) : LBTerm := .fix (defsV zv sv) 0

/-- The unfolded fixpoint. -/
def fnV (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidV, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: List.nil, .app (.app sv (.bvar 0)) (.app (fixV zv sv) (.bvar 0))) :: List.nil))

section EvV

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHV :
    csubst sv 0 (csubst zv 1 (.fix (defsV (.bvar 3) (.bvar 3)) 0)) = fixV zv sv := by
  simp [csubst, csubstD, csubstB, defsV, brsV, csubst_cl hz, csubst_cl hs, fixV]

theorem closed_fixV : closedn 0 (fixV zv sv) = true := by
  simp [fixV, closedn, closednD, closednB, defsV, brsV, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixV : cunfoldFix (defsV zv sv) 0 = some (0, fnV zv sv) := by
  simp [cunfoldFix, fixSubst, defsV, brsV, fnV, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixV]

theorem ev_fixV_app {f a av r : LBTerm} (hf : Ev ρV f (fixV zv sv)) (ha : Ev ρV a av)
    (hb : Ev ρV (.app (fnV zv sv) av) r) : Ev ρV (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixV hz hs) hb

theorem ev_headV {z s : LBTerm} (hez : Ev ρV z zv) (hes : Ev ρV s sv) :
    Ev ρV (.app (.app recHV z) s) (fixV zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsV (.bvar 3) (.bvar 3)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHV hz hs]; exact .atom rfl

theorem ev_fnV_base (hzf : Final ρV zv) :
    Ev ρV (.app (fnV zv sv) (.construct iidV 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_base ?_
  refine LBEval.iota (args := List.nil) rfl ev_base rfl rfl rfl rfl ?_
  convert (show LBEval ρV.fl ρV.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnV_step {w r : LBTerm} (hwf : Final ρV w) (hwc : closedn 0 w = true)
    (h : Ev ρV (.app (.app sv w) (.app (fixV zv sv) w)) r) :
    Ev ρV (.app (fnV zv sv) (.app (.construct iidV 1 List.nil) w)) r := by
  refine LBEval.beta (.atom rfl) (ev_step hwf.1) ?_
  refine LBEval.iota (args := w :: List.nil) rfl (ev_step hwf.1) rfl rfl rfl rfl ?_
  convert (show LBEval ρV.fl ρV.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixV hz hs), csubst_cl hwc]

end EvV

end NaturalModel.Struct3.SK.VB
