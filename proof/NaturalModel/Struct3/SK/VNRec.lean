import NaturalModel.Struct3.SK.VNKC

/-!
# The recursor of `Vec` in λ□

`recHVn = λ z s. fix rec. λ t. case t [z, λ k a v. s k a v (rec v)]`, its unfolding `fnVn`, and
its evaluation at the two constructor values (as `PRec.lean` for `VecB`).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ b a v. s b a v (rec v)]`. -/
def brsVn (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: .anon :: .anon :: List.nil,
    .app (.app (.app (.app s (.bvar 2)) (.bvar 1)) (.bvar 0)) (.app (.bvar 4) (.bvar 0))) :: List.nil

def defsVn (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidV, 0) (.bvar 0) (brsVn z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ b a v. s b a v (rec v)]`. -/
def recHVn : LBTerm := .lambda .anon (.lambda .anon (.fix (defsVn (.bvar 3) (.bvar 5)) 0))

def fixVn (zv sv : LBTerm) : LBTerm := .fix (defsVn zv sv) 0

/-- The unfolded fixpoint. -/
def fnVn (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidV, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: .anon :: .anon :: List.nil, .app (.app (.app (.app sv (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (fixVn zv sv) (.bvar 0))) :: List.nil))

section EvP

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHVn :
    csubst sv 0 (csubst zv 1 (.fix (defsVn (.bvar 3) (.bvar 5)) 0)) = fixVn zv sv := by
  simp [csubst, csubstD, csubstB, defsVn, brsVn, csubst_cl hz, fixVn]

theorem closed_fixVn : closedn 0 (fixVn zv sv) = true := by
  simp [fixVn, closedn, closednD, closednB, defsVn, brsVn, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixVn : cunfoldFix (defsVn zv sv) 0 = some (0, fnVn zv sv) := by
  simp [cunfoldFix, fixSubst, defsVn, brsVn, fnVn, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixVn]

theorem ev_fixVn_app {f a av r : LBTerm} (hf : Ev ρV f (fixVn zv sv)) (ha : Ev ρV a av)
    (hb : Ev ρV (.app (fnVn zv sv) av) r) : Ev ρV (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixVn hz hs) hb

theorem ev_headVn {z s : LBTerm} (hez : Ev ρV z zv) (hes : Ev ρV s sv) :
    Ev ρV (.app (.app recHVn z) s) (fixVn zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsVn (.bvar 3) (.bvar 5)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHVn hz hs]; exact .atom rfl

theorem ev_fnVn_nil (hzf : Final ρV zv) :
    Ev ρV (.app (fnVn zv sv) (.construct iidV 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_nilV ?_
  refine LBEval.iota (args := List.nil) rfl ev_nilV rfl rfl rfl rfl ?_
  convert (show LBEval ρV.fl ρV.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnVn_cons {wb wa wv r : LBTerm} (hbf : Final ρV wb) (hbc : closedn 0 wb = true)
    (haf : Final ρV wa) (hac : closedn 0 wa = true)
    (hvf : Final ρV wv) (hvc : closedn 0 wv = true)
    (h : Ev ρV (.app (.app (.app (.app sv wb) wa) wv) (.app (fixVn zv sv) wv)) r) :
    Ev ρV (.app (fnVn zv sv) (consVn wb wa wv)) r := by
  refine LBEval.beta (.atom rfl) (ev_consV hbf.1 haf.1 hvf.1) ?_
  refine LBEval.iota (args := wb :: wa :: wv :: List.nil) rfl (ev_consV hbf.1 haf.1 hvf.1) rfl rfl
    (by simp [bodyV]) rfl ?_
  convert (show LBEval ρV.fl ρV.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixVn hz hs), 
    csubst_cl hac, csubst_cl hvc]
end EvP

end NaturalModel.Struct3.SK.VN
