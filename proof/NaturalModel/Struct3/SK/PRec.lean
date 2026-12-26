import NaturalModel.Struct3.SK.PBKC

/-!
# The recursor of `VecB` in λ□

`recHP = λ z s. fix rec. λ t. case t [z, λ b a v. s b a v (rec v)]`, its unfolding `fnP`, and its
evaluation at the two constructor values.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ b a v. s b a v (rec v)]`. -/
def brsP (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: .anon :: .anon :: List.nil,
    .app (.app (.app (.app s (.bvar 2)) (.bvar 1)) (.bvar 0)) (.app (.bvar 4) (.bvar 0))) :: List.nil

def defsP (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidP, 0) (.bvar 0) (brsP z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ b a v. s b a v (rec v)]`. -/
def recHP : LBTerm := .lambda .anon (.lambda .anon (.fix (defsP (.bvar 3) (.bvar 5)) 0))

def fixP (zv sv : LBTerm) : LBTerm := .fix (defsP zv sv) 0

/-- The unfolded fixpoint. -/
def fnP (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidP, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: .anon :: .anon :: List.nil, .app (.app (.app (.app sv (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.app (fixP zv sv) (.bvar 0))) :: List.nil))

section EvP

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHP :
    csubst sv 0 (csubst zv 1 (.fix (defsP (.bvar 3) (.bvar 5)) 0)) = fixP zv sv := by
  simp [csubst, csubstD, csubstB, defsP, brsP, csubst_cl hz, csubst_cl hs, fixP]

theorem closed_fixP : closedn 0 (fixP zv sv) = true := by
  simp [fixP, closedn, closednD, closednB, defsP, brsP, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixP : cunfoldFix (defsP zv sv) 0 = some (0, fnP zv sv) := by
  simp [cunfoldFix, fixSubst, defsP, brsP, fnP, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixP]

theorem ev_fixP_app {f a av r : LBTerm} (hf : Ev ρP f (fixP zv sv)) (ha : Ev ρP a av)
    (hb : Ev ρP (.app (fnP zv sv) av) r) : Ev ρP (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixP hz hs) hb

theorem ev_headP {z s : LBTerm} (hez : Ev ρP z zv) (hes : Ev ρP s sv) :
    Ev ρP (.app (.app recHP z) s) (fixP zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsP (.bvar 3) (.bvar 5)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHP hz hs]; exact .atom rfl

theorem ev_fnP_nil (hzf : Final ρP zv) :
    Ev ρP (.app (fnP zv sv) (.construct iidP 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_nilP ?_
  refine LBEval.iota (args := List.nil) rfl ev_nilP rfl rfl rfl rfl ?_
  convert (show LBEval ρP.fl ρP.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnP_cons {wb wa wv r : LBTerm} (hbf : Final ρP wb) (hbc : closedn 0 wb = true)
    (haf : Final ρP wa) (hac : closedn 0 wa = true)
    (hvf : Final ρP wv) (hvc : closedn 0 wv = true)
    (h : Ev ρP (.app (.app (.app (.app sv wb) wa) wv) (.app (fixP zv sv) wv)) r) :
    Ev ρP (.app (fnP zv sv) (consP wb wa wv)) r := by
  refine LBEval.beta (.atom rfl) (ev_consP hbf.1 haf.1 hvf.1) ?_
  refine LBEval.iota (args := wb :: wa :: wv :: List.nil) rfl (ev_consP hbf.1 haf.1 hvf.1) rfl rfl
    (by simp [bodyP]) rfl ?_
  convert (show LBEval ρP.fl ρP.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixP hz hs), csubst_cl hbc,
    csubst_cl hac, csubst_cl hvc]
end EvP

end NaturalModel.Struct3.SK.PV
