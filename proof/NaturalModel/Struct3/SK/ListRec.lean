import NaturalModel.Struct3.SK.ListKC

/-!
# The recursor of `List` in λ□

`recHL = λ z s. fix rec. λ t. case t [z, λ a l. s a l (rec l)]`, its unfolding `fnL`, and its
evaluation at the two constructor values.
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ a l. s a l (rec l)]`. -/
def brsL (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: .anon :: List.nil,
    .app (.app (.app s (.bvar 1)) (.bvar 0)) (.app (.bvar 3) (.bvar 0))) :: List.nil

def defsL (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidL, 0) (.bvar 0) (brsL z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ a l. s a l (rec l)]`. -/
def recHL : LBTerm := .lambda .anon (.lambda .anon (.fix (defsL (.bvar 3) (.bvar 4)) 0))

def fixL (zv sv : LBTerm) : LBTerm := .fix (defsL zv sv) 0

/-- The unfolded fixpoint. -/
def fnL (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidL, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: .anon :: List.nil, .app (.app (.app sv (.bvar 1)) (.bvar 0))
      (.app (fixL zv sv) (.bvar 0))) :: List.nil))

section EvL

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHL :
    csubst sv 0 (csubst zv 1 (.fix (defsL (.bvar 3) (.bvar 4)) 0)) = fixL zv sv := by
  simp [csubst, csubstD, csubstB, defsL, brsL, csubst_cl hz, csubst_cl hs, fixL]

theorem closed_fixL : closedn 0 (fixL zv sv) = true := by
  simp [fixL, closedn, closednD, closednB, defsL, brsL, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixL : cunfoldFix (defsL zv sv) 0 = some (0, fnL zv sv) := by
  simp [cunfoldFix, fixSubst, defsL, brsL, fnL, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixL]

theorem ev_fixL_app {f a av r : LBTerm} (hf : Ev ρL f (fixL zv sv)) (ha : Ev ρL a av)
    (hb : Ev ρL (.app (fnL zv sv) av) r) : Ev ρL (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixL hz hs) hb

theorem ev_headL {z s : LBTerm} (hez : Ev ρL z zv) (hes : Ev ρL s sv) :
    Ev ρL (.app (.app recHL z) s) (fixL zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsL (.bvar 3) (.bvar 4)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHL hz hs]; exact .atom rfl

theorem ev_fnL_nil (hzf : Final ρL zv) :
    Ev ρL (.app (fnL zv sv) (.construct iidL 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_nil ?_
  refine LBEval.iota (args := List.nil) rfl ev_nil rfl rfl rfl rfl ?_
  convert (show LBEval ρL.fl ρL.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnL_cons {wa wt r : LBTerm} (haf : Final ρL wa) (hac : closedn 0 wa = true)
    (htf : Final ρL wt) (htc : closedn 0 wt = true)
    (h : Ev ρL (.app (.app (.app sv wa) wt) (.app (fixL zv sv) wt)) r) :
    Ev ρL (.app (fnL zv sv) (consV wa wt)) r := by
  refine LBEval.beta (.atom rfl) (ev_cons haf.1 htf.1) ?_
  refine LBEval.iota (args := wa :: wt :: List.nil) rfl (ev_cons haf.1 htf.1) rfl rfl
    (by simp [bodyL]) rfl ?_
  convert (show LBEval ρL.fl ρL.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixL hz hs), csubst_cl hac,
    csubst_cl htc]

end EvL

end NaturalModel.Struct3.SK.LB
