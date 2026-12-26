import NaturalModel.Struct3.SK.WBK

/-!
# The recursor of `W` in λ□

`recHW = λ z s. fix rec. λ t. case t [z, λ g. s g (λ b. rec (g b))]`: the canonical recursor of
`W | leaf | node (f : B → W)` as a λ□ fixpoint, its unfolding `fnW`, and its evaluation at the two
constructor values.
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.NatI (csubst_cl)

/-- The branches `[z, λ g. s g (λ b. rec (g b))]`. -/
def brsW (z s : LBTerm) : List (List BinderName × LBTerm) :=
  (List.nil, z) :: (.anon :: List.nil, .app (.app s (.bvar 0))
    (.lambda .anon (.app (.bvar 3) (.app (.bvar 1) (.bvar 0))))) :: List.nil

def defsW (z s : LBTerm) : List (@FixDef LBTerm) :=
  ⟨.anon, .lambda .anon (.case (iidW, 0) (.bvar 0) (brsW z s)), 0⟩ :: List.nil

/-- `λ z s. fix rec. λ t. case t [z, λ g. s g (λ b. rec (g b))]`. -/
def recHW : LBTerm := .lambda .anon (.lambda .anon (.fix (defsW (.bvar 3) (.bvar 3)) 0))

def fixW (zv sv : LBTerm) : LBTerm := .fix (defsW zv sv) 0

/-- The unfolded fixpoint. -/
def fnW (zv sv : LBTerm) : LBTerm :=
  .lambda .anon (.case (iidW, 0) (.bvar 0) ((List.nil, zv) ::
    (.anon :: List.nil, .app (.app sv (.bvar 0))
      (.lambda .anon (.app (fixW zv sv) (.app (.bvar 1) (.bvar 0))))) :: List.nil))

/-- The realizer of the induction hypothesis at a node with realizer `g`. -/
def ihW (zv sv g : LBTerm) : LBTerm := .lambda .anon (.app (fixW zv sv) (.app g (.bvar 0)))

section EvW

variable {zv sv : LBTerm} (hz : closedn 0 zv = true) (hs : closedn 0 sv = true)
include hz hs

theorem subst_recHW :
    csubst sv 0 (csubst zv 1 (.fix (defsW (.bvar 3) (.bvar 3)) 0)) = fixW zv sv := by
  simp [csubst, csubstD, csubstB, defsW, brsW, csubst_cl hz, csubst_cl hs, fixW]

theorem closed_fixW : closedn 0 (fixW zv sv) = true := by
  simp [fixW, closedn, closednD, closednB, defsW, brsW, TargetLift.closedn_mono _ 0 _ hz,
    TargetLift.closedn_mono _ 0 _ hs]

theorem cunfold_fixW : cunfoldFix (defsW zv sv) 0 = some (0, fnW zv sv) := by
  simp [cunfoldFix, fixSubst, defsW, brsW, fnW, substl, csubst, csubstB, csubst_cl hz,
    csubst_cl hs, fixW]

theorem ev_fixW_app {f a av r : LBTerm} (hf : Ev ρW f (fixW zv sv)) (ha : Ev ρW a av)
    (hb : Ev ρW (.app (fnW zv sv) av) r) : Ev ρW (.app f a) r :=
  LBEval.fix (argsv := List.nil) rfl hf ha (cunfold_fixW hz hs) hb

theorem ev_headW {z s : LBTerm} (hez : Ev ρW z zv) (hes : Ev ρW s sv) :
    Ev ρW (.app (.app recHW z) s) (fixW zv sv) := by
  refine LBEval.beta (na := .anon) (b := csubst zv 1 (.fix (defsW (.bvar 3) (.bvar 3)) 0))
    (LBEval.beta (.atom rfl) hez ?_) hes ?_
  · exact .atom rfl
  · rw [subst_recHW hz hs]; exact .atom rfl

theorem ev_fnW_leaf (hzf : Final ρW zv) :
    Ev ρW (.app (fnW zv sv) (.construct iidW 0 List.nil)) zv := by
  refine LBEval.beta (.atom rfl) ev_leaf ?_
  refine LBEval.iota (args := List.nil) rfl ev_leaf rfl rfl rfl rfl ?_
  convert (show LBEval ρW.fl ρW.lenv zv zv from hzf.1) using 1
  simp [iotaRed, substl, csubst_cl hz]

theorem ev_fnW_node {g r : LBTerm} (hgf : Final ρW g) (hgc : closedn 0 g = true)
    (h : Ev ρW (.app (.app sv g) (ihW zv sv g)) r) :
    Ev ρW (.app (fnW zv sv) (.app (.construct iidW 1 List.nil) g)) r := by
  refine LBEval.beta (.atom rfl) (ev_node hgf.1) ?_
  refine LBEval.iota (args := g :: List.nil) rfl (ev_node hgf.1) rfl rfl rfl rfl ?_
  convert (show LBEval ρW.fl ρW.lenv _ r from h) using 1
  simp [iotaRed, substl, csubst, csubst_cl hs, csubst_cl (closed_fixW hz hs), ihW, csubst_cl hgc]

theorem closed_ihW {g : LBTerm} (hgc : closedn 0 g = true) : closedn 0 (ihW zv sv g) = true := by
  simp [ihW, closedn, TargetLift.closedn_mono _ 0 _ (closed_fixW hz hs),
    TargetLift.closedn_mono _ 0 _ hgc]

theorem final_ihW {g : LBTerm} : Final ρW (ihW zv sv g) :=
  ⟨.atom rfl, fun _ h => Test.LBEval.deterministic h (.atom rfl)⟩

/-- The induction hypothesis applied to a value: `g vb` evaluates to `w`, the fixpoint at `w`. -/
theorem ev_ihW {g vb w r : LBTerm} (hgc : closedn 0 g = true) (hvb : Final ρW vb)
    (hvbc : closedn 0 vb = true) (hg : Ev ρW (.app g vb) w)
    (hr : Ev ρW (.app (fnW zv sv) w) r) :
    Ev ρW (.app (ihW zv sv g) vb) r := by
  refine LBEval.beta (.atom rfl) hvb.1 ?_
  have e : csubst vb 0 (.app (fixW zv sv) (.app g (.bvar 0))) =
      .app (fixW zv sv) (.app g vb) := by
    simp [csubst, csubst_cl (closed_fixW hz hs), csubst_cl hgc]
  rw [e]
  exact ev_fixW_app hz hs (.atom rfl) hg hr

end EvW

end NaturalModel.Struct3.SK.WB
