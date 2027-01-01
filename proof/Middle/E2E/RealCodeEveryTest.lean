import Middle.E2E.RealCodeNot
import PureVeir.WeakForm.EmitOk

/-!
# Test: the conclusion of the end theorem can say nothing about the function

In the model's own code `afin 2` of `Fin 2` each element has the realizer `□`. So one program, `fun _ => □`, computes a realizer of every
function `F : Fin 2 → Fin 2` (`comp_every`). This data is first-order and exact (`boxData`, `boxData_exact`), and all premises of
`realizable_code_data` hold (`every_code`). The value `F x` and the value `G y` have the same encoding, for all `F G x y` (`enc_const`).

The test shows that `FoData.Exact` asks that an element has one realizer, not that different elements have different ones. The conclusion of
the theorem determines `F x` only if the encoding separates the values, as it does in `boolData_separates` and `finData_separates`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)
open LcnfProof.PassB.Instance3 (outOf eq_ok_outOf)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof.RcMain (progC rcFragB compB)
open PureVeir.Proof.RcMain.Free (LiveB cntMode)
open PureVeir.Proof.Mpn (checkedRun_ok)
open PureVeir.Proof.Mpn.Cnt (cntStart rtCnt_cntRuntime)
open PureVeir.Proof.Loop (idealK_runs idealK_arrRuns)

namespace RealCode.EveryTest
open RealCode RealCode.Not

attribute [local instance] cntStart cntMode

/-- `fun _ => □`. -/
def TB : LBTerm := .lambda .anon .box

theorem sideB : closedn 0 TB = true ∧ G0.wfix TB = true ∧ inputCheck LN TB = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

@[irreducible] def outB : PassBOut := outOf (passBOut LN TB)
theorem outB_eq : passBOut LN TB = .ok outB := by
  unfold outB
  exact eq_ok_outOf (by decide +kernel)

theorem TB_run : NaturalModel.LBEvalFuel.lbEvalFuel 100 LN TB = some TB := by krfl
theorem box_run : NaturalModel.LBEvalFuel.lbEvalFuel 100 LN .box = some .box := by krfl
theorem appB_run : NaturalModel.LBEvalFuel.lbEvalFuel 100 LN (.app TB .box) = some .box := by krfl

/-- **One program computes a realizer of every function** `Fin 2 → Fin 2`, at the code `afin 2` of the assembly model. -/
theorem comp_every (F : AEl (api.{0} ρN (afin 2) fun _ => afin 2)) : Comp ρN (api ρN (afin 2) fun _ => afin 2) F TB := by
  refine ⟨⟨TB, run_ev TB_run⟩, fun w hw => ?_⟩
  obtain rfl := ev_det hw (run_ev TB_run)
  refine ⟨final_of_run TB_run, sideB.1, final_of_run TB_run, sideB.1, fun x vx _ _ hx => ?_⟩
  obtain rfl : vx = .box := hx
  refine ⟨⟨_, run_ev appB_run⟩, fun w hw => ?_⟩
  obtain rfl := ev_det hw (run_ev appB_run)
  exact ⟨final_of_run box_run, by decide, rfl⟩

/-- `afin n` is first-order data. -/
noncomputable def boxData (n : Nat) : FoData.{0} ρN outB (afin n) where
  val _ := .box
  img _ := .pap boxName List.nil
  fo _ := .box
  real _ := rfl
  final _ := final_of_run box_run
  rep _ := .box

theorem boxData_exact (n : Nat) : (boxData n).Exact := fun _ _ h => h.1

/-- **The encoding of `F x` is that of `G y`**, for all `F`, `G`, `x`, `y`. -/
theorem enc_const (F G : AEl (api.{0} ρN (afin 2) fun _ => afin 2)) (x y : AEl (afin.{0} 2)) :
    (boxData 2).enc (fn F x) = (boxData 2).enc (fn G y) := rfl

/-- The declarations of which the program makes closures. -/
def CsB : List Name := outB.decls.toList.filterMap fun d => if d.params.size = 0 then none else some d.name

theorem fragB : rcFragB outB.decls.toList CsB List.nil = true := by unfold CsB outB; decide +kernel

theorem compB_out : compB outB.decls.toList = true := by
  refine EmitOk.compB_of_emitB ?_
  unfold outB; decide +kernel

theorem linkedB (F : Nat) : letI := rtE F; CntLinked TE outB.decls.toList CsB List.nil mainName :=
  letI := rtE F
  { tptr := ⟨default, rfl⟩, tint := fun _ => ⟨_, rfl⟩, frag := fragB, comp := compB_out
    tags := fun _ => by unfold outB; decide +kernel
    big := fun _ => by unfold CsB outB; decide +kernel
    rt := rtCnt_cntRuntime (T := TE) (checkedRun_ok TE) (fun _ => ⟨_, rfl⟩) ⟨default, rfl⟩ F idealK_runs idealK_arrRuns
    mem := by unfold outB; decide +kernel, ar := by unfold outB; decide +kernel }

/-- **All premises of `realizable_code_data` hold together**, for every `F` and this one program. -/
theorem every_code (F : AEl (api.{0} ρN (afin 2) fun _ => afin 2)) :
    ∃ g, (pureRun (progC outB.decls.toList) mainName).Res g ∧
      ∀ x, (pureStr (progC outB.decls.toList)).app g ((boxData 2).enc x) ((boxData 2).enc (fn F x)) :=
  letI := rtE 0
  letI : LiveB := ⟨0⟩
  let ⟨g, h1, h2, _⟩ := realizable_code_data (ρ := ρN) ⟨rfl, rfl⟩ side.1.1 side.1.2 sideB.1 sideB.2.1 outB_eq sideB.2.2 (comp_every F)
    (boxData 2) (fun _ => boxData 2) (fun _ => boxData_exact 2) (linkedB 0) 0 0 0
  ⟨g, h1, h2⟩

end RealCode.EveryTest
