import NaturalModel.Struct3.LitStruct
import NaturalModel.Struct3.SK.OracleRunX
import EraseProof.Test.NVLRun
import EraseProof.Test.NVLModel
import NaturalModel.Struct3.Emitted
import Metalean.SetTheory.Cardinal.Inaccessible

open Metalean.OldSet


set_option autoImplicit false

/-!
# `erS` and the emitted program, on the `NVL` test

The `NVL` test is the Lean program `e = Nat.rec (motive := fun _ => B) B.t (fun n ih => ih) 2` under
`nat := .peano` (`Test/NVLData.lean`). `#erase`'s entry point emits the program `p0`
(`Test/NVLRun.lean`, `hrun`, a kernel computation): the λ□ inductives `B` (`iidB`, `bodyB`) and
`Nat` (`iidN`, `bodyN`) and the main term `eL` (the minor premises let-bound around the λ□
fixpoint `recFix` of `Nat`'s block, applied to the numeral `natL 2`). Its translation is `tE`
(`tr_e`), which is the term `tBN` (`tE_eq`).

* `ρL`: the evaluation parameters whose λ□ environment is `p0`'s (`ρL_lenv`); `Nat`'s body
  `bodyN` is a `bodyGN` (`gNL`), so the generic certificates hold over `ρL` with `Nat` under
  the eraser's name `iidN` and `B` under `iidB` (`bEnvL`);
* `EpL`: the canonical erasure with these names (`EpSnocB`, `EpSnocG`), determined by
  the eraser's declarations;
* `asmL`: the assembly of `EN` (`B`, `Nat`), `openCasesX_EN`;
* `erS_tE`: the erasure `erS EpL (pfL EN)` of the translated term (kernel), and `nvl_alike`: the
  emitted main term `eL` and `erS EpL (pfL EN) tE` evaluate in `ρL` to the same λ□ value
  `construct iidB 1 []` (kernel runs).
-/

namespace NaturalModel.Struct3.EmitNVL

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses erSS_eq)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.LitStruct
open EraseProof.Test.NV1 (iidB bodyB bSig bBlock mB mT)
open EraseProof.Test.NVL (iidN bodyN nSig nBlock nBlock_wf p0 eL tE EN ζN)

universe u

/-! ## The λ□ environment of the emitted program -/

/-- The λ□ declarations of `p0`. -/
def lenvL : GlobalDeclarations :=
  [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (mutualBlockKername [`Nat], .inductiveDecl ⟨.finite, 0, [bodyN]⟩)]

theorem p0_eq : p0 = .untyped lenvL (some eL) := rfl

/-- The evaluation parameters over `p0`'s declarations. -/
def ρL : RParams := ⟨defaultFlags, lenvL, fun _ _ => .box, fun _ _ => .box⟩

theorem ρL_lenv : ρL.lenv = lenvL := rfl

/-- `Nat`'s λ□ body is a `bodyGN` with the arities `0`, `1`. -/
theorem gNL : GEnvC ρL iidN 2 (fun c => (fun _ => 0) c + c.val) :=
  ⟨⟨rfl, Erasure.nameToString `Nat, ![Erasure.nameToString `Nat.zero, Erasure.nameToString `Nat.succ], rfl⟩⟩

theorem bEnvL : BEnv ρL := ⟨rfl, rfl, rfl⟩

/-! ## The model -/

/-- `Nat` after `B`, under the eraser's name `iidN`. -/
def bNL : GBlk ρL where
  ζ := Sigs.nil.snoc (.inductive bSig)
  nl := 0
  np := 0
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 0
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidN
  genv := gNL
  I := castI eN nBlock

def LL : List (GBlk ρL) := [bNL]

theorem lokL : LOK LL where
  pw := List.pairwise_singleton _ _
  neB := by
    simp only [LL, List.mem_singleton]
    rintro b rfl
    exact nSigX_ne_bSig

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HL1 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρL) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LL).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HL : HeadSem ζN (MR hm hi ρL) :=
  (HL1 hm hi).snoc ((IndL hm hi LL).sem EraseProof.Test.NV1.E1 (HL1 hm hi) nBlock)

/-- The erasure of the empty environment. -/
def Ep0 : ErParams Sigs.nil where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

/-- **The erasure `erS` with the eraser's names**: `B` to `iidB`, `Nat` to `iidN`, `Nat.rec` to
`recGPI iidN`. -/
abbrev EpL : ErParams ζN :=
  EpSnocG (EpSnocB Ep0) iidN 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)

theorem hcL : EpL.Closed := EpSnocG_closed (EpSnocB_closed (closed_nil Ep0)) _ _ _ _ _ _

/-- **The assembly of `EN`** over the λ□ environment of `p0`. -/
theorem asmL : Asm hm hi LL EN (HL hm hi) EpL := by
  have a1 : Asm hm hi LL EraseProof.Test.NV1.E1 (HL1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact a1.snocG hm hi bNL (by simp [LL]) (EpSnocB_closed (closed_nil Ep0)) eN nBlock rfl
    (nBlock_wf _) (fun _ => 0) (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c)
    (fun _ _ => rfl)

theorem openCasesX_EN (A : Allow ζN) :
    OpenCasesX EN (HL hm hi) (SR hm hi ρL) EpL (NaturalModel.Struct3.canonPf EN) A :=
  openCasesX_asm hm hi lokL bEnvL (asmL hm hi) A

/-- The numeral the eraser emits for a literal under `nat := .peano` is `numX` at its name for
`Nat`. -/
theorem natL_eq : ∀ k, EraseProof.Test.NVL.natL k = numX iidN k
  | 0 => rfl
  | k + 1 => by rw [EraseProof.Test.NVL.natL, numX, natL_eq k]

/-! ## The two programs -/

open NaturalModel.Struct3.SK.NS (EBN tBN tBN_typed ABN)

theorem EN_eq : EN = EBN := rfl
theorem tE_eq : tE = tBN := rfl

/-- The erasure of the translated term, with the eraser's names (kernel). -/
theorem erS_tE : erS EpL (pfL EN) .nil tE =
    mkApps (.app (recGPI iidN 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0))
      (.app (.construct iidN 1 List.nil) (.app (.construct iidN 1 List.nil)
        (.construct iidN 0 List.nil))))
      (LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil) := by
  rw [← erSS_eq EpL (pfL EN) tE .nil tBN_frag]
  rfl

/-- The run of `erS` (kernel). -/
theorem erS_tE_eval : Ev ρL (erS EpL (pfL EN) .nil tE) (.construct iidB 1 List.nil) := by
  rw [erS_tE]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- The run of the emitted main term (kernel). -/
theorem eL_eval : Ev ρL eL (.construct iidB 1 List.nil) :=
  NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- **The emitted program and `erS` of the translated term evaluate alike** on the `NVL` test: in the λ□
environment of `p0`, both main terms have the value `construct iidB 1 []`. -/
theorem nvl_alike : ∃ v, Ev ρL eL v ∧ Ev ρL (erS EpL (pfL EN) .nil tE) v :=
  ⟨_, eL_eval, erS_tE_eval⟩

/-! ## The meta-theorem about the emitted program, on the `NVL` test -/

open NaturalModel.Struct3.SK.NS (hbBN wfBN)
open NaturalModel.Struct3.SK.GP (tBN_frag uses_tBN_X)
open NaturalModel.Struct3.Emitted (EmitSim emitSim_of_runs vdecide_struct_emitted)

theorem HSL : HeadSound EN (MR hm hi ρL) (HL hm hi) ν0 :=
  have h := (asmL hm hi).inv hm hi lokL bEnvL
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **`vdecide_struct_emitted` on the `NVL` test**: the run of the main term `eL` of the program that
the shipped erasure emits for `Nat.rec (motive := fun _ => B) B.t (fun n ih => ih) 2` determines
`⟦tE⟧ = ⟦B.t⟧` in the tower model of `EN` over `p0`'s λ□ environment. Every hypothesis is
discharged: the assembly (`asmL`, `lokL`, `bEnvL`), the run of the eraser (`hrun`), the typing,
fragment and allowed heads of the translated term (`tBN`), `hfo` (`hfo_BK`), the bridge
(`emitSim_of_runs` from the kernel runs `erS_tE_eval`, `eL_eval`) and the run (`eL_eval`). -/
theorem vdecide_nvl_emitted :
    den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil tE Fin.elim0 =
      den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil (mT (.there .here)) Fin.elim0 :=
  vdecide_struct_emitted hm hi lokL bEnvL (asmL hm hi) ABN EraseProof.Test.NVL.hrun p0_eq rfl
    tBN_typed tBN_frag uses_tBN_X
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρL wfBN (HSL hm hi) hbBN
      (wL_B hm hi lokL _ _) (fun _ _ _ _ _ _ => rfl))
    (emitSim_of_runs erS_tE_eval eL_eval) eL_eval

/-- **`vdecide_nvl_emitted` in the tower of Metalean's inaccessibles**: no hypothesis left. -/
theorem vdecide_nvl_emitted_metalean :
    den EN (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρL)
        (HL Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil tE
        Fin.elim0 =
      den EN (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρL)
        (HL Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT (.there .here)) Fin.elim0 :=
  vdecide_nvl_emitted Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible

end NaturalModel.Struct3.EmitNVL
