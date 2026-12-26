import NaturalModel.Struct3.SK.GenRecBThen
import NaturalModel.Struct3.SK.NatSKRun
import NaturalModel.Struct3.OracleLvl

open Metalean.OldSet

/-!
# A kernel-checked run in a model of the generic theorems

`vdecide_structX`: `vdecide_struct` for `OpenCasesX` (`real_fundamentalX`), and
`vdecide_structX_oracle` at any correct oracle. In the environment `EBN` (`B`, then `Nat`),
with the model of `OCB_gen` (`HB1I hm hi eN nBlock` over `ρG 2 …`, the erasure `EpB1`, one λ□
inductive for `Nat` next to `B`) and the oracle by level inference `pfL EBN`: the program
`tBN := Nat.rec (motive := fun _ => B) B.t (fun _ ih => ih) 2`;

* `erS_tBN_X`: its erasure, computed by the kernel (`erSS_eq`, `rfl`);
* `tBN_eval_X`: its run (the fuel evaluator of λ□ and its soundness, `rfl`), to
  `construct iidB 1 []`;
* `vdecide_tBN_X`: `⟦tBN⟧ = ⟦B.t⟧` in that model, from `OCBNg`, `hfo_BK` and the run.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3 (InFrag erSS_eq pfL pfL_ok erS_agree uses_agree)
open NaturalModel.Struct3.SK.IB (EB ζB wfB)
open NaturalModel.Struct3.SK.NS (EBN ζBN ηBN ηNN hbBN wfBN tBN tBN_typed uses_tBN ABN ihB twoBN
  minsBN mvNB)

universe u

section vd

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {A : Allow ζ}

/-- **`vdecide_struct` for `OpenCasesX`.** -/
theorem vdecide_structX {pf : ProofOracle ζ} (hE : EnvWF E) (HS : HeadSound E M H ν0)
    (hpf : OracleOK E pf) (hc : Ep.Closed) (OC : OpenCasesX E H S Ep pf A) {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den E M H ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den E M H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E M H ν0 Ctx.nil t Fin.elim0 = den E M H ν0 Ctx.nil ttrue Fin.elim0 :=
  hfo _ (((real_fundamentalX hE HS hpf hc OC hty) .nil).1 hu Fin.elim0 List.nil rfl |>.2 _ hev).2

/-- **`vdecide_structX` with the run and `Uses` at any correct oracle**, `OpenCasesX` at
`canonPf`, the main term in the fragment. -/
theorem vdecide_structX_oracle {pf : ProofOracle ζ} (hE : EnvWF E) (HS : HeadSound E M H ν0)
    (hpf : OracleOK E pf) (hc : Ep.Closed) (OC : OpenCasesX E H S Ep (canonPf E) A)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses pf A Ctx.nil t)
    {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den E M H ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den E M H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E M H ν0 Ctx.nil t Fin.elim0 = den E M H ν0 Ctx.nil ttrue Fin.elim0 := by
  refine vdecide_structX hE HS (canonPf_ok hE) hc OC hty
    ((uses_agree hE hpf (canonPf_ok hE) A t .nil hty hfr).1 hu) hfo ?_
  rw [← erS_agree hE hpf (canonPf_ok hE) Ep t .nil hty hfr]
  exact hev

end vd

/-! ## The run in `EBN` -/

open NaturalModel.Struct3.VDecideB (closednB_brs0) in
/-- `EpB1` is closed. -/
theorem hcB1 {ι : IndSig} {N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
    (flN : Nat → Nat → Nat) : (EpB1 (ι := ι) N k j ar flN).Closed where
  cst _ := rfl
  ctor η _ _ _ _ h := by
    cases η with
    | here => exact NatI.closedn_mkApps' rfl h
    | there η => exact NatI.closedn_mkApps' rfl h
  recr η _ _ _ _ hms hm := by
    cases η with
    | here =>
      refine NatI.closedn_mkApps' ?_ hms
      simp only [closedn, Bool.and_eq_true]
      exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _), hm⟩
    | there η =>
      simp only [EpB1, EpB0, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- The erasure of `EBN` in the model of `OCB_gen`. -/
abbrev EpBNX : ErParams ζBN :=
  EpB1 (ι := nSig) 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)

/-- The λ□ environment. -/
abbrev ρBNX : RParams := ρG 2 (fun c => (fun _ => 0) c + c.val)

theorem tBN_frag : InFrag tBN := by
  refine ⟨fun s c => ?_, ?_⟩
  · fin_cases s; fin_cases c
    · exact ⟨fun f => f.elim0, fun f => f.elim0⟩
    · show InFrag ihB
      trivial
  · exact ⟨fun f => f.elim0, fun f => by
      fin_cases f; exact ⟨fun f => f.elim0, fun f => by
        fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩⟩⟩

/-- **The erasure of `tBN` at the oracle `pfL EBN`, computed by the kernel.** -/
theorem erS_tBN_X : erS EpBNX (pfL EBN) .nil tBN =
    mkApps (.app (recGPI iidG 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0))
      (.app (.construct iidG 1 List.nil) (.app (.construct iidG 1 List.nil)
        (.construct iidG 0 List.nil))))
      (LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil) := by
  rw [← erSS_eq EpBNX (pfL EBN) tBN .nil tBN_frag]
  rfl

/-- The run of the erasure (checked by the kernel). -/
theorem tBN_eval_X : Ev ρBNX (erS EpBNX (pfL EBN) .nil tBN) (.construct iidB 1 List.nil) := by
  rw [erS_tBN_X]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

theorem uses_tBN_X : Uses (pfL EBN) ABN Ctx.nil tBN :=
  (uses_agree wfBN (canonPf_ok wfBN) (pfL_ok wfBN) ABN tBN .nil tBN_typed tBN_frag).1 uses_tBN

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`⟦tBN⟧ = ⟦B.t⟧` in the model of the generic theorems**, from the run at the oracle by level
inference. -/
theorem vdecide_tBN_X :
    den EBN (MR hm hi ρBNX) (HB1I hm hi eN nBlock) ν0 Ctx.nil tBN Fin.elim0 =
      den EBN (MR hm hi ρBNX) (HB1I hm hi eN nBlock) ν0 Ctx.nil (mT ηBN) Fin.elim0 := by
  have hE := wfBN
  have HS := HSB1I hm hi eN nBlock (nBlock_wf _)
  refine vdecide_structX_oracle hE HS (pfL_ok hE) (hcB1 _) (OCBNg hm hi ABN) tBN_typed tBN_frag
    uses_tBN_X ?_ tBN_eval_X
  exact BSK.hfo_BK hm hi ρBNX hE HS hbBN (hWB1B hm hi eN nBlock nSigX_ne_bSig _ _)
    (fun s c us pv fv rv => rfl)

end NaturalModel.Struct3.SK.GP
