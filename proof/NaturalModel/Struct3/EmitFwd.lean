import NaturalModel.Struct3.MultiBlock

set_option autoImplicit false

/-!
# The bridge in the forward direction

`EmitSim ρ s tb` (`Emitted.lean`) asks that every value of the emitted main term `tb` be a value of
the program `s`. The forward direction `EmitFwd ρ s tb` asks that every value of `s` be a
value of `tb`. With total correctness (`real_fundamentalX` gives `Comp`, whose first
component is a value of `s`: `erS_runs_asm`) and determinism, the forward direction suffices:
`vdecide_asm_fwd`.

The forward direction is the one that can hold for a β-expanded `casesOn`. The erasure `erS` of a
saturated `T.casesOn` is `tC m b f₁ … fₖ`, with `tC` a λ-abstraction over a `case`; call-by-value
evaluates every minor premise `fᵢ` before the `case` selects one. The shipped erasure's `case b [f₁, …, fₖ]`
evaluates only the selected one. The converse of the forward direction fails when an unselected
minor premise has no value; the forward direction itself is not proved here for a β-expanded
`casesOn` under λ.
-/

namespace NaturalModel.Struct3.EmitFwd

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses ProofOracle real_fundamentalX canonPf
  canonPf_ok uses_agree erS_agree)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi

universe u

/-- **The forward bridge**: every value of STRUCT's program `s` is a value of the emitted main
term `tb`, in the evaluation parameters `ρ`. -/
def EmitFwd (ρ : RParams) (s tb : LBTerm) : Prop := ∀ w, Ev ρ s w → Ev ρ tb w

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

/-- **STRUCT's erasure of a closed term of an assembled environment has a value** (the first
component of `Comp` in `real_fundamentalX`). -/
theorem erS_runs_asm {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep) (A : Allow ζ)
    {t tB : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) :
    ∃ w, Ev ρ (erS Ep (pfL E) Ctx.nil t) w := by
  have h := hA.inv hm hi hL hB
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have hu' := (uses_agree h.1 (pfL_ok h.1) (canonPf_ok h.1) A t .nil hty hfr).1 hu
  have R := ((real_fundamentalX h.1 HS (canonPf_ok h.1) h.2.2.1
    (openCasesX_asm hm hi hL hB hA A) hty) .nil).1 hu' Fin.elim0 List.nil rfl
  rw [erS_agree h.1 (pfL_ok h.1) (canonPf_ok h.1) Ep t .nil hty hfr]
  exact R.1

/-- **STRUCT's meta-theorem with the forward bridge**: in an environment assembled by `Asm`, if
every value of STRUCT's erasure of `t` is a value of `tb` (`hfwd`), a run of `tb` to `vtrue`
determines the denotation of `t`. -/
theorem vdecide_asm_fwd {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep) (A : Allow ζ)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {vtrue tb : LBTerm}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o vtrue → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (hfwd : EmitFwd ρ (erS Ep (pfL E) Ctx.nil t) tb) (hev : Ev ρ tb vtrue) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  obtain ⟨w, hw⟩ := erS_runs_asm hm hi hL hB hA A hty hfr hu
  have hwt := hfwd w hw
  have : w = vtrue := NaturalModel.SetModel.Real.Ev.det hwt hev
  subst this
  have h := hA.inv hm hi hL hB
  exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw

end NaturalModel.Struct3.EmitFwd
