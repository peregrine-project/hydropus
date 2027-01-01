import NaturalModel.Struct3.MultiBlock
import LeanToLambdaBox.Erasure.Entry


set_option autoImplicit false

/-!
# The meta-theorem about the program the shipped erasure emits

`vdecide_struct_emitted`: in an environment assembled by `Asm` (one relation family for all its
blocks), over the λ□ environment that the emitted program declares, a run of the
emitted main term `tb` to `vtrue` determines the denotation of the translated term `t`, when every
value of `tb` is a value of the erasure `erS Ep (pfL E) t` (`EmitSim`): the run of `tb` is then
a run of `erS`'s program, and the meta-theorem (`vdecide_asm`) applies.

`EmitSim` is the open part of the agreement between `erS` and the shipped erasure. Per call
it is discharged by the runs of both programs (`emitSim_of_runs`): a value of `erS`'s program
(computed by the kernel with the environment machine) that is also a value of `tb`.
-/

namespace NaturalModel.Struct3.Emitted

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses ProofOracle real_fundamentalX canonPf
  canonPf_ok uses_agree erS_agree)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi

universe u

/-- **The bridge**: every value of the emitted main term `tb` is a value of the program `s` of `erS`,
in the evaluation parameters `ρ`. -/
def EmitSim (ρ : RParams) (s tb : LBTerm) : Prop := ∀ w, Ev ρ tb w → Ev ρ s w

/-- **The check of `EmitSim` for one call**: a common value of both programs. -/
theorem emitSim_of_runs {ρ : RParams} {s tb w₀ : LBTerm} (hs : Ev ρ s w₀) (htb : Ev ρ tb w₀) :
    EmitSim ρ s tb := fun w hw => by
  have := NaturalModel.SetModel.Real.Ev.det hw htb
  subst this
  exact hs

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

/-- **The meta-theorem about the program the shipped erasure emits.** The environment `E` with head
values `H` and erasure `Ep` is assembled by `Asm` for the list `L` of generic blocks (`hL`, `hB`:
the conditions `LOK` and `BEnv`); the eraser emits the program `p` for the Lean term `e`, with the
λ□ declarations `lenv` and the main term `tb` (`hrun`, `hp`); `ρ` evaluates over `lenv` (`hρ`);
`t` is the translated term, typed at `tB` (`hty`), in the fragment (`hfr`), its heads allowed
(`hu`); `hfo`: the realizers of `tB` at `vtrue` are first-order; `hsim`: the bridge; `hev`: the run
of the emitted main term. -/
theorem vdecide_struct_emitted {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig} {e : Lean.Expr}
    {p : Program} {inl : List Kername} (_hrun : Erasure.eraseEntry view cfg e = pure (p, inl))
    {lenv : GlobalDeclarations} {tb : LBTerm} (_hp : p = .untyped lenv (some tb))
    (_hρ : ρ.lenv = lenv)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o vtrue → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (hsim : EmitSim ρ (erS Ep (pfL E) Ctx.nil t) tb) (hev : Ev ρ tb vtrue) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  have h := hA.inv hm hi hL hB
  exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo (hsim vtrue hev)

end NaturalModel.Struct3.Emitted
