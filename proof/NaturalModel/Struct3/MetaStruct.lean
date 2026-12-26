import NaturalModel.Struct3.FundThm

open Metalean.OldSet

/-!
# The meta-theorem behind `vdecide`, over the structural assembly model

`vdecide_struct`: let `t` be a closed typed term and `erS` its erasure by binder levels. If the
erasure of `t` evaluates to a value `vtrue`, and the values of the result type realised by
`vtrue` are `⟦ttrue⟧` only (`hfo`), then `⟦t⟧ = ⟦ttrue⟧`.

* The equality holds in a structural model of the environment (`HeadSound`).
* The proof is `real_fundamental` at `t`, under `Uses` (the heads `t` uses outside proofs) and the
  fields of `OpenCases` for those heads.
* The other hypotheses are `EnvWF`, `OracleOK` and `Ep.Closed`.
* The check runs `erS`, which is computable for a computable oracle and computable `Ep`. The
  theorem says nothing about the output of `#erase`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {A : Allow ζ}

/-- **The meta-theorem behind `vdecide`, over the structural assembly model.** If the erasure of
a closed typed main term `t` evaluates to a value `vtrue` whose realised values at the result
type are `⟦ttrue⟧` only, then `⟦t⟧ = ⟦ttrue⟧`. -/
theorem vdecide_struct (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hc : Ep.Closed) (OC : OpenCases E H S Ep pf A) {t tB ttrue : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : tB) (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den E M H ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den E M H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E M H ν0 Ctx.nil t Fin.elim0 = den E M H ν0 Ctx.nil ttrue Fin.elim0 :=
  hfo _ (((real_fundamental hE HS hpf hc OC hty) .nil).1 hu Fin.elim0 List.nil rfl |>.2 _ hev).2

end NaturalModel.Struct3
