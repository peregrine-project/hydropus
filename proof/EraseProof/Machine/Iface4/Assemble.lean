import EraseProof.Machine.Iface4.EnvFields
import EraseProof.Machine.Iface4.NatRecState
import Pipeline.Spec.StatementsL
import EraseProof.Machine.Trav.M.WfInput

/-!
# The erasure statement from the traversal at the relations `ErasesMR`

The erasure statement asks, of the eraser's output `(lenv, tb)`, the erasure conjuncts
(`ErasesMR`, `ErasesDepsMR`, `LenvClosed`, `MachineLenv`) and the eleven fields of `WfLB`. This file
separates them.

* `TravMRStatement`: the statement about the traversal. The output is `.untyped lenv (some tb)` with
  the erasure conjuncts, `EntriesMR` (`ErasesDepsMR` reaches every entry with a body,
  `Iface4/EnvFields.lean`), and the field `axRes` of `WfLB`, which no relation gives. This file does
  not prove it.
* `satSideB`: decidable side conditions on the collected declarations and the main term
  (`satCondsB`, the literal bound of the values and of the main term, `RealisedAxV`).
* `erasePureD_erasesMR_statementLSC`: the erasure statement with the premise `satSideB … = true`.
* `erasePureD_erasesMR_statementLSC_of`: `TravMRStatement` implies that statement. The other ten fields
  of `WfLB` are derived: `closed`, `wfix`, `sat` and the main-term half of `noLimbs` from
  `ErasesMR` (`wfLB_main_of_erasesMR`), `bodies` and `input` from `LenvClosed` and the closed main
  term (`inputCheck_of_closed`), `rgood` from `MachineLenv`, `lenvWfix`, `satL`, `axNoBody` and
  the environment half of `noLimbs` from `EntriesMR` (`EnvFields.lean`).
* `erasePureD_erasesMR_statementLSC_of_LS`: the statement without the premise `satSideB` implies the
  one with it.

A main term with a literal above the literal bound (for example `2 ^ 62 + 1`) fails `satSideB`, so
the statement does not cover it.

Counterpart: MetaRocq's `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`), and `erases_erase` (`MR E/ErasureFunction.v:1228`) for
`TravMRStatement`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N Pipeline Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Iface3

/-- **The traversal at the relations `ErasesMR`.** The eraser's output is an untyped program whose main term is an
`ErasesMR` erasure of the source, whose λ□ environment relates its dependencies (`ErasesDepsMR`),
is closed, has the `.machine` entries (`MachineLenv`), relates every entry with a body
(`EntriesMR`), and satisfies the field `axRes` of `WfLB`. Counterpart: MetaRocq's
`erases_erase` (`MR E/ErasureFunction.v:1228`) with `erases_deps` of the erased environment
(`MR E/ErasureFunction.v:1602`). -/
def TravMRStatement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine → SuccLamOK P e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → OpsSatOK view cfg decls e →
      erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
        EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv

end EraseProof.Machine.Iface4
