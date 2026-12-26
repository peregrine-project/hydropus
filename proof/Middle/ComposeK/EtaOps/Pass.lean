import Middle.Feat.Clo.EtaAx
import Pipeline.Spec.StatementsLE

/-!
# The pass `etaOps`: η-expansion of under-applied realised operations

`etaOps : LProg → LProg` runs after the erasure, on λ□. Every occurrence of a realised operation
`c` (`natOpOf c = some op`, an axiom of the program's environment without body, arity
`op.ar = axAr c`, one or two) applied to `k < op.ar` arguments is rewritten; saturated and
over-applied occurrences, and everything else, are unchanged. The pass is
`Middle.SatLBInst.etaProg` (`Middle/SatLBInst/Eta.lean`): the head constant `c` of
`c a₁ … a_k` becomes its realiser `etaP c [] op.ar = λ x₁ … x_ar. c x₁ … x_ar` (binders `anon`),
the arguments `aᵢ` stay in place. Under the strict call-by-value evaluation `LBEvalS RNatS` the
arguments are evaluated once, in order, before the λ is built, and the value is
`λ x_{k+1} … x_ar. c v₁ … v_k x_{k+1} … x_ar = etaP c [v₁ … v_k] (ar - k)`, Peregrine's
`eta_wrap (ar - k) (c v₁ … v_k)`; the main term and every stored body are rewritten.

Counterpart: Peregrine/MetaRocq `EEtaExpand.eta_expand_program` (Forster 2026,
`theories/Erasure/Optimizations/EEtaExpand.v`), which wraps
the under-applied head with `eta_wrap`; there constants are not expanded. CertiRocq wraps its
primitives into curried closures (`prim_wrapper`, `anf.v`); the realiser `etaP c [] ar` is that
wrapper for the realised operations, here in λ□ and keyed on their arity. Deviation from
`eta_wrap`: the wrapper is placed at the head (the realiser applied to the arguments), not around
the partial application, so that the arguments are evaluated before the λ is built without a
`let`; the value is the same.

`SuccLamOK` (the successor alternative of a `Nat.casesOn` spine is a λ) is a condition on the
Lean source used by the erasure relation (`ErasesMR.casesNat` relates the traversal's
`s (Nat.sub n 1)` only to `s'` applied to `Nat.sub n 1`); after erasure the λ□ term contains the
application `s (Nat.sub n 1)` and no trace of the `casesOn` alternative, so a λ□ pass cannot
η-expand the alternative and cannot discharge the premise.

* `etaOps`, `etaOps_fst`, `etaOps_snd`: the pass.
* `EtaOKP`: the condition under which the pass establishes `WfLB`'s saturation fields
  (`Sat.lean`): `limbsOK` at every λ and every realised operation of the program an axiom of its
  environment without body (`etaOK` of `Middle/Feat/Clo/Card2.lean`, decidable).
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB.N (natOpOf axAr)
open Middle.SatLBInst Middle.Feat.Clo

namespace Middle.EtaOps

/-- **The pass**: every stored body and the main term with each realised operation applied to
fewer arguments than its arity replaced by its realiser `λ x₁ … x_ar. c x₁ … x_ar`
(`etaProg`). Counterpart: Peregrine/MetaRocq's `eta_expand_program` (`EEtaExpand.v`);
CertiRocq's `prim_wrapper` (`anf.v`). -/
def etaOps (p : LProg) : LProg := etaProg p

theorem etaOps_fst (p : LProg) : (etaOps p).1 = mapBodiesE (etaA p.1 0) p.1 := rfl

theorem etaOps_snd (p : LProg) : (etaOps p).2 = etaA p.1 0 p.2 := rfl

/-- The arity of the expansion is the realised operation's (`axAr`), at an axiom without body. -/
theorem etaAr_axAr {lenv : GlobalDeclarations} {c : Kername} (h : etaAr lenv c ≠ 0) :
    etaAr lenv c = axAr c := by
  unfold etaAr at h ⊢
  cases hop : natOpOf c with
  | none => rw [hop] at h; exact absurd rfl h
  | some op =>
    rw [hop] at h
    simp only [axAr, hop]
    split
    · rfl
    · rename_i hn; simp [hn] at h

/-- **The condition of the saturation fields**: `limbsOK` at every λ, and every realised operation
of the main term and of the stored bodies an axiom of the environment without body
(`etaOK`, `etaOKEnv`). Reference: none. -/
def EtaOKP (p : LProg) : Prop := etaOKEnv p.1 = true ∧ etaOK p.1 p.2 = true

/-- The check of `EtaOKP`. -/
def etaOKPB (p : LProg) : Bool := etaOKEnv p.1 && etaOK p.1 p.2

theorem etaOKP_of_B {p : LProg} (h : etaOKPB p = true) : EtaOKP p := by
  unfold etaOKPB at h
  rw [Bool.and_eq_true] at h
  exact h

end Middle.EtaOps
