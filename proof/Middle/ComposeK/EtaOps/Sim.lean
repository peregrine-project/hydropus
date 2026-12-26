import Middle.ComposeK.EtaOps.Sat

/-!
# The simulation of `etaOps`

Over the λ□ semantics of the pipeline (`LBoxN.Eval`: `LBEvalS RNatS defaultFlags`, the strict
weak call-by-value evaluation with the realised operations):

* `etaOps_sim`: a closed main term over an environment with closed bodies and declared results of
  the operations (`AxResOK`) that evaluates to `v` gives an evaluation of the η-expanded program
  to a `v'` with `ER lenv lenv' v v'`. `ER` (`Middle/SatLBInst/Eta.lean`) is the congruence on
  every node plus the rule `eta`, which relates a stuck partial application `c v₁ … v_j`
  (`j < ar`, a value of the source: rules `axConst`, `axPartial` of `LBEvalS`) to the realiser
  `etaP c [w₁ … w_j] (ar - j) = λ x_{j+1} … x_ar. c w₁ … w_j x_{j+1} … x_ar`. Proof:
  `er_eval` (`Middle/SatLBInst/EtaSim.lean`) at the related environment `mapBodiesE (etaA lenv 0) lenv` (`eEnv_mapBodiesE`).
* `etaOps_firstOrder`: at a number (`enc n`, the result of the programs in the end-to-end theorems) the
  relation is equality, so `LBoxN.Eval q n → LBoxN.Eval (etaOps q) n` under `WfLBN q`.
* `etaOpsPass`: the pass as a `PassI LBoxN LBoxN` (pre `WfLBN ∧ EtaOKP`, post `WfLB`, the identity
  on numbers).

Counterpart: `eta_simulation` (Peregrine/MetaRocq `EEtaExpandSim.v`, Forster 2026), whose value
relation `eta_value_rel` relates stuck partial applications (`R_fix_part`, `R_constr_part`) to
λs and is equality on first-order values (`EFirstOrderEta.v`); `ER.eta` is the case of a partial
application of a realised operation (CertiRocq's primitives, wrapped by `prim_wrapper`).
-/

open Lean EraseProof Pipeline Pipeline.Spec
open LcnfProof.PassB LcnfProof.PassB.N
open LcnfProof.LBEnv
open Middle.SatLBInst Middle.Feat.Clo Middle.LBoxNat

namespace Middle.EtaOps

/-- **Forward simulation of `etaOps`.** Counterpart: `eta_simulation` (Peregrine/MetaRocq
`EEtaExpandSim.v`). -/
theorem etaOps_sim {lenv : GlobalDeclarations} {t v : LBTerm}
    (hcl : NaturalModel.LBEvalFuel.BodiesClosed lenv) (hres : G0.N.AxResOK lenv)
    (hc : closedn 0 t = true) (h : LBEvalS RNatS defaultFlags lenv t v) :
    ∃ v', LBEvalS RNatS defaultFlags (etaOps (lenv, t)).1 (etaOps (lenv, t)).2 v' ∧
      ER lenv (etaOps (lenv, t)).1 v v' :=
  er_eval hcl (bodiesClosed_mapBodiesE (lenv := lenv) hcl) (eEnv_mapBodiesE lenv)
    (rgoodS_of_axResOK hres) (rgoodS_of_axResOK (axResOK_etaOps (p := (lenv, t)) hres)) h hc
    (ER_etaA 0 t)

/-- **The relation is equality at numbers** (`EFirstOrderEta.v`'s first-order values). -/
theorem er_enc {lenv lenv' : GlobalDeclarations} {n : Nat} {v' : LBTerm}
    (h : ER lenv lenv' (AsmNat.enc n) v') : v' = AsmNat.enc n :=
  h.enc_inv

/-- **`etaOps` at first-order results**: a program with `WfLBN` that evaluates to the number `n`
is η-expanded into one that evaluates to `n`. Counterpart: `eta_simulation` with
`eta_value_rel` at first-order values (`EFirstOrderEta.v`). -/
theorem etaOps_firstOrder {q : LProg} {n : Nat} (hq : WfLBN q) (h : LBoxN.Eval q n) :
    LBoxN.Eval (etaOps q) n := by
  obtain ⟨v', ev, sv⟩ := etaOps_sim (lenv := q.1) (t := q.2) hq.bodies hq.axRes hq.closed h
  rw [er_enc sv] at ev
  exact ev

/-- **`etaOps` as a pass of λ□**: precondition `WfLBN` and `EtaOKP`, postcondition `WfLB`, the
identity on numbers. Counterpart: Peregrine's `eta_expand` transformation
(`EEtaExpand.v`), with `eta_expand_program_wf`, `eta_expand_program_expanded`, `eta_simulation`. -/
def etaOpsPass : PassI LBoxN LBoxN where
  Err := Empty
  compile q := .ok (etaOps q)
  pre q := WfLBN q ∧ EtaOKP q
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => by cases hq; exact etaOps_wfLB hp.1 hp.2
  correct := fun {_ _ n} hp hq hv => by
    cases hq
    exact ⟨n, etaOps_firstOrder hp.1 hv, rfl⟩

end Middle.EtaOps
