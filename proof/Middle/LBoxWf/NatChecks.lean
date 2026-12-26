import Middle.LBoxWf.Basic
import Pipeline.Spec.Statements

/-!
# `WfLB` does not imply `natChecks`

The pinned statement `WfLB p → natChecks p.1 p.2 = true` is false. `WfLB`
states its environment conjuncts (`BodiesClosed`, `LenvWfix`, `SatL`, `AxNoBody`, `AxResOK`)
through `lookupConst`, which finds the first declaration of a name; `natChecks` checks every entry
of the list (`bodiesClosedB`, `lenvWfixB`, `satLB`, `axNoBodyB`, `axResOKB` are `List.all`). A
second, shadowed declaration of a name is never looked up, so it can violate the checks while
`WfLB` holds: `cexLB` declares `x := □` and then `x := #0` (an open body).

`wfLB_of_lookups` transfers `WfLB` between environments with the same lookups; `wfLB_cexLB` is
`WfLB` of the counterexample, `natChecks_cexLB` the failed check, `not_natChecks_of_wfLB` the
refutation.

Counterpart: MetaRocq's `wf_glob` requires fresh names (`fresh_global`), which excludes shadowed
declarations; `WfLB` has no freshness conjunct.
-/

open Lean EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-- **`WfLB` depends on the environment only through `lookupConst` and `lookupInd`**, apart from
the check `noLimbsProg`. -/
theorem wfLB_of_lookups {L L₁ : GlobalDeclarations} {t : LBTerm} (h : WfLB (L₁, t))
    (hc : ∀ k, lookupConst L k = lookupConst L₁ k) (hi : ∀ i, lookupInd L i = lookupInd L₁ i)
    (hn : noLimbsProg (L, t) = true) : WfLB (L, t) := by
  have hcl : NaturalModel.LBEvalFuel.BodiesClosed L := fun kn cb b hl hb =>
    h.bodies kn cb b (by rw [← hc]; exact hl) hb
  have hax : G0.N.AxResOK L := fun c op hl hop xs hxs =>
    resOK_congr hi _ (h.axRes c op (by rw [← hc]; exact hl) hop xs hxs)
  refine ⟨h.closed, hcl, h.wfix, fun kn cb b hl hb => h.lenvWfix kn cb b (by rw [← hc]; exact hl) hb,
    h.sat, fun kn cb b hl hb => h.satL kn cb b (by rw [← hc]; exact hl) hb,
    fun c hop d hl => h.axNoBody c hop d (by rw [← hc]; exact hl), hax,
    Middle.SatLBInst.rgoodS_of_axResOK hax, hn, LcnfProof.PassB5.inputCheck_of_closed h.closed hcl⟩

/-- The name of the counterexample's constant. -/
def cexName : Kername := { mp := .MPfile [], id := "x" }

/-- The environment with one declaration `x := □`. -/
def cexL₁ : GlobalDeclarations := [(cexName, .constantDecl ⟨some .box⟩)]

/-- **The counterexample**: `x := □`, then a shadowed `x := #0`. -/
def cexLB : GlobalDeclarations :=
  [(cexName, .constantDecl ⟨some .box⟩), (cexName, .constantDecl ⟨some (.bvar 0)⟩)]

theorem cexLB_find (k : Kername) : cexLB.find? (·.1 == k) = cexL₁.find? (·.1 == k) := by
  simp only [cexLB, cexL₁, List.find?_cons]
  split <;> simp_all

theorem wfLB_cexL₁ : WfLB (cexL₁, .box) := wfLB_of_checks (by decide) (by decide)

/-- `WfLB` holds for the counterexample. -/
theorem wfLB_cexLB : WfLB (cexLB, .box) :=
  wfLB_of_lookups wfLB_cexL₁ (fun k => by unfold lookupConst; rw [cexLB_find])
    (fun i => by unfold lookupInd; rw [cexLB_find]) (by decide)

/-- `natChecks` fails on the counterexample (the shadowed body `#0` is open). -/
theorem natChecks_cexLB : natChecks cexLB .box = false := by decide

/-- **`WfLB` does not imply `natChecks`.** -/
theorem not_natChecks_of_wfLB : ¬ natChecks_of_wfLB_statement := fun H => by
  have := H (cexLB, .box) wfLB_cexLB
  rw [natChecks_cexLB] at this
  cases this

/-! ## The corrected statement -/

/-- **The corrected statement**: what pass B's theorem `lbox_to_pure_nat` takes
from `natChecks` follows from `WfLB` (its environment conjuncts are used as the `Prop`s that
`WfLB` states), so pass B's precondition is `WfLB` itself. -/
def lbox_to_pure_nat_wfLB_statement : Prop :=
  ∀ {lenv : GlobalDeclarations} {t v : LBTerm} {out : PassBOut}, WfLB (lenv, t) →
    LBEvalS RNatS defaultFlags lenv t v → LcnfProof.PassB.N.passBOut lenv t = .ok out →
    LBEvalD RNat defaultFlags lenv t v ∧
    ∃ n w rv, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls out.decls) n mainName = .ok w ∧
      G0.ReprG rv v ∧ LcnfProof.PassB.N.W lenv (LcnfProof.PassB.N.originOf out) rv w

/-- **`lbox_to_pure_nat` with `WfLB` in place of `natChecks`.** -/
theorem lbox_to_pure_nat_wfLB : lbox_to_pure_nat_wfLB_statement := by
  intro lenv t v out hw h hout
  obtain ⟨rv, d, r⟩ := G0.N.lbox_env_correct_nat hw.bodies hw.lenvWfix hw.satL hw.axNoBody hw.axRes h
    hw.closed hw.wfix hw.sat
  exact ⟨h.toRNat, LcnfProof.PassB.N.lbox_to_pure h.toRNat ⟨rv, d, r⟩ hout hw.input⟩

end Middle.LBoxWf
