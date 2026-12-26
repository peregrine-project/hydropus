import EraseProof.Machine.Beta
import EraseProof.Machine.AppCong
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta

/-!
# Erasure to `□` of a spine headed by a projection

`box_of_projHeadM`: a derivation of `ErasesMR` that relates a spine headed by a projection to `□`
uses the rule `box`, so the spine is erasable. The congruence case of the simulation uses this for
a neutral proof in head position. Counterpart: the `eval_app_cong` case of MetaRocq's
`erases_correct` (`erasure/theories/ErasureCorrectness.v:1150`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}


/-- An erasure to `□` of a spine headed by a projection is by `ErasesMR.box`. -/
theorem box_of_projHeadM {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e e₀ : Lean.Expr} {S : Name} {i : Nat}
    (hfn : e.getAppFn = .proj S i e₀)
    (h : ErasesMR E B lps σ Γ Δ e .box) : ErasableS E B lps Γ Δ e := by
  generalize hx : LBTerm.box = x at h
  cases h with
  | box hb => exact hb
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn; cases hfn
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj => cases hx
  | litSmall | litBig | litVal | natZero | natSucc | mdata => simp [Lean.Expr.getAppFn] at hfn


end EraseProof.MachineMR
