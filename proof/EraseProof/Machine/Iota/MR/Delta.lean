import EraseProof.Machine.Levels
import EraseProof.Machine.Delta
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
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.Levels

/-!
# Inversion of the erasure of an unfoldable constant

`const_invM`: in a context without fix variables, a constant that the source semantics unfolds
erases to `□` or to its λ□ constant.

Counterpart: used as in the `eval_delta` case of MetaRocq's `erases_correct`
(`erasure/theories/ErasureCorrectness.v:152`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasure of an unfoldable constant, without fix variables, is its λ□ constant or `□`. -/
theorem const_invM (H : MachineEnv E B lps σ lenv) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {ci : ConstantInfo} {b : Lean.Expr}
    {tb : LBTerm} (hΔ : ∀ y, Δ.findFix y = none)
    (hu : σ.unfold? c = some (ci, b)) (h : ErasesMR E B lps σ Γ Δ (.const c us) tb) :
    tb = .const (toKername c) ∨ (tb = .box ∧ ErasableS E B lps Γ Δ (.const c us)) := by
  obtain ⟨hfd, -, hco, hrp⟩ := SimCases.unfold?_spec hu
  obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | const => cases hx; exact .inl rfl
  | fixVar _ _ hfx => rw [hΔ] at hfx; cases hfx
  | constFix hfd' _ _ _ _ hpre =>
    cases hx
    rw [hfd] at hfd'; cases hfd'
    rw [hrp] at hpre; cases hpre
  | box hb => subst hx; exact .inr ⟨rfl, hb⟩
  | ctor hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hd] at hc; cases hc
  | cases hc | casesReduced hc | casesNat hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hco] at hc; cases hc
  | quotMk hc | quotLift hc | recLet hc | recFix hc | natRec hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hd] at hc; cases hc
  | eta heta =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt heta
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
      ⟨rv, hrv, -⟩
    · rw [hd] at hcv; cases hcv
    · rw [hco] at hiv; cases hiv
    · rw [hd] at hqv; cases hqv
    · rw [hd] at hrv; cases hrv
  | natZero =>
    cases hx
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    rw [hd] at hcv; cases hcv
  | bvar | fvar | lam | letE | app | proj | litSmall | litBig | litVal | natSucc | mdata =>
    cases hx


end EraseProof.MachineMR
