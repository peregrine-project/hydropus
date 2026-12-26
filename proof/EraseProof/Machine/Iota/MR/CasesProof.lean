import EraseProof.Machine.CasesProjProp
import EraseProof.Machine.CasesProof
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

/-!
# Inversion of the erasure of a `casesOn` spine

`ErasesMR.cases_inv` lists the erasures of a recognized `casesOn` spine, with at least its arity,
of an inductive other than `Nat`: `□`, a λ□ `case`, or the reduced form in which the erased
alternative is applied to `□` for each field (`ErasesMR.casesReduced`).

Counterpart: the reduced form is MetaRocq's evaluation rule `eval_iota_sing`
(`erasure/theories/EWcbvEval.v:162`), applied at erasure time.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a recognized `casesOn` spine** of an inductive other than `Nat`, with at least
its arity. -/
theorem _root_.EraseProof.Machine.ErasesMR.cases_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {iv : InductiveVal}
    {us : List Level} {as : List Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv)
    (hnN : iv.name ≠ ``Nat) (hle : casesArity iv ≤ as.length)
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
    (∃ pre maj alts extra iid maj' brs extra', as = pre ++ [maj] ++ alts ++ extra ∧
      ¬ CasesReduced iv us ∧ Subsingleton E B iv.name ∧ IndIdOf σ iv.name = some iid ∧
      pre.length = casesMajor iv ∧ alts.length = iv.ctors.length ∧
      ErasesMR E B lps σ Γ Δ maj maj' ∧ brs.length = alts.length ∧
      (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAltMR E B lps σ Γ Δ k alt br) ∧
      extra.length = extra'.length ∧
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesMR E B lps σ Γ Δ a a') ∧
      tb = mkApps (.case (iid, iv.numParams) maj' brs) extra') ∨
    (∃ pre maj alt extra cn cv alt' extra', as = pre ++ [maj] ++ [alt] ++ extra ∧
      FieldsErasable E B iv.name ∧ iv.ctors = [cn] ∧ findDecl σ.decls cn = some (.ctorInfo cv) ∧
      (indexFields cv.numParams cv.type).all (·.isNone) = true ∧ pre.length = casesMajor iv ∧
      ErasesMR E B lps σ Γ Δ alt alt' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesMR E B lps σ Γ Δ a a') ∧
      tb = mkApps alt' (List.replicate cv.numFields .box ++ extra')) := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hc
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq | ctor hq =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hq] at hd; cases hd
  | cases hco _ hnr hss hid hpre halts hm hbrs hcf halt hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, hnr, hss, hid, hpre, halts, hm, hbrs, hcf, halt,
      hlex, hext, rfl⟩)
  | casesReduced hco hfe hcs hcv hidx hpre ha hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, hfe, hcs, hcv, hidx, hpre, ha, hlex, hext, rfl⟩)
  | casesNat hco hnat =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact absurd hnat hnN
  | app hns => exact absurd ⟨c, us, hfn, .inr (.inl (by rw [hc]; rfl))⟩ hns
  | const _ hsa =>
    cases hfn
    rw [SimCases.specialArity_casesOn hc] at hsa
    cases hsa
  | fixVar | constFix | natZero =>
    obtain ⟨rfl, -, rfl⟩ := SrcDefeq.spine_const hx
    simp only [casesArity, casesMajor, List.length_nil] at hle
    omega
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    rw [hcv] at hd; cases hd
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    rw [SimCases.specialArity_casesOn hc] at har
    cases har
    omega
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn


end EraseProof.MachineMR
