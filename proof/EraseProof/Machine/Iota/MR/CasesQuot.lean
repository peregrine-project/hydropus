import EraseProof.Machine.CasesCtor
import EraseProof.Machine.CasesQuot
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

/-!
# Inversion of the erasure of a quotient spine

`ErasesMR.quot_inv` lists the erasures of a spine of `Quot.mk` or `Quot.lift` with at least its
arity. A quotient is represented by its elements: `Quot.mk α r a` erases as `a`, and
`Quot.lift α r β f h q` as `f` applied to `q`.

Counterpart: none in MetaRocq (Rocq has no quotients).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a `Quot.mk` or `Quot.lift` spine** with at least its arity. -/
theorem _root_.EraseProof.Machine.ErasesMR.quot_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {qv : QuotVal}
    {us : List Level} {as : List Lean.Expr} {ar : Nat}
    {tb : LBTerm} (hc : findDecl σ.decls c = some (.quotInfo qv))
    (har : quotEvalArity qv.kind = some ar) (hle : ar ≤ as.length)
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
    (∃ α r a extra a' extra', qv.kind = .ctor ∧ as = [α, r, a] ++ extra ∧
      ErasesMR E B lps σ Γ Δ a a' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
        ErasesMR E B lps σ Γ Δ x x') ∧
      tb = mkApps a' extra') ∨
    (∃ α r β f h q extra f' q' extra', qv.kind = .lift ∧ as = [α, r, β, f, h, q] ++ extra ∧
      ErasesMR E B lps σ Γ Δ f f' ∧ ErasesMR E B lps σ Γ Δ q q' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
        ErasesMR E B lps σ Γ Δ x x') ∧
      tb = mkApps f' (q' :: extra')) := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  have hsa : specialArity σ c = some ar := by
    unfold specialArity; rw [hc]; exact har
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hc' hk ha hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inl ⟨_, _, _, _, _, _, hk, rfl, ha, hlex, hext, rfl⟩)
  | quotLift hc' hk hf hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, hk, rfl, hf, hq, hlex, hext, rfl⟩)
  | ctor hc' | recLet hc' | recFix hc' | natRec hc' =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hc] at hc'; cases hc'
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hc] at hd; cases hd
  | app hns =>
    exact absurd ⟨c, us, hfn, .inr (.inr (.inl ⟨qv, hc, by rw [har]; rfl⟩))⟩ hns
  | const _ hsa' =>
    cases hfn
    rw [hsa] at hsa'
    cases hsa'
  | fixVar | constFix | natZero =>
    obtain ⟨rfl, -, rfl⟩ := SrcDefeq.spine_const hx
    cases hk : qv.kind <;> rw [hk] at har <;> simp only [quotEvalArity, reduceCtorEq,
      Option.some.injEq] at har <;> simp only [List.length_nil] at hle <;> omega
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    rw [hc] at hcv; cases hcv
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt heta
    rw [hsa] at har'
    cases har'
    omega
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn


end EraseProof.MachineMR
