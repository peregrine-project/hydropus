import Pipeline.Spec.RiskCases
import Pipeline.Spec.Statements
import Pipeline.Spec.RiskCasesNat
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases

/-!
# Inversion of the erasure of `Nat.casesOn`, and `Bool` results

`ErasesMR.casesNat_inv`: a saturated `Nat.casesOn` spine erases to `□` or by the rule
`ErasesMR.casesNat`; λ□ evaluates the latter by `evalS_casesNat_zero` and `evalS_casesNat_succ`. The
recognized `casesOn` of `Nat` has no parameter, no index and two constructors (`NatCasesIV`), as in
Lean's `Init`. `erasesM_res_bool`: the source value of a `Bool` result erases to its λ□ form.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N

namespace EraseProof.MachineMR
open Pipeline.Spec EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}






/-- **The erasure of a saturated `Nat.casesOn` spine** is `□` or the rule `casesNat`, under locals
without a fix variable. -/
theorem _root_.EraseProof.Machine.ErasesMR.casesNat_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv) (hiv : NatCasesIV iv)
    (hlen : as.length = casesArity iv) (hΔ : ∀ y, Δ.findFix y = none)
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ∃ mot d z s d' z' s' nn, as = [mot, d, z, s] ∧ tb = casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s') ∧
        ErasesMR E B lps σ Γ Δ d d' ∧ ErasesMR E B lps σ Γ Δ z z' ∧ ErasesMR E B lps σ Γ Δ s s' := by
  have h4 : as.length = 4 := by
    rw [hlen, casesArity, casesMajor, hiv.params, hiv.indices, hiv.ctors]
  have hsa := specialArity_isSome_casesOn hc
  obtain ⟨dv, hdv⟩ := EraseProof.SrcDefeq.casesOn?_defn hc
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ getAppFn_mkAppN_const' c us as
  have hargs : spineArgs x = as := hx ▸ spineArgs_mkAppN c us as
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | casesNat hco _ hd hz hs hl hall =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    rename_i extra extra' _
    have he : extra.length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h4; omega
    obtain rfl := List.eq_nil_of_length_eq_zero he
    obtain rfl := List.eq_nil_of_length_eq_zero (hl.symm.trans he)
    exact .inr ⟨_, _, _, _, _, _, _, _, List.append_nil _, rfl, hd, hz, hs⟩
  | cases hco hne =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    exact absurd hiv.name hne
  | casesReduced hco _ hcs =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    have := hiv.ctors; rw [hcs] at this; cases this
  | eta heta =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    obtain ⟨ar, har, hlt⟩ : ∃ ar, specialArity σ c = some ar ∧ as.length < ar := by
      unfold EvalEnv.etaSpine? at heta
      split at heta
      · rename_i ar _ har
        split at heta
        · exact ⟨ar, har, by assumption⟩
        · cases heta
      · cases heta
    have : specialArity σ c = some (casesArity iv) := by simp [specialArity, hdv, hc]
    rw [this] at har; cases har; omega
  | ctor hcv | quotMk hcv | quotLift hcv | recLet hcv | recFix hcv | natRec hcv =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdv] at hcv; cases hcv
  | app hns =>
    exact absurd ⟨c, us, by simpa [Lean.Expr.getAppFn] using hfn, .inr (.inl (by rw [hc]; rfl))⟩ hns
  | const _ hsa' => cases hfn; rw [hsa'] at hsa; cases hsa
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix _ _ hco => cases hfn; rw [hc] at hco; cases hco
  | natZero => simp only [spineArgs] at hargs; subst hargs; simp at h4
  | natSucc => simp only [spineArgs, List.nil_append] at hargs; subst hargs; simp at h4
  | bvar | fvar | lam | letE | proj | mdata | litSmall | litBig | litVal => cases hfn



/-! ## The `Bool` results -/

/-- **The source value of a `Bool` result erases to its λ□ result** (`Nat.beq`, `Nat.ble`), when
`σ` declares `Bool` as Lean does (`BoolDecl`) and `Bool` is not a proposition. -/
theorem erasesM_res_bool (hB : BoolDecl σ) (hp : ¬ PropInductive E B ``Bool) (b : Bool)
    {v : Lean.Expr} (hv : resExpr (.bool b) = some v) :
    ErasesMR E B lps σ .nil List.nil v (NatRes.bool b).toLB := by
  obtain ⟨hid, ⟨cf, hf, hf0, hfi, hfp, hff⟩, ⟨ct, ht, ht1, hti, htp, htf⟩⟩ := hB
  cases hv
  cases b
  · have h := ErasesMR.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
      (us := List.nil) (as := List.nil) (as' := List.nil) hf (by rw [hfi]; decide) (hfi ▸ hp)
      (hfi ▸ hid) (by simp [hfp, hff]) rfl (by simp)
    rw [hf0] at h
    exact h
  · have h := ErasesMR.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
      (us := List.nil) (as := List.nil) (as' := List.nil) ht (by rw [hti]; decide) (hti ▸ hp)
      (hti ▸ hid) (by simp [htp, htf]) rfl (by simp)
    rw [ht1] at h
    exact h

end EraseProof.MachineMR
