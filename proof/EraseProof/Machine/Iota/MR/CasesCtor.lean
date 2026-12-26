import EraseProof.Machine.CasesSpine
import EraseProof.Machine.CasesCtor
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

/-!
# Inversion of the erasure of a constructor spine

`ErasesMR.ctor_inv`: a saturated constructor spine of an inductive other than `Nat` erases to `□`
or to the λ□ constructor applied to erasures of the arguments. `depsM_construct`: if an erased term
is a λ□ constructor of the block of `T`, its dependencies contain the erasure of that block.

Counterpart: used as in the `eval_construct` case of MetaRocq's `erases_correct`
(`erasure/theories/ErasureCorrectness.v:1068`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a saturated constructor spine** of an inductive other than `Nat` is `□` or
the λ□ constructor applied to erasures of the arguments. -/
theorem _root_.EraseProof.Machine.ErasesMR.ctor_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {cv : ConstructorVal}
    {us : List Level} {as : List Lean.Expr} {tb : LBTerm}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnN : cv.induct ≠ ``Nat)
    (hle : cv.numParams + cv.numFields ≤ as.length) (hΔ : ∀ y, Δ.findFix y = none)
    (h : ErasesMR E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ∃ iid as', ¬ PropInductive E B cv.induct ∧ IndIdOf σ cv.induct = some iid ∧
        tb = mkApps (.construct iid cv.cidx List.nil) as' ∧ as.length = as'.length ∧
        ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesMR E B lps σ Γ Δ a a' := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c' us') as'.toArray = mkAppN (.const c us) as.toArray →
        c' = c ∧ us' = us ∧ as' = as := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  have hsa : specialArity σ c = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hc]
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain ⟨rfl, -, -⟩ := inj hx.symm
    rw [hc] at hq; cases hq
  | ctor hc' _ hnp hid _ hlen hall =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx.symm
    rw [hc] at hc'
    cases hc'
    exact .inr ⟨_, _, hnp, hid, rfl, hlen, hall⟩
  | app hns => exact absurd ⟨c, us, hfn, .inl ⟨cv, hc⟩⟩ hns
  | const _ hsa' =>
    cases hfn
    rw [hsa] at hsa'
    cases hsa'
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix hci hdef =>
    cases hfn
    rw [hc] at hci
    cases hci
    cases hdef
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := inj hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hc] at hd
    cases hd
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx.symm
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    rw [hsa] at har
    cases har
    omega
  | natZero =>
    cases hfn
    obtain ⟨⟨cv', hcv', -, hind, -, -⟩, -⟩ := H.natDecl
    rw [hc] at hcv'; cases hcv'
    exact absurd hind hnN
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv', hcv', -, hind, -, -⟩⟩ := H.natDecl
    rw [hc] at hcv'; cases hcv'
    exact absurd hind hnN
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn


/-- The erased block of a constructor that λ□ reaches through its erased dependencies. -/
theorem depsM_construct (hbinj : BlockNamesInj σ.decls) {T : Name}
    {iid : InductiveId} {c : Nat} {args : List LBTerm} (hid : IndIdOf σ T = some iid)
    (h : ErasesDepsMR E B σ lenv (.construct iid c args)) : ErasesInd E B σ lenv T := by
  cases h with
  | construct hid' hind => rw [SimInd.indIdOf_inj hbinj hid' hid] at hind; exact hind


end EraseProof.MachineMR
