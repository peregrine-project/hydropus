import EraseProof.Machine.CasesProof
import EraseProof.Machine.App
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

/-!
# Inversion of the erasure of an application (`nat := .machine`)

`app_invM`: under `ErasesMR`, an erasure of an application with more arguments than the arity of
its special head is `□` or an application of erasures. The spines of `Nat.casesOn` and `Nat.rec`
with extra arguments are such applications; a `Nat.succ` application is saturated, hence short.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasure of an application with more arguments than the arity of its head (no short
spine), whose head is no constructor, is `□` or an application of erasures: a `casesOn` spine
erased as a λ□ `case` or in its reduced form has an extra argument, which is the last one.
Reference: MetaRocq's `erases_mkApps_inv` (`MR E/ErasureProperties.v:105`). -/
theorem app_invM (H : MachineEnv E B lps σ lenv) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {tb : LBTerm} (hns : ¬ ShortSpine σ (.app f a))
    (hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv))
    (h : ErasesMR E B lps σ Γ Δ (.app f a) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (.app f a)) ∨
      ∃ tf ta, tb = .app tf ta ∧ ErasesMR E B lps σ Γ Δ f tf ∧ ErasesMR E B lps σ Γ Δ a ta := by
  generalize hx : Lean.Expr.app f a = x at h
  cases h with
  | app _ hf ha => cases hx; exact .inr ⟨_, _, rfl, hf, ha⟩
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | ctor hc =>
    obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx.symm
    exact absurd hc (hnc _ _ _ (SrcDefeq.getAppFn_mkAppN_const _ _ _))
  | @cases c iv us iid _ _ _ maj maj' pre alts extra brs extra' hco hnN hnr hss hid hpre halts hm hbrs
      hcf halt hlex hext =>
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · refine absurd (SimCases.shortSpine_of hx (SimCases.specialArity_casesOn hco) ?_) hns
      simp only [List.length_append, List.length_singleton, List.length_nil, hpre, halts,
        casesArity]
      omega
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [show pre ++ [maj] ++ alts ++ (ex ++ [y]) = (pre ++ [maj] ++ alts ++ ex) ++ [y] by
      simp] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    exact .inr ⟨_, _, SimCases.mkApps_snoc _ _ _,
      .cases hco hnN hnr hss hid hpre halts hm hbrs hcf halt hlex hext', hy⟩
  | @casesReduced c iv cn cv _ _ _ alt alt' us maj pre extra extra' hco hfe hcs hcv hidx hpre ha
      hlex hext =>
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · refine absurd (SimCases.shortSpine_of hx (SimCases.specialArity_casesOn hco) ?_) hns
      simp only [List.length_append, List.length_singleton, List.length_nil, hpre, hcs,
        casesArity]
      omega
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [show pre ++ [maj] ++ [alt] ++ (ex ++ [y]) = (pre ++ [maj] ++ [alt] ++ ex) ++ [y] by
      simp] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    refine .inr ⟨_, _, ?_, .casesReduced hco hfe hcs hcv hidx hpre ha hlex hext', hy⟩
    rw [← List.append_assoc, SimCases.mkApps_snoc]
  | quotMk hcq hk ha hlex hext =>
    rename_i extra extra'
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · exact absurd (SimCases.shortSpine_of (ar := 3) hx (by simp [specialArity, hcq, hk, quotEvalArity]) (by simp)) hns
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [← List.append_assoc] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    exact .inr ⟨_, _, SimCases.mkApps_snoc _ _ _, .quotMk hcq hk ha hlex hext', hy⟩
  | quotLift hcq hk hf hq hlex hext =>
    rename_i extra extra'
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · exact absurd (SimCases.shortSpine_of (ar := 6) hx (by simp [specialArity, hcq, hk, quotEvalArity]) (by simp)) hns
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [← List.append_assoc] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    refine .inr ⟨_, _, ?_, .quotLift hcq hk hf hq hlex hext', hy⟩
    rw [← List.cons_append, SimCases.mkApps_snoc]
  | @recLet c rv us minors F _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnN hF hps hms
      hmins his hlm hmin hli his' hmaj hlex hext =>
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · rw [List.append_nil] at hx
      refine absurd (SimCases.shortSpine_of
        (ar := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) hx
        (by simp [specialArity, hcr]) ?_) hns
      simp only [List.length_append, List.length_singleton, hps, hms, hmins, his]
      omega
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [← List.append_assoc] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    exact .inr ⟨_, _, SimCases.mkApps_snoc _ _ _,
      .recLet hcr hnN hF hps hms hmins his hlm hmin hli his' hmaj hlex hext', hy⟩
  | @recFix c rv us minors F _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnN hF hps hms
      hmins his hlw hmin hws hli his' hmaj hlex hext =>
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · rw [List.append_nil] at hx
      refine absurd (SimCases.shortSpine_of
        (ar := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) hx
        (by simp [specialArity, hcr]) ?_) hns
      simp only [List.length_append, List.length_singleton, hps, hms, hmins, his]
      omega
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [← List.append_assoc] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    refine .inr ⟨_, _, ?_, .recFix hcr hnN hF hps hms hmins his hlw hmin hws hli his' hmaj hlex hext',
      hy⟩
    rw [← List.append_assoc]; exact SimCases.mkApps_snoc _ _ _
  | eta heta =>
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    exact absurd (SimCases.shortSpine_of hx har hlt.le) hns
  | @casesNat c iv _ _ _ d d' z z' s s' us mot nn extra extra' hco hnat hd hz hs hlex hext =>
    rcases SimCases.eq_nil_or_snoc extra with rfl | ⟨ex, y, rfl⟩
    · refine absurd (SimCases.shortSpine_of hx (SimCases.specialArity_casesOn hco) ?_) hns
      have hiv := H.natCases _ _ hco hnat
      simp only [List.length_append, List.length_cons, List.length_nil, casesArity, casesMajor,
        hiv.params, hiv.indices, hiv.ctors]
      omega
    obtain ⟨ex', y', rfl⟩ : ∃ ex' y', extra' = ex' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc extra' with rfl | h
      · simp at hlex
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlex
    rw [← List.append_assoc] at hx
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hext', hy⟩ := SimCases.forall_snoc hlex hext
    exact .inr ⟨_, _, SimCases.mkApps_snoc _ _ _, .casesNat hco hnat hd hz hs hlex hext', hy⟩
  | @natRec c rv _ _ _ us as as' hcr hall hsat hlen hargs hmot =>
    rcases SimCases.eq_nil_or_snoc as with rfl | ⟨ini, y, rfl⟩
    · cases hx
    obtain ⟨ini', y', rfl⟩ : ∃ ini' y', as' = ini' ++ [y'] := by
      rcases SimCases.eq_nil_or_snoc as' with rfl | h
      · simp at hlen
      · exact h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    obtain ⟨bs, hbs, rfl⟩ := SrcDefeq.spine_app hx.symm
    obtain ⟨rfl, h2⟩ := List.append_inj' hbs.symm rfl
    obtain rfl : y = a := by simpa using h2.symm
    obtain ⟨hargs', hy⟩ := SimCases.forall_snoc hlen hargs
    have hs' : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ bs.length := by
      by_contra hlt
      refine hns ⟨c, us, rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1,
        by rw [hx]; exact SrcDefeq.getAppFn_mkAppN_const _ _ _,
        by simp [specialArity, hcr], ?_⟩
      rw [hx, SrcDefeq.getAppNumArgs_mkAppN_const]
      simp only [List.length_append, List.length_singleton]
      omega
    exact .inr ⟨_, _, SimCases.mkApps_snoc _ _ _, .natRec hcr hall hs' hlen hargs' (natRecMotive_of_append hmot), hy⟩
  | natSucc =>
    cases hx
    obtain ⟨-, ⟨cv, hcv, -, -, hp, hf⟩⟩ := H.natDecl
    exact absurd ⟨``Nat.succ, _, 1, rfl, by simp [specialArity, hcv, hp, hf], by rfl⟩ hns
  | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | mdata => cases hx

end EraseProof.MachineMR
