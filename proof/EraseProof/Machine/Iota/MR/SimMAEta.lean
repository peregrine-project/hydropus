import EraseProof.Machine.SimMACases6
import EraseProof.Machine.CasesSuccOver
import EraseProof.Machine.EtaTotalEnv
import EraseProof.Machine.SimMAEta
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
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2
import EraseProof.Machine.Iota.MR.SimMACases3
import EraseProof.Machine.Iota.MR.SimMACases4
import EraseProof.Machine.Iota.MR.SimMACases5
import EraseProof.Machine.Iota.MR.SimMACases6

/-!
# `Nat.casesOn` on a successor literal under `EtaTotal`

`simM_casesLitSucc_ET`: the case `casesLitSucc` at a special-spine alternative, in an environment
with `EtaTotal`, for `SrcEvalMA`: the alternatives `ShortAltM2` (`simM_casesLitSucc_etaA`, no binder
named `limbs`), `SatAltM` (`simM_casesLitSucc_satA`), `CtorOverAltM`
(`simM_casesLitSucc_ctorOverA`), and no other (`casesLitSucc_rest`, `not_restAltM`). `EtaTotal`
holds on the closures of two test programs (`etaTotal_ble`, `etaTotal_ops`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed WHRedS)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`Nat.casesOn` on `k + 1` at a constructor alternative with at least its parameters and
fields**: vacuous (the over-applied `Nat.zero`/`Nat.succ` spines among them). -/
theorem simM_casesLitSucc_ctorOverA (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedMA E B lps σ) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hct : CtorOverAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ _ _
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₂
  subst halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  obtain ⟨X, Y, hl, -, -⟩ := happ.app_inv
  obtain ⟨c', us', bs, cv, rfl, hC, hlenC⟩ := hct
  obtain ⟨ι, η, s, c₀, ls, ps, fds, rfs, rest, rfl⟩ := ctorNode_tr_over henv hsub hC hlenC halt₀
  exact (appList_ctor_not_pi hE rest hl).elim

/-- **`casesLitSucc` at a special-spine alternative under `EtaTotal`**, for `SrcEvalMA`. -/
theorem simM_casesLitSucc_ET (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hT : EtaTotal σ)
    {c : Name} {us : List Level} {iv : InductiveVal} {m alt v : Lean.Expr} {k : Nat}
    {as : List Lean.Expr} (hsp : SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases hs : ShortAltM2 σ alt
  · obtain ⟨c', us', bs, x, A, b, bi, hfn, heta⟩ := hs
    exact simM_casesLitSucc_etaA H sr henv hE hsub hfn heta (binderNameOf_ne_limbs x) hcs hnat hlen
      hm hmv halt hv ihm iha
  by_cases hsat : SatAltM σ alt
  · obtain ⟨c', us', bs, ar, hfn, har, hge, hz, hsu⟩ := hsat
    exact simM_casesLitSucc_satA H sr henv hE hsub hfn har hge hz hsu hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases hco : CtorOverAltM σ alt
  · exact simM_casesLitSucc_ctorOverA henv hE hsub sr hco hcs hnat hlen hm hmv halt
  exact absurd (casesLitSucc_rest H.natDecl hsp hs hsat hco) (not_restAltM hT)



end EraseProof.MachineMR
