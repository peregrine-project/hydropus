import EraseProof.Machine.CasesProj
import EraseProof.Machine.CasesProjProp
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

/-!
# Erasures of neutral proofs

A neutral proof is a spine headed by an atom constant (`AtomSpine`) or by a projection
(`PropProj`, `DecPfSpine`). An erasure of an atom spine has the head `□`
(`ErasesMR.headOf_atomSpine`); an erasure of a projection-headed spine has the head `□` or a λ□
projection (`ErasesMR.headOf_propProj`, `ErasesMR.headOf_decPf`). No result of `LBEvalS` is headed
by a projection, so an erasure of a neutral proof that is a λ□ result is `□` (`atomSpine_boxM`,
`propProj_boxM`, `projSpine_boxM`).

Counterpart: none; on the λ□ side the projection of `□` is MetaRocq's `eval_proj_prop`
(`erasure/theories/EWcbvEval.v:238`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}





/-- An erasure of an atom spine is headed by `□`. -/
theorem _root_.EraseProof.Machine.ErasesMR.headOf_atomSpine (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm}
    (hsp : AtomSpine σ e) (h : ErasesMR E B lps σ Γ Δ e tb) : headOf tb = .box := by
  obtain ⟨⟨cz, hcz, -⟩, ⟨cs, hcs, -⟩⟩ := H.natDecl
  induction hsp generalizing tb with
  | @const c₀ us₀ ha =>
    have hns := isAtom_not_specialM ha
    have hfn : (Lean.Expr.const c₀ us₀).getAppFn = .const c₀ us₀ := rfl
    generalize hx : Lean.Expr.const c₀ us₀ = x at h
    cases h with
    | box => rfl
    | const hat | fixVar hat | constFix _ _ _ hat => cases hx; rw [ha] at hat; cases hat
    | ctor hc => obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inl ⟨_, hc⟩) hns
    | cases hc | casesReduced hc | casesNat hc =>
      obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inr (.inl ⟨_, hc⟩)) hns
    | quotMk hc hk | quotLift hc hk =>
      obtain rfl := mkAppN_head hx.symm hfn
      exact absurd (.inr (.inr (.inl ⟨_, hc, by rw [hk]; rfl⟩))) hns
    | recLet hc | recFix hc | natRec hc =>
      obtain rfl := mkAppN_head hx.symm hfn; exact absurd (.inr (.inr (.inr ⟨_, hc⟩))) hns
    | eta heta =>
      obtain rfl := mkAppN_head hx.symm hfn
      obtain ⟨_, har, _⟩ := SimCases.etaSpine?_lt heta
      rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
        ⟨rv, hrv, -⟩
      · exact absurd (.inl ⟨_, hcv⟩) hns
      · exact absurd (.inr (.inl ⟨_, hiv⟩)) hns
      · exact absurd (.inr (.inr (.inl ⟨_, hqv, by rw [hqa]; rfl⟩))) hns
      · exact absurd (.inr (.inr (.inr ⟨_, hrv⟩))) hns
    | natZero => cases hx; exact absurd (.inl ⟨_, hcz⟩) hns
    | bvar | fvar | lam | letE | app | proj | litSmall | litBig | litVal | natSucc | mdata =>
      cases hx
  | @app f a hf ih =>
    obtain ⟨c₀, us₀, he₀, ha₀⟩ := RelInst.atomSpine_head (AtomSpine.app (a := a) hf)
    have hns := isAtom_not_specialM ha₀
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor hc => rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inl ⟨_, hc⟩) hns
    | cases hc | casesReduced hc | casesNat hc =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inr (.inl ⟨_, hc⟩)) hns
    | quotMk hc hk | quotLift hc hk =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
      exact absurd (.inr (.inr (.inl ⟨_, hc, by rw [hk]; rfl⟩))) hns
    | recLet hc | recFix hc | natRec hc =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀; exact absurd (.inr (.inr (.inr ⟨_, hc⟩))) hns
    | eta heta =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
      obtain ⟨_, har, _⟩ := SimCases.etaSpine?_lt heta
      rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
        ⟨rv, hrv, -⟩
      · exact absurd (.inl ⟨_, hcv⟩) hns
      · exact absurd (.inr (.inl ⟨_, hiv⟩)) hns
      · exact absurd (.inr (.inr (.inl ⟨_, hqv, by rw [hqa]; rfl⟩))) hns
      · exact absurd (.inr (.inr (.inr ⟨_, hrv⟩))) hns
    | natSucc =>
      cases hx
      simp only [Lean.Expr.getAppFn] at he₀
      cases he₀
      exact absurd (.inl ⟨_, hcs⟩) hns
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of a `PropProj` spine is headed by `□` or by a λ□ projection. -/
theorem _root_.EraseProof.Machine.ErasesMR.headOf_propProj {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm} (hp : PropProj σ e)
    (h : ErasesMR E B lps σ Γ Δ e tb) : headOf tb = .box ∨ ∃ p x, headOf tb = .proj p x := by
  induction hp generalizing tb with
  | proj | projProj =>
    generalize hx : Lean.Expr.proj _ _ _ = x at h
    cases h with
    | box => exact .inl rfl
    | proj => exact .inr ⟨_, _, rfl⟩
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
      | natZero | natSucc | mdata => cases hx
  | @app f a hf ih =>
    obtain ⟨S₀, i₀, e₀, he₀⟩ := RelInst.propProj_head (PropProj.app (a := a) hf)
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => exact .inl rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
    | natSucc => cases hx; simp [Lean.Expr.getAppFn] at he₀
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of an atom spine that λ□ reaches is `□`. -/
theorem atomSpine_boxM (H : MachineEnv E B lps σ lenv) {e : Lean.Expr} {tb s : LBTerm}
    (hsp : AtomSpine σ e) (h : ErasesMR E B lps σ .nil List.nil e tb)
    (hv : LBEvalS RNatS defaultFlags lenv s tb) : tb = .box :=
  evalS_eq_box_of_headOf hv (ErasesMR.headOf_atomSpine H hsp h)

/-- An erasure of a `PropProj` spine that λ□ reaches is `□`. -/
theorem propProj_boxM {e : Lean.Expr} {tb s : LBTerm} (hp : PropProj σ e)
    (h : ErasesMR E B lps σ .nil List.nil e tb) (hv : LBEvalS RNatS defaultFlags lenv s tb) :
    tb = .box := by
  rcases ErasesMR.headOf_propProj hp h with hb | ⟨p, x, hpx⟩
  · exact evalS_eq_box_of_headOf hv hb
  · exact absurd hpx (evalS_headOf_ne_proj hv p x)

/-- An erasure of a spine headed by the proof field of a comparison is headed by `□` or by a λ□
projection. -/
theorem _root_.EraseProof.Machine.ErasesMR.headOf_decPf {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {tb : LBTerm} (hp : DecPfSpine e)
    (h : ErasesMR E B lps σ Γ Δ e tb) : headOf tb = .box ∨ ∃ p x, headOf tb = .proj p x := by
  induction hp generalizing tb with
  | base c x y =>
    generalize hx : decPf c (.lit (.natVal x)) (.lit (.natVal y)) = z at h
    unfold decPf at hx
    cases h with
    | box => exact .inl rfl
    | proj => exact .inr ⟨_, _, rfl⟩
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
      | natZero | natSucc | mdata => cases hx
  | @app f a hf ih =>
    obtain ⟨S₀, i₀, e₀, he₀⟩ := (DecPfSpine.app a hf).head
    generalize hx : Lean.Expr.app f a = x at h he₀
    cases h with
    | box => exact .inl rfl
    | app _ hf' => cases hx; have h1 := ih hf'; simp only [headOf]; exact h1
    | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
      rw [SrcDefeq.getAppFn_mkAppN_const] at he₀; cases he₀
    | natSucc => cases hx; simp [Lean.Expr.getAppFn] at he₀
    | bvar | fvar | lam | letE | const | fixVar | constFix | proj | litSmall | litBig | litVal
      | natZero | mdata => cases hx

/-- An erasure of a projection-headed spine (`PropProj`, `DecPfSpine`) that λ□ reaches is `□`. -/
theorem projSpine_boxM {e : Lean.Expr} {tb s : LBTerm} (hp : PropProj σ e ∨ DecPfSpine e)
    (h : ErasesMR E B lps σ .nil List.nil e tb) (hv : LBEvalS RNatS defaultFlags lenv s tb) :
    tb = .box := by
  rcases hp.elim (fun hp => ErasesMR.headOf_propProj hp h) (fun hp => ErasesMR.headOf_decPf hp h)
    with hb | ⟨p, x, hpx⟩
  · exact evalS_eq_box_of_headOf hv hb
  · exact absurd hpx (evalS_headOf_ne_proj hv p x)


end EraseProof.MachineMR
