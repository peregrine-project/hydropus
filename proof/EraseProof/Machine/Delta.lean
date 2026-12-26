import EraseProof.Machine.Levels

/-!
# The simulation for machine naturals: unfolding of constants

`simM_delta`: the case `SrcEvalM.delta` of the simulation. An unfoldable constant erases to `□` or to its λ□ constant
(`const_invM`); the λ□ declaration at its kername is its own (`KernameInj`), whose body erases the
constant's value (`ErasesDeclM`), at the occurrence's levels too (`ErasesM.instLevels`).
Counterpart: the `eval_delta` case of `erases_correct`
(`erasure/theories/ErasureCorrectness.v:152`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasure of an unfoldable constant, without fix variables, is its λ□ constant or `□`. -/
theorem const_invM (H : MachineEnv E B lps σ lenv) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {ci : ConstantInfo} {b : Lean.Expr}
    {tb : LBTerm} (hΔ : ∀ y, Δ.findFix y = none)
    (hu : σ.unfold? c = some (ci, b)) (h : ErasesM E B lps σ Γ Δ (.const c us) tb) :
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

/-- **δ** (`SrcEvalM.delta`). -/
theorem simM_delta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hinj : KernameInj σ.decls) {c : Name} {us : List Level} {ci : ConstantInfo}
    {body v : Lean.Expr} (hk : kernelOp? c = none) (hu : σ.unfold? c = some (ci, body))
    (hb : SrcEvalM σ (SrcConv E B lps) (Pure.instLevels ci.levelParams us body) v)
    (ih : SimM E B lps σ lenv (Pure.instLevels ci.levelParams us body) v) :
    SimM E B lps σ lenv (.const c us) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hev : SrcEvalM σ (SrcConv E B lps) (.const c us) v := .delta hk hu hb
  obtain ⟨b', hb', hred⟩ := ProgEnv.unfold henv hsub hu he
  have hd := WHRed.defeq hE hred hok ht
  obtain ⟨hfd, hax, -, hrp⟩ := SimCases.unfold?_spec hu
  obtain ⟨dv, η, ls, rfl, rfl, -, hls, hval, -⟩ := henv.unfold_delta hsub hu he
  rcases const_invM H (fun _ => rfl) hu her with rfl | ⟨rfl, hbx⟩
  · generalize hk' : toKername c = kn at hdeps
    cases hdeps with
    | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hfd]; rfl) (by rw [hfd₂]; rfl) hk'
      rw [hfd] at hfd₂
      cases hfd₂
      simp only [ErasesDeclM, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, -, b'', hcb, herb⟩ | ⟨-, pre, -, -, -, hpre, -⟩
      · rw [hax] at hax'; cases hax'
      · obtain ⟨res, hres, hevres, hnum⟩ := ih hb' ⟨_, hd.right⟩
          (ErasesM.instLevels H henv hE hsub hls hval herb) (hbody b'' hcb)
        exact ⟨res, hres, .delta hl hcb hevres, hnum⟩
      · rw [hrp] at hpre; cases hpre
    | natRec hl =>
      obtain ⟨rv, hrv⟩ := H.natRecKn c _ hfd hk'
      cases hrv
  · exact simM_box H sr hev hbx

end EraseProof.Machine
