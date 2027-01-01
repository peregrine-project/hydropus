import LcnfProof.PassBN.AppFix

/-!
#Pass B is correct on terms, with fixpoint globals proved

`sim_evalEnv'`/`sim_applyV'`/`sim_lamApp'`: the mutual induction of `PassB3/Correct.lean` with the
hypothesis per fixpoint global (`CalleeSim`) replaced by the code of the fixpoint globals
(`FixCode`). The application of a fixpoint closure (`ApplyV.cfix`) is `app_cfix_code`, from the
induction hypotheses for the body of the definition, for the application of its value, and, when
the body is a `λ`, for the body of the `λ` (`sim_lamApp'`: the derivation of the application of
the closure contains the derivation of the body). No hypothesis concerns the evaluation of a term.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

mutual
/-- **Simulation of `EvalEnv`.** -/
theorem sim_evalEnv' {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i) :
    ∀ {ρ : List EVal} {t : LBTerm} {v : EVal}, EvalEnv lenv ρ t v → TermSim lenv P O R ρ t v
  | _, _, _, .bvar h => sim_bvar h
  | _, _, _, .box => sim_box H
  | _, _, _, .prim => sim_primLit
  | _, _, _, .lambda => sim_lambda
  | _, _, _, .fix => sim_fix
  | _, _, _, .construct h => sim_construct h
  | _, _, _, .const hl hb hd => sim_const H HK hl hb (sim_evalEnv' H HK HL HX hd)
  | _, _, _, .letIn h0 h1 => sim_letIn H (sim_evalEnv' H HK HL HX h0) (sim_evalEnv' H HK HL HX h1)
  | _, _, _, .app hf ha hap =>
    sim_app H (natHead_none_of_eval hf) (sim_evalEnv' H HK HL HX hf) (sim_evalEnv' H HK HL HX ha) hap
      (sim_applyV' H HK HL HX hap)
  | _, _, _, .caseCon hd hc hbr hlen hfl hb =>
    sim_caseCon H (sim_evalEnv' H HK HL HX hd) hc hbr hlen hfl (sim_evalEnv' H HK HL HX hb)
  | _, _, _, .caseBox hd hp hb hf =>
    sim_caseBox H (sim_evalEnv' H HK HL HX hd) hp hb (sim_evalEnv' H HK HL HX hf)
  | _, _, _, .projCon hd hc hlen hv => sim_projCon H (sim_evalEnv' H HK HL HX hd) hc hlen hv
  | _, _, _, .projBox hd hp => sim_projBox H (sim_evalEnv' H HK HL HX hd) hp
  | _, _, _, .natOp hs ha hx har hok =>
    sim_natOp H hs (sim_natArgs' H HK HL HX hs) (sim_evalEnv' H HK HL HX ha) hx har hok

/-- **Simulation of `NatArgs`.** -/
theorem sim_natArgs' {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i) :
    ∀ {ρ : List EVal} {t : LBTerm} {op : AsmNat.NatOp} {xs : List Nat},
      NatArgs lenv ρ t op xs → ArgsSim lenv P O R ρ t xs
  | _, _, _, _, .head _ _ => sim_argsHead
  | _, _, _, _, .arg hs ha hx =>
    sim_argsArg H (sim_natArgs' H HK HL HX hs) (sim_evalEnv' H HK HL HX ha) hx

/-- **Simulation of `ApplyV`.** -/
theorem sim_applyV' {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i) :
    ∀ {vf va v : EVal}, ApplyV lenv vf va v → AppOut lenv P O vf va v
  | _, _, _, .box => app_box H
  | _, _, _, .clos hd hb => app_clos_code H HL hd (sim_evalEnv' H HK HL HX hb)
  | _, _, _, .cfix hd hb hap =>
    app_cfix_code H HX hd (sim_evalEnv' H HK HL HX hb) (sim_applyV' H HK HL HX hap)
      (fun _ _ e => sim_lamApp' H HK HL HX (e ▸ hb) hap)
  | _, _, _, .con hl hlt => app_con H hl hlt

/-- The application of the value of a `λ` runs its body: the simulation of the body, from the
derivation of the application. -/
theorem sim_lamApp' {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i) :
    ∀ {ρ : List EVal} {na : BinderName} {b : LBTerm} {vf va v : EVal},
      EvalEnv lenv ρ (.lambda na b) vf → ApplyV lenv vf va v → TermSim lenv P O R (va :: ρ) b v
  | _, _, _, _, _, _, .lambda, .clos _ hb => sim_evalEnv' H HK HL HX hb
end

/-- **`lbox_pure_correct`** with the code of the fixpoint globals (`FixCode`) in place of the
hypothesis per callee. -/
theorem lbox_pure_correct' {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HX : ∀ f n mfix i, O f = some (.fix n mfix i) → FixCode lenv P O R f n mfix i)
    {ρ : List EVal} {t : LBTerm} {v : EVal}
    (h : EvalEnv lenv ρ t v) {Γ : List FVarId} {σ : IEnv} {st st1 st' : St} {c0 ctx : Ctx}
    {a : Atom} {x : FVarId} (hR : ∀ kn ∈ constsOf t, kn ∈ R) (hsc : ScopedIn Γ t)
    (hρ : EnvRel lenv O ρ Γ σ) (hfr : FreshFrom st.nextVar σ)
    (hdead : IEnv.find? σ deadVar = none)
    (hc : runM (compileTerm Γ t) lenv st = .ok ((c0, a), st1))
    (hm : runM (mat (c0, a)) lenv st1 = .ok ((ctx, x), st')) (hst : StIn P O st') :
    ∃ n w, Impure.evalCode P n σ (ctx (.return x)) = .ok w ∧ W lenv O v w := by
  have le := (Mono.mat _).le _ _ _ _ hm
  have out := sim_evalEnv' H HK HL HX h Γ σ st st1 c0 a hR hsc hρ hfr hdead hc (hst.mono le)
  exact sim_mat H ((compileTerm_mono Γ t).le _ _ _ _ hc).nextVar out hm (.return x) (W lenv O v)
    fun δ _ ⟨w, hw, hW⟩ => ⟨1, w, by simp [Impure.evalCode, hw, Res.ofOption], hW⟩

end LcnfProof.PassB.N
