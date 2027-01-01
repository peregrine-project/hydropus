import LcnfProof.PassBN.SimNat

/-!
# Pass B with `Nat` primitives is correct on terms, under the hypothesis per callee

`sim_evalEnv`/`sim_applyV`: mutual induction on `EvalEnv`/`ApplyV`, one simulation lemma per rule.
The hypotheses are those of `CodeHyp` (the globals `boxfn` and the constructor wrappers),
`ConstCode` (the global of each constant of `R` is the compilation of its body), `LamCode` (the
global lifted from a `λ` is the compilation of its body; the application of the closure is then
proved, `app_clos_code`, from the induction hypothesis for the body) and `CalleeSim` for the
globals of fixpoints (the hypothesis per callee: the application of a fixpoint closure). No
hypothesis concerns the evaluation of a term: the application of fixpoint globals is the only open
semantic step.

`lbox_pure_correct`: the design's statement for a compiled term whose atom is allocated (`mat`)
and returned: the code evaluates, from a related environment, to a related value.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

mutual
/-- **Simulation of `EvalEnv`.** -/
theorem sim_evalEnv {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HF : ∀ f n mfix i, O f = some (.fix n mfix i) → CalleeSim lenv P O f (.fix n mfix i)) :
    ∀ {ρ : List EVal} {t : LBTerm} {v : EVal}, EvalEnv lenv ρ t v → TermSim lenv P O R ρ t v
  | _, _, _, .bvar h => sim_bvar h
  | _, _, _, .box => sim_box H
  | _, _, _, .prim => sim_primLit
  | _, _, _, .lambda => sim_lambda
  | _, _, _, .fix => sim_fix
  | _, _, _, .construct h => sim_construct h
  | _, _, _, .const hl hb hd => sim_const H HK hl hb (sim_evalEnv H HK HL HF hd)
  | _, _, _, .letIn h0 h1 => sim_letIn H (sim_evalEnv H HK HL HF h0) (sim_evalEnv H HK HL HF h1)
  | _, _, _, .app hf ha hap =>
    sim_app H (natHead_none_of_eval hf) (sim_evalEnv H HK HL HF hf) (sim_evalEnv H HK HL HF ha) hap (sim_applyV H HK HL HF hap)
  | _, _, _, .caseCon hd hc hbr hlen hfl hb =>
    sim_caseCon H (sim_evalEnv H HK HL HF hd) hc hbr hlen hfl (sim_evalEnv H HK HL HF hb)
  | _, _, _, .caseBox hd hp hb hf =>
    sim_caseBox H (sim_evalEnv H HK HL HF hd) hp hb (sim_evalEnv H HK HL HF hf)
  | _, _, _, .projCon hd hc hlen hv => sim_projCon H (sim_evalEnv H HK HL HF hd) hc hlen hv
  | _, _, _, .projBox hd hp => sim_projBox H (sim_evalEnv H HK HL HF hd) hp
  | _, _, _, .natOp hs ha hx har hok =>
    sim_natOp H hs (sim_natArgs H HK HL HF hs) (sim_evalEnv H HK HL HF ha) hx har hok

/-- **Simulation of `NatArgs`.** -/
theorem sim_natArgs {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HF : ∀ f n mfix i, O f = some (.fix n mfix i) → CalleeSim lenv P O f (.fix n mfix i)) :
    ∀ {ρ : List EVal} {t : LBTerm} {op : AsmNat.NatOp} {xs : List Nat},
      NatArgs lenv ρ t op xs → ArgsSim lenv P O R ρ t xs
  | _, _, _, _, .head _ _ => sim_argsHead
  | _, _, _, _, .arg hs ha hx =>
    sim_argsArg H (sim_natArgs H HK HL HF hs) (sim_evalEnv H HK HL HF ha) hx

/-- **Simulation of `ApplyV`.** -/
theorem sim_applyV {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HF : ∀ f n mfix i, O f = some (.fix n mfix i) → CalleeSim lenv P O f (.fix n mfix i)) :
    ∀ {vf va v : EVal}, ApplyV lenv vf va v → AppOut lenv P O vf va v
  | _, _, _, .box => app_box H
  | _, _, _, .clos hd hb => app_clos_code H HL hd (sim_evalEnv H HK HL HF hb)
  | _, _, _, .cfix hd hb hap => fun wf wa hf ha => by
    cases hf with
    | cfix hO hus => exact HF _ _ _ _ hO _ _ _ _ rfl hus (.cfix hd hb hap) wa ha
    | num h => simp [decV] at h
  | _, _, _, .con hl hlt => app_con H hl hlt
end

/-- **`lbox_pure_correct`** (design note §3.4) for a compiled term: if `t` evaluates to `v` in
`ρ`, and the code `ctx` with the variable `x` is the compilation of `t` in `Γ` followed by the
allocation of its atom, then from an environment `σ` related to `ρ` along `Γ` the code
`ctx (return x)` evaluates, with enough fuel, to a value related to `v` by `W`. -/
theorem lbox_pure_correct {R : List Kername} (H : CodeHyp lenv P) (HK : ConstCode lenv P O R)
    (HL : ∀ f n b, O f = some (.lam n b) → LamCode lenv P O R f n b)
    (HF : ∀ f n mfix i, O f = some (.fix n mfix i) → CalleeSim lenv P O f (.fix n mfix i)) {ρ : List EVal} {t : LBTerm} {v : EVal}
    (h : EvalEnv lenv ρ t v) {Γ : List FVarId} {σ : IEnv} {st st1 st' : St} {c0 ctx : Ctx}
    {a : Atom} {x : FVarId} (hR : ∀ kn ∈ constsOf t, kn ∈ R) (hsc : ScopedIn Γ t)
    (hρ : EnvRel lenv O ρ Γ σ) (hfr : FreshFrom st.nextVar σ)
    (hdead : IEnv.find? σ deadVar = none)
    (hc : runM (compileTerm Γ t) lenv st = .ok ((c0, a), st1))
    (hm : runM (mat (c0, a)) lenv st1 = .ok ((ctx, x), st')) (hst : StIn P O st') :
    ∃ n w, Impure.evalCode P n σ (ctx (.return x)) = .ok w ∧ W lenv O v w := by
  have le := (Mono.mat _).le _ _ _ _ hm
  have out := sim_evalEnv H HK HL HF h Γ σ st st1 c0 a hR hsc hρ hfr hdead hc (hst.mono le)
  exact sim_mat H ((compileTerm_mono Γ t).le _ _ _ _ hc).nextVar out hm (.return x) (W lenv O v)
    fun δ _ ⟨w, hw, hW⟩ => ⟨1, w, by simp [Impure.evalCode, hw, Res.ofOption], hW⟩

end LcnfProof.PassB.N
