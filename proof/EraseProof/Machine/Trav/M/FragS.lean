import EraseProof.Machine.Trav.M.NatI
import EraseProof.Machine.Trav.M.FragZ

/-!
# The `.machine` induction with the registration invariant

`stepsMI_ofS`: the open steps of the `.machine` induction under the registration invariant
(`StepsMI` at `I := NatDepsReg`, `X := NatAx`) on the fragment with `Nat.zero` and `Nat.succ` spines (`FragSM`), with no open step. The closure conditions on the values are those of the
mutual-environment conditions at `NatAx`: the values and compiled pre-definitions of the operations of
`natMachineDeps` (Lean's `Nat.add` mentions `Nat.succ` and is defined by recursion) need not pass
the fragment test, because the traversal never visits them (they are registered before it and
stay registered).

`erasePureD_erasesM_fragS`: the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed` of
`erasePureD_erasesM_statement'` on that fragment, for closures that declare the operations as λ□
axioms (`AxDeclOKM`) under `extern := .preferAxiom`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`), with the invariant `wf_glob` of the
global environment carried through the induction.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **`StepsMI` under the registration invariant on the fragment with `Nat.zero` and `Nat.succ` spines**, with no open step. -/
theorem stepsMI_ofS (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvMR E B P decls view cfg NatAx Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragSM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q) (hN : NatEnvM E B)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T) :
    StepsMI E B decls view cfg NatDepsReg NatAx Q where
  machine := hm
  keep := keepI_natDepsReg hM.inj
  mdataQ := hF.mdataQ
  lamQ := hF.lamQ
  projQ := hF.projQ
  appQ := hF.appQ
  litSplit := hsplit
  letE ih := visitExprM_letE_stepI hG hD hL.letV hL.letB (keepI_natDepsReg hM.inj) ih
  ctor ih hfn hci hca :=
    visitExprM_ctor_stepS hG hm hF hN (keepI_natDepsReg hM.inj) id natAx_add ih hfn hci hca
  cases ih hc hci := visitExprM_cases_stepI hG ⟨hF.lamQ, hF.appQ⟩ hC.fvApp hC.notNatInt
    (keepI_natDepsReg hM.inj) ih hc hci
  quot ih hfn hci hca hqv hqs :=
    visitExprM_quot_stepI hG hF.fvarQ hF.appQ (keepI_natDepsReg hM.inj) ih hfn hci hca hqv hqs
  recr _ happ _ _ hrec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => absurd hrec (hL.noRec hq happ)
  mutDeclStep ih := visitMutualM_stepR hG hdc hM hD (keepI_natDepsReg hM.inj)
    (fun hI hnew => natDepsReg_fresh hI hnew) ih

/-- **`erasePureD` at `.machine` on the fragment with `Nat.zero` and `Nat.succ`
spines**, under the registration invariant: the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed`
of `erasePureD_erasesM_statement'`, with no open step, for a closure whose operations of
`natMachineDeps` are declared as λ□ axioms (`AxDeclOKM`) and whose other values pass the fragment
test (the mutual-environment conditions at `NatAx`). -/
theorem erasePureD_erasesM_fragS
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvMR E B P decls view cfg NatAx Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hF : FragSM decls Q) (hC : FragCasesM Q) (hL : FragLetM decls cfg Q) (hN : NatEnvM E B)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_stepsMI (stepsMI_ofS hG hdc hM hD hm hF hC hL hN hsplit) hG
    (fun _ _ _ hd => ⟨(declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1,
      natDepsReg_declare hG hM.inj hm hpa hirr hax hd⟩)
    hsc hcE hQ he hty hrun

end

end EraseProof.Machine.Trav.M
