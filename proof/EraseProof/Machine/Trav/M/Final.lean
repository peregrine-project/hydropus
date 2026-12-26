import EraseProof.Machine.Trav.M.CasesStep

/-!
# The `.machine` induction with three open steps

`StepsM` from the steps proved in `Trav/M/` and three open steps (`StepsOpen3M`: `letE`, the
recursor spines, `visitMutual`), for a fragment test `Q` with the closure conditions `FragM`, that
passes to a spine applied to a free variable and whose `casesOn` spines are not headed by
`Nat.casesOn`, `Int.casesOn` (`FragCasesM`); `erasePureD_erasesM_of_open3`: the conjuncts
`ErasesM`, `ErasesDepsM`, `LenvClosed` of `erasePureD_erasesM_statement'` from them.

Not in this fragment (open): the spines headed by `Nat.zero`, `Nat.succ` (run lemmas in
`Trav/Steps.lean`), by `Nat.casesOn` (`Trav/CasesNat.lean`) and by `Int.casesOn`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The open steps of the `.machine` induction**: `letE` (the frame lemma), the recursor
spines, `visitMutual` (the frame lemma). -/
structure StepsOpen3M {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  letE : ∀ {fuel x T v b nd}, StepIHM E B view cfg decls Q fuel →
    ExprSpecM E B view cfg decls Q (fuel + 1) (.letE x T v b nd)
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHM E B view cfg decls Q fuel →
    MutualSpecM E B view cfg decls (fuel + 1) c

/-- The fragment test's conditions used by the `casesOn` step. -/
structure FragCasesM (Q : Lean.Expr → Prop) : Prop where
  fvApp : ∀ f x, Q f → Q (.app f (.fvar x))
  notNatInt : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
    c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn

/-- **`StepsM` from the three open steps.** -/
theorem stepsM_of3 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
    (hC : FragCasesM Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hO : StepsOpen3M E B decls view cfg Q) : StepsM E B decls view cfg Q :=
  stepsM_of hG hm hF hsplit
    ⟨hO.letE, fun ih hc hci => visitExprM_cases_step hG hF.toLA hC.fvApp hC.notNatInt ih hc hci,
      hO.recr, hO.mutDeclStep⟩

/-- **`erasePureD` at `.machine` from the three open steps**: the conjuncts `ErasesM`,
`ErasesDepsM`, `LenvClosed` of `erasePureD_erasesM_statement'`, on the fragment `Q`. -/
theorem erasePureD_erasesM_of_open3 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
    (hC : FragCasesM Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hO : StepsOpen3M E B decls view cfg Q) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_stepsM' (stepsM_of3 hG hm hF hC hsplit hO) hG hinj hG.bn hG.irr hG.phase
    hax hsc hcE hQ he hty hrun

end EraseProof.Machine.Trav.M
