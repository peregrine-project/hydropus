import EraseProof.Machine.Trav.M.Quot
import EraseProof.Machine.Trav.M.Ctor

/-!
# Closure conditions of a fragment test

A fragment is given by a predicate `Q` on Lean expressions, the fragment test. `FragLAM Q` says that
`Q` passes from a λ to its body opened with a free variable, and from an application to its function
and its argument. The step for `casesOn` spines uses this.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **The steps of the `.machine` induction that are open**: `letE` (the frame
lemma), the spines headed by a recognized `casesOn` and by a
recursor, and `visitMutual`. -/
structure StepsOpenM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  letE : ∀ {fuel x T v b nd}, StepIHM E B view cfg decls Q fuel →
    ExprSpecM E B view cfg decls Q (fuel + 1) (.letE x T v b nd)
  cases : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHM E B view cfg decls Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecM E B view cfg decls Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHM E B view cfg decls Q fuel →
    MutualSpecM E B view cfg decls (fuel + 1) c

/-- **The fragment test's closure conditions** used by the proved steps. -/
structure FragM (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  projQ : ∀ {s i b}, Q (.proj s i b) → Q b
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a
  fvarQ : ∀ x, Q (.fvar x)
  ctorQ : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ
  natCtors : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
    c = ``Nat.zero ∨ c = ``Nat.succ

/-- The closure conditions of the fragment test that the `casesOn` step uses: the test passes to
the body of a `λ` opened with a free variable and to both sides of an application. -/
structure FragLAM (Q : Lean.Expr → Prop) : Prop where
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a

theorem FragM.toLA {decls : List ConstantInfo} {Q : Lean.Expr → Prop} (h : FragM decls Q) :
    FragLAM Q :=
  ⟨h.lamQ, h.appQ⟩

/-- **`StepsM` from the open steps** and the closure conditions. -/
theorem stepsM_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hO : StepsOpenM E B decls view cfg Q) : StepsM E B decls view cfg Q where
  machine := hm
  mdataQ := hF.mdataQ
  lamQ := hF.lamQ
  projQ := hF.projQ
  appQ := hF.appQ
  litSplit := hsplit
  letE := hO.letE
  ctor ih hfn hci hca := visitExprM_ctor_step hG hF.fvarQ hF.appQ hF.ctorQ hF.natCtors ih hfn hci hca
  cases := hO.cases
  quot ih hfn hci hca hqv hqs := visitExprM_quot_step hG hF.fvarQ hF.appQ ih hfn hci hca hqv hqs
  recr := hO.recr
  mutDeclStep := hO.mutDeclStep

/-- **`erasePureD` at `.machine` from the open steps of this run**: `erasePureD_erasesM_of_stepsM'`
with `StepsM` from `stepsM_of`. Its open premises are the four steps of `StepsOpenM`; the other
premises are facts about the closure and the term. -/
theorem erasePureD_erasesM_of_open {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hO : StepsOpenM E B decls view cfg Q) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_of_stepsM' (stepsM_of hG hm hF hsplit hO) hG hinj hG.bn hG.irr hG.phase hax
    hsc hcE hQ he hty hrun

end EraseProof.Machine.Trav.M
