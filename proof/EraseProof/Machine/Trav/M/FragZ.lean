import EraseProof.Machine.Trav.M.Frag
import EraseProof.Machine.Trav.M.NatZero

/-!
# The `.machine` induction with `Nat.zero` spines

`erasePureD_erasesM_fragZ`: `erasePureD_erasesM_frag` on a fragment whose constructor spines may
be headed by `Nat.zero` (`FragZM.ctorQ` excludes `Nat.succ` only): the constructor step
dispatches on the head (`visitExprM_ctor_stepZ`): `Nat.zero` by `visitAppM_natZero`, another
constructor by `visitAppM_ctor`. The closure condition `FragZM.zeroAr` (`Nat.zero` has no
parameter and no field) is a decidable check on the closure.

Not in the fragment: the recursor spines, the spines headed by `Nat.succ`, `Nat.casesOn`,
`Int.casesOn`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); the `.machine` encoding of `Nat` has
none in MetaRocq.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- The closure conditions of the fragment test with `Nat.zero` spines: those of the fragment without
them, with the exclusion of constructor heads restricted to `Nat.succ`, and `Nat.zero`'s arity `0`. -/
structure FragZM (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  mdataQ : ∀ {d e}, Q (.mdata d e) → Q e
  lamQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y))
  projQ : ∀ {s i b}, Q (.proj s i b) → Q b
  appQ : ∀ f a, Q (.app f a) → Q f ∧ Q a
  fvarQ : ∀ x, Q (.fvar x)
  ctorQ : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.succ
  natCtors : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
    c = ``Nat.zero ∨ c = ``Nat.succ
  zeroAr : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The constructor step at `.machine` with `Nat.zero` spines.** -/
theorem visitExprM_ctor_stepZ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (ih : StepIHM E B view cfg decls Q fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecM E B view cfg decls Q (fuel + 1) e := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok he ht hrun
  have hstep : ∀ (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps'))
      (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false),
      ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
        ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
        GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
    intro hrun hor
    by_cases hcz : c = ``Nat.zero
    · exact visitAppM_natZero hG hF.fvarQ hF.appQ hm hF.zeroAr ih hcz hfn hci hca hctx hsc hocc hq
        hok he ht hor hrun
    · exact visitAppM_ctor hG hF.fvarQ hF.appQ hF.natCtors ih ⟨hcz, hF.ctorQ e c us hq hfn⟩ hfn hci
        hca hctx hsc hocc hq hok he ht hor hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact hstep hrun hor
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact visitExprM_box hG hctx hok he ht hor
    exact hstep hrun hor
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **`StepsM` on the fragment with `Nat.zero` spines**, with no open step. -/
theorem stepsM_ofZ (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T) :
    StepsM E B decls view cfg Q where
  machine := hm
  mdataQ := hF.mdataQ
  lamQ := hF.lamQ
  projQ := hF.projQ
  appQ := hF.appQ
  litSplit := hsplit
  letE ih := visitExprM_letE_step hG hD hL.letV hL.letB ih
  ctor ih hfn hci hca := visitExprM_ctor_stepZ hG hm hF ih hfn hci hca
  cases ih hc hci := visitExprM_cases_step hG ⟨hF.lamQ, hF.appQ⟩ hC.fvApp hC.notNatInt ih hc hci
  quot ih hfn hci hca hqv hqs := visitExprM_quot_step hG hF.fvarQ hF.appQ ih hfn hci hca hqv hqs
  recr _ happ _ _ hrec := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => absurd hrec (hL.noRec hq happ)
  mutDeclStep ih := visitMutualM_step hG hdc hM hD ih

/-- **`erasePureD` at `.machine` on the fragment with `Nat.zero` spines**: the conjuncts
`ErasesM`, `ErasesDepsM`, `LenvClosed` of `erasePureD_erasesM_statement'`, with no open step. -/
theorem erasePureD_erasesM_fragZ
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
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
  erasePureD_erasesM_of_stepsM' (stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit) hG hM.inj hG.bn hG.irr
    hG.phase hax hsc hcE hQ he hty hrun

/-- `FragZM` holds on the empty closure with the fragment of free variables. -/
theorem fragZM_fvars : FragZM List.nil (fun e => ∃ x, e = .fvar x) where
  mdataQ h := by obtain ⟨_, h⟩ := h; cases h
  lamQ h := by obtain ⟨_, h⟩ := h; cases h
  projQ h := by obtain ⟨_, h⟩ := h; cases h
  appQ _ _ h := by obtain ⟨_, h⟩ := h; cases h
  fvarQ x := ⟨x, rfl⟩
  ctorQ _ _ _ h hfn := by obtain ⟨_, rfl⟩ := h; simp [Lean.Expr.getAppFn] at hfn
  natCtors _ _ h := nomatch h
  zeroAr _ h := nomatch h

end

end EraseProof.Machine.Trav.M
