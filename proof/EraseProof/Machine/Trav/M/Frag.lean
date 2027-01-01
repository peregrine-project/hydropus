import EraseProof.Machine.Trav.M.FinalLet
import EraseProof.Machine.Trav.M.Mutual

/-!
# The `.machine` induction with no open step

`erasePureD_erasesM_frag`: the conjuncts `ErasesM`, `ErasesDepsM`, `LenvClosed` of
`erasePureD_erasesM_statement'` for `erasePureD` at `nat := .machine`, on a fragment test `Q` with
the closure conditions `FragM`, `FragCasesM`, `FragLetM`, under the closure conditions `CoreEnvM`,
`MutEnvM` and the frame lemma's `FrameM.DeclsOK`. The induction has no open step; the `letE` step
is `visitExprM_letE_step`.

Not in the fragment: the recursor spines (`FragLetM.noRec`), the spines headed by `Nat.zero`,
`Nat.succ` (`FragM.ctorQ`), `Nat.casesOn`, `Int.casesOn` (`FragCasesM.notNatInt`).

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`); the erasure part of `erase_correct`
(`MR E/ErasureFunctionProperties.v`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- **`StepsOpenMutM` holds**: the `visitMutual` step at `.machine`. -/
theorem stepsOpenMutM_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) : StepsOpenMutM E B decls view cfg Q where
  mutDeclStep ih := visitMutualM_step hG hdc hM hD ih

/-- **`erasePureD` at `.machine` on the fragment `Q`**: the conjuncts `ErasesM`, `ErasesDepsM`,
`LenvClosed` of `erasePureD_erasesM_statement'`, with no open step. -/
theorem erasePureD_erasesM_frag {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragM decls Q)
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
  erasePureD_erasesM_of_mut hG hm hF hC hL hD hsplit (stepsOpenMutM_of hG hdc hM hD) hM.inj hax hsc
    hcE hQ he hty hrun

/-- `MutEnvM` holds on the empty program and closure with the empty fragment. -/
theorem mutEnvM_nil {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} : MutEnvM E B List.nil List.nil view cfg (fun _ => False) where
  inj := fun _ _ h => by simp [findDecl] at h
  pre := ⟨(fun _ h => nomatch h), fun P₁ _ _ _ h => by cases P₁ <;> simp at h⟩
  preRead := fun _ h => nomatch h
  readQ := fun _ h => nomatch h

end EraseProof.Machine.Trav.M
