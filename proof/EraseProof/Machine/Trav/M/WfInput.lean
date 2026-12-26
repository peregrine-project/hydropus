import EraseProof.Machine.Trav.M.LenvZ
import LcnfProof.PassB5.Input

/-!
# The two definitions of pass B's input check agree

Pass B checks its input program with `inputCheck`. The field `WfLB.input` uses the copy in the
namespace `LcnfProof.PassB.N`. `inputCheckN_eq`: the two are definitionally equal, so results about
one apply to the other.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

/-- The copy of `inputCheck` that `WfLB.input` reads is pass B's. -/
theorem inputCheckN_eq : LcnfProof.PassB.N.inputCheck = LcnfProof.PassB.inputCheck := rfl

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

open Steps TravFrame in
/-- **`WfLB.input` of `erasePureD`'s output at `.machine`**, on the fragment of
`erasePureD_erasesM_fragZ`. -/
theorem erasePureD_input_fragZ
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
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    LcnfProof.PassB.N.inputCheck lenv tb = true := by
  obtain ⟨lenv', tb', hp, her, -, hcl⟩ :=
    erasePureD_erasesM_fragZ hG hdc hM hD hm hF hC hL hsplit hax hsc hcE hQ he hty hrun
  cases hp
  rw [inputCheckN_eq]
  exact LcnfProof.PassB5.inputCheck_of_closed (by simpa using ErasesM.closed he her)
    (fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1)

end

end EraseProof.Machine.Trav.M
