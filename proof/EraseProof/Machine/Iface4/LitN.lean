import EraseProof.Machine.Iface4.LamN

/-!
# The terms that `visitExpr` erases only to `□`

`exprSpecN_fail`: `visitExpr` succeeds on a bound variable, a sort, a Π-type or a metavariable only
when the erasability oracle answers `true`. The result is then `□`, which is an erasure of the term, so
the specification `ExprSpecN` holds.

Counterpart: MetaRocq's rule `erases_box` (`MR E/Extract.v:117`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The rejected terms over `StateOKMX`**: on a bound variable, sort, Π-type or metavariable, a successful run of `visitExpr` is
the oracle's `□`. Counterpart: MetaRocq's rule `erases_box` (`MR E/Extract.v:117`). -/
theorem exprSpecN_fail (hG : CoreEnvM E B P decls view cfg) {fuel : Nat} {e : Lean.Expr}
    (hk : (e.isBVar || e.isSort || e.isForall || e.isMVar) = true) :
    ExprSpecN E B view cfg decls (fuel + 1) e := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  cases e <;> simp [Lean.Expr.isBVar, Lean.Expr.isSort, Lean.Expr.isForall, Lean.Expr.isMVar] at hk <;>
  · rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    · cases hrun

/-- **The literal step over `StateOKMX`** (`visitExprM_lit_stepI` at the corrected
relation): a string literal has no translation; a `Nat` literal at most `machineMaxLiteral` is its
`primInt` (`ErasesMR.litSmall`); a larger one is the erasure of its limb split
(`ErasesMR.litBig`), from the specification up to `fuel` of the limb split, which has a typed
translation (`hsplit`). Counterpart: none. -/
theorem exprSpecN_lit (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine) {fuel : Nat}
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ m ≤ fuel, ExprSpecN E B view cfg decls m (natLimbSplit k)) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {l : Literal} :
    ExprSpecN E B view cfg decls (fuel + 1) (.lit l) := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = .natVal k := by
    cases l with
    | natVal k => exact ⟨k, rfl⟩
    | strVal s =>
      exfalso
      generalize hx : Lean.Expr.lit (.strVal s) = x at he
      cases he with
      | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
      | _ => cases hx
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hm
  cases fuel with
  | zero => rw [visitLiteral] at hrun; cases hrun
  | succ f =>
  by_cases hk : k ≤ machineMaxLiteral
  · obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm' hk hrun
    exact ⟨.litSmall hk, .prim, hok, LenvExt.refl, Nat.le_refl _⟩
  · have hk' : machineMaxLiteral < k := by omega
    have hb := visitLiteral_big_run hm' hk' hrun
    obtain ⟨ihs, t', he', ht'⟩ := hsplit hk' he ht
    obtain ⟨her, hdeps, hok', hx, hn⟩ := ihs f (Nat.le_succ _) he' ht' hctx hok hb
    exact ⟨.litBig hk' her, hdeps, hok', hx, hn⟩

end

end EraseProof.Machine.Iface4
