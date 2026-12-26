import EraseProof.Machine.Iface4.NatRecStep
import EraseProof.Machine.Iface4.AbstractMR
import EraseProof.Machine.Trav.M.Lam

/-!
# The specification of `visitExpr`, and closing a variable in the dependencies

* `ExprSpecN`: the specification of `visitExpr` on a term at a given fuel: `ArgSpecN` in every
  context. It does not hold for every term, because some constructs have no rule in `ErasesMR` (such
  as `Int.casesOn` at `.machine`).
* `ErasesDepsMR.toBvar`: replacing a free variable of a λ□ term by a bound one keeps its erased
  dependencies `ErasesDepsMR`.

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`) for `ExprSpecN`; none for the
closing of a variable.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- Closing a variable in `ErasesDepsMR`: abstracting a free variable keeps the dependencies. -/
theorem ErasesDepsMR.toBvar {t : LBTerm} {x : FVarId} (h : ErasesDepsMR E B σ lenv t) :
    ∀ k, ErasesDepsMR E B σ lenv (_root_.toBvar x k t) := by
  induction h with
  | box => intro; exact .box
  | bvar => intro; exact .bvar
  | fvar =>
    intro k
    simp only [_root_.toBvar]
    split
    · exact .bvar
    · exact .fvar
  | lambda _ ih => intro k; exact .lambda (ih _)
  | letIn _ _ ihv ihb => intro k; exact .letIn (ihv _) (ihb _)
  | app _ _ ihf iha => intro k; exact .app (ihf _) (iha _)
  | const hc hl hd hb hne _ => intro; exact .const hc hl hd hb hne
  | construct hi hind _ ih =>
    intro k
    refine .construct hi hind fun a' ha' => ?_
    obtain ⟨a, ha, rfl⟩ := mem_toBvarList ha'
    exact ih a ha k
  | case hi hind _ _ ihd ihb =>
    intro k
    refine .case hi hind (ihd k) fun b' hb' => ?_
    obtain ⟨b, hb, he⟩ := mem_toBvarAlts hb'
    rw [he]
    exact ihb b hb _
  | proj hi hind _ ih => intro k; exact .proj hi hind (ih k)
  | fix _ ih =>
    intro k
    simp only [_root_.toBvar]
    refine .fix fun d' hd' => ?_
    obtain ⟨d, hd, he⟩ := mem_toBvarDefs hd'
    rw [he]
    exact ih d hd _
  | prim => intro; exact .prim
  | natRec h1 h2 h3 h4 h5 => intro; exact .natRec h1 h2 h3 h4 h5

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The specification of `visitExpr` over `StateOKMX` at a fuel**: `ArgSpecN` in every context.
Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
def ExprSpecN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (fuel : Nat) (e : Lean.Expr) : Prop :=
  ∀ ⦃lps : List Name⦄ ⦃n : Nat⦄ ⦃Γ : Metalean.Ctx ζ lps.length 0 n⦄ ⦃Δ : MLCtx ζ lps.length n⦄
    ⦃tc : TravCtx⦄, ArgSpecN E B view cfg decls lps Γ Δ tc fuel e

/-- **The `lam` step over `StateOKMX`** (`visitExprM_lam_stepI` at the corrected
relation): for a fragment `Q` that passes to the opened body, from the specification at fuel `k`
of the terms of `Q`, the specification at `k + 2` of a λ of `Q`.
Counterpart: the `tLambda` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecN_lam (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    {k : Nat} (ih : ∀ e, Q e → ExprSpecN E B view cfg decls k e) {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo} (hq : Q (.lam x A b bi)) :
    ExprSpecN E B view cfg decls (k + 2) (.lam x A b bi) := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rw [visitLambda] at hrun
  simp only [lambdaMonocular, withLocalDecl] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLambda_run (l := ⟨pureFVar ps.next, x, A, none⟩) rfl rfl] at hrun
  cases hrun
  obtain ⟨A', b', rfl, hA, hb⟩ := trM_lam_inv he
  obtain ⟨T, hT⟩ := ht
  obtain ⟨tb', -, hb', hTeq⟩ := Metalean.Defeq.lam_inv hT
  have hA' : E[Γ] ⊢ A' typ := by
    obtain ⟨_, h⟩ := hTeq.right
    exact (Metalean.Defeq.forallE_inv h).1
  have hxΔ := hctx.freshNext
  have hctx' := hctx.pushFVar (nm := x) hA hA' (tc.lctx.mkLocalDecl (pureFVar ps.next) x A bi)
  have hbody' := TrM.inst_fvar hxΔ hb
  obtain ⟨her, hdeps, hok', hx', hn'⟩ := ih _ (hQ hq) hbody' ⟨_, hb'⟩ hctx' hok hbody
  have hfv : FVarsIn (· ≠ pureFVar ps.next) b := by
    have h := (TrM.fvarsIn (TrM.lam (x := x) (bi := bi) hA hb)).2
    refine fvarsIn_mono (fun y hy hyx => ?_) h
    subst hyx
    simp [hxΔ] at hy
  have hcl : closedn 0 r₀ = true := by
    have := ErasesM.closed hbody' her.toM
    rwa [countP_none hctx'.nobv] at this
  exact ⟨.lam hA hA' (ErasesMR.abstract hG.prog hG.sub hxΔ hfv hcl her),
    .lambda (ErasesDepsMR.toBvar hdeps 0), hok', hx', Nat.le_trans (Nat.le_succ _) hn'⟩

/-- **The `mdata` step over `StateOKMX`** (`visitExprM_mdata_stepI` at the
corrected relation): metadata is transparent. Counterpart: none (Lean's `mdata`). -/
theorem exprSpecN_mdata (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hQ : ∀ {d e}, Q (.mdata d e) → Q e) {k : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls k e) {d : MData} {e : Lean.Expr}
    (hq : Q (.mdata d e)) : ExprSpecN E B view cfg decls (k + 1) (.mdata d e) := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨her, hdeps, hok', hx, hn⟩ := ih e (hQ hq) (trM_mdata_inv he) ht hctx hok hrun
  exact ⟨.mdata her, hdeps, hok', hx, hn⟩

end

end EraseProof.Machine.Iface4
