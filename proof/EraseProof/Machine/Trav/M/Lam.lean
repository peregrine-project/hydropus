import EraseProof.Machine.Trav.M.Abstract

/-!
# The `lam` step of the `.machine` induction

`visitExprM_lam_step`: the λ step for the specification of the traversal of expressions, after the one of `Core/Steps.lean`: the
body is opened with a fresh variable, erased by the induction hypothesis, and closed again by
`abstract` (`ErasesM.abstract`); its dependencies by `ErasesDepsM.toBvar`. The fragment test `Q` passes to the opened body (`hQ`).

Counterpart: the `tLambda` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tLambda` (`MR E/Extract.v:93`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- Abstracting a free variable keeps the dependencies `ErasesDepsM`. -/
theorem ErasesDepsM.toBvar {t : LBTerm} {x : FVarId} (h : ErasesDepsM E B σ lenv t) :
    ∀ k, ErasesDepsM E B σ lenv (_root_.toBvar x k t) := by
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
  | const hc hl hd hb _ => intro; exact .const hc hl hd hb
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
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- **The `lam` step at `.machine`**, for a fragment test `Q` that passes to
the body opened with a free variable and whose terms have no free variable other than the
traversal's. -/
theorem visitExprM_lam_stepI (hG : CoreEnvM E B P decls view cfg)
    (hQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    {fuel : Nat} (ih : StepIHMI E B view cfg decls I X Q fuel) {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo} : ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.lam x A b bi) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases fuel with
  | zero => rw [visitLambda] at hrun; cases hrun
  | succ k =>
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
  have ⟨her, hdeps, hgr⟩ := ih.expr k (Nat.le_succ _) _ hctx' hsc
    (fun d us hd => hocc d us ((occursAt_inst_fvar b 0).1 hd)) (hQ hq) hok hI hfX hbody'
    ⟨_, hb'⟩ hbody
  have hfv : FVarsIn (· ≠ pureFVar ps.next) b := by
    have h := (TrM.fvarsIn (TrM.lam (x := x) (bi := bi) hA hb)).2
    refine fvarsIn_mono (fun y hy hyx => ?_) h
    subst hyx
    simp [hxΔ] at hy
  have hcl : closedn 0 r₀ = true := by
    have := ErasesM.closed hbody' her
    rwa [countP_none hctx'.nobv] at this
  exact ⟨.lam hA hA' (ErasesM.abstract hG.prog hG.sub hxΔ hfv hcl her),
    .lambda (ErasesDepsM.toBvar hdeps 0),
    ⟨hgr.inv, hgr.ext, Nat.le_trans (Nat.le_succ _) hgr.next, hgr.scope⟩⟩

theorem visitExprM_lam_step (hG : CoreEnvM E B P decls view cfg)
    (hQ : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    {fuel : Nat} (ih : StepIHM E B view cfg decls Q fuel) {x : Name} {A b : Lean.Expr}
    {bi : BinderInfo} : ExprSpecM E B view cfg decls Q (fuel + 1) (.lam x A b bi) :=
  (visitExprM_lam_stepI hG hQ ih.toI).toM

end

end EraseProof.Machine.Trav.M
