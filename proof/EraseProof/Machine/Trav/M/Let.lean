import EraseProof.Machine.Trav.M.Lam
import EraseProof.Machine.Trav.FrameM
import EraseProof.Machine.Trav.M.State

/-!
# The `letE` step of the `.machine` induction

`visitExprM_letE_step`: the `let` step for the specification of the traversal of expressions, after the one of `Core/Steps.lean`.
The value is visited under the `let`'s own local, which it does not mention; the frame lemma at
`.machine` (whose premises `FrameM.DeclsOK` admit closures whose read
expressions mention `Nat.succ`) transfers the run to the caller's locals. The body is opened with
the `let`'s free variable, erased by the induction hypothesis, and closed again by `abstract`
(`ErasesM.abstract_let`).

Counterpart: the `tLetIn` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tLetIn` (`MR E/Extract.v:96`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- Closing a `let` at `.machine`. -/
theorem ErasesM.abstract_let {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {x : FVarId} {b : Lean.Expr}
    {tb : LBTerm} {d : MLDecl ζ lps.length n} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (_hx : Δ.findF x = none) (hd : d.fixVal? = none) (hfv : FVarsIn (· ≠ x) b)
    (hcl : closedn 0 tb = true)
    (h : ErasesM E B lps σ Γ ((some x, d) :: Δ) (b.instantiate1' (.fvar x)) tb) :
    ErasesM E B lps σ Γ ((none, d) :: Δ) b (_root_.abstract x tb) := by
  have hrel : AbsFV.Rel x 0 ((some x, d) :: Δ) ((none, d) :: Δ) := by
    have hxx : (x == x) = true := (fvarId_beq_iff x x).mpr rfl
    constructor
    · intro i t ht
      simpa [MLCtx.findB] using ht
    · intro y t ht
      simp only [MLCtx.findF] at ht
      by_cases hy : (y == x) = true
      · have hxy : (x == y) = true :=
          (fvarId_beq_iff x y).mpr ((fvarId_beq_iff y x).mp hy).symm
        simp only [hxy, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        simp [hy, MLCtx.findB]
      · have hxy : (x == y) = false := by
          rcases Bool.eq_false_or_eq_true (x == y) with h' | h'
          · exact absurd ((fvarId_beq_iff y x).mpr ((fvarId_beq_iff x y).mp h').symm) hy
          · exact h'
        simp only [hxy, Bool.false_eq_true, ↓reduceIte] at ht
        simp only [hy, Bool.false_eq_true, ↓reduceIte, MLCtx.findF]
        exact ht
  have := ErasesM.absN x (AbsFV.closed_types henv hsub) h 0 _ hrel
    (AbsFV.FixRel.close x hd Δ) hcl
  rwa [AbsFV.absFV_inst hfv] at this

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- **The `letE` step at `.machine`**, for a fragment test `Q` that passes
to the value and to the body opened with a free variable, and whose values do not mention
`Int.casesOn` (`MachineFreeM`), under the frame lemma's premises on the closure
(`FrameM.DeclsOK`). -/
theorem visitExprM_letE_stepI (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    {fuel : Nat} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : StepIHMI E B view cfg decls I X Q fuel) {x : Name} {T v b : Lean.Expr}
    {nd : Bool} : ExprSpecMI E B view cfg decls I X Q (fuel + 1) (.letE x T v b nd) := by
  intro lps n Γ Δ S t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact visitExprM_box hG hctx hok he ht hor
  cases fuel with
  | zero => rw [visitLet] at hrun; cases hrun
  | succ k =>
  rw [visitLet] at hrun
  simp only [letMonocular, withLocalDef] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨tv, st₁⟩, ps₁⟩, hval, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨tb, st₂⟩, ps₂⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLetIn_run (l := ⟨pureFVar ps.next, x, T, some v⟩) rfl rfl] at hrun
  cases hrun
  have hfv := TrM.fvarsIn he
  obtain ⟨T', v', b', rfl, hT, hv, hb⟩ := trM_letE_inv he
  obtain ⟨U, hU⟩ := ht
  obtain ⟨R, -, hvT, hbR, -⟩ := Metalean.Defeq.letE_inv hU
  rw [Metalean.Expr.inst_wk] at hbR
  have hxΔ := hctx.freshNext
  have hfx : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
      FVarsIn (· ≠ pureFVar ps.next) e :=
    fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
  have hne : ∀ y, y ≠ pureFVar ps.next → (pureFVar ps.next == y) = false := fun y hy =>
    Bool.eq_false_iff.mpr fun h => hy ((fvarId_beq_iff _ _).mp h).symm
  obtain ⟨hqv, hmfv⟩ := hQv hq
  -- the value, under the `let`'s own local, is visited as under the caller's locals
  have hval' : (visitExpr (m := PureM) k v).runPure st
      { tc with lctx := tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd } ⟨decls, view⟩
        ⟨ps.next + 1⟩ = .ok ((tv, st₁), ps₁) := by
    rw [← hval]
    refine (((FrameM.trav hD k).expr ⟨hfx hfv.2.1, hmfv⟩ st ⟨ps.next + 1⟩
      { tc with lctx := tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd }
      (⟨pureFVar ps.next, x, T, some v⟩ :: tc.locals) tc.locals hctx.config ?_ ?_).1).symm
    · intro y hy l hl
      simp only [Pure.findLocal, List.find?_cons, hne y hy] at hl
      obtain ⟨A, a, hA, -, -, hav⟩ := hctx.locals l (List.mem_of_find?_eq_some hl)
      exact ⟨hfx (TrM.fvarsIn hA), fun w hw => hfx (TrM.fvarsIn (hav w hw))⟩
    · intro y hy
      simp [Pure.findLocal, hne y hy]
  have ⟨herv, hdepsv, hgrv⟩ := ih.expr k (Nat.le_succ _) v
    ((hctx.setLctx (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono (Nat.le_succ _))
    hsc (fun d us hd => hocc d us (.inl hd)) hqv hok hI hfX hv ⟨_, hvT⟩ hval'
  have hctx' := (hctx.pushLet (nm := x) hT hv hvT
    (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono hgrv.next
  have hbody' : TrM E B lps Γ ((some (pureFVar ps.next), .vlet v') :: Δ)
      (b.instantiate1' (.fvar (pureFVar ps.next))) b' :=
    TrM.instN_fvar hb (InstFV.zeroLet hxΔ _)
  have ⟨herb, hdepsb, hgrb⟩ := ih.expr k (Nat.le_succ _) _ hctx' hsc
    (fun d us hd => hocc d us (.inr ((occursAt_inst_fvar b 0).1 hd))) (hQb hq)
    hgrv.inv (hK.grows hok hgrv hI) hfX hbody' ⟨_, hbR⟩ hbody
  have hcl : closedn 0 tb = true := by
    have := ErasesM.closed hbody' herb
    rwa [countP_none hctx'.nobv] at this
  have hfb : FVarsIn (· ≠ pureFVar ps.next) b := hfx (by simpa [MLCtx.findF] using hfv.2.2)
  exact ⟨.letE hv ⟨_, hvT⟩ herv (ErasesM.abstract_let hG.prog hG.sub hxΔ rfl hfb hcl herb),
    .letIn (ErasesDepsM.ext hgrb.ext hdepsv) (ErasesDepsM.toBvar hdepsb 0),
    GrowsM.trans ⟨hgrv.inv, hgrv.ext, Nat.le_trans (Nat.le_succ _) hgrv.next, hgrv.scope⟩ hgrb⟩

theorem visitExprM_letE_step (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    {fuel : Nat} (ih : StepIHM E B view cfg decls Q fuel) {x : Name} {T v b : Lean.Expr}
    {nd : Bool} : ExprSpecM E B view cfg decls Q (fuel + 1) (.letE x T v b nd) :=
  (visitExprM_letE_stepI hG hD hQv hQb keepI_true ih.toI).toM

end

end EraseProof.Machine.Trav.M
