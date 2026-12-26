import EraseProof.Machine.Iface4.LamN
import EraseProof.Machine.Trav.M.Let

/-!
# Closing a `let`-bound variable in the relation `ErasesMR`

`ErasesMR.abstract_let`: if the body of a `let`, opened with a free variable `x`, erases to a closed
`tb`, then the body erases to `abstract x tb` under the locals where the binder is a bound variable. It
follows from `ErasesMR.absN` (`AbstractMR.lean`).

Counterpart: none in MetaRocq, which does not open binders; compare MetaRocq's rule `erases_tLetIn`
(`MR E/Extract.v:98`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem ErasesMR.abstract_let {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {x : FVarId} {b : Lean.Expr}
    {tb : LBTerm} {d : MLDecl ζ lps.length n} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (_hx : Δ.findF x = none) (hd : d.fixVal? = none) (hfv : FVarsIn (· ≠ x) b)
    (hcl : closedn 0 tb = true)
    (h : ErasesMR E B lps σ Γ ((some x, d) :: Δ) (b.instantiate1' (.fvar x)) tb) :
    ErasesMR E B lps σ Γ ((none, d) :: Δ) b (_root_.abstract x tb) := by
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
  have := ErasesMR.absN x (AbsFV.closed_types henv hsub) h 0 _ hrel
    (AbsFV.FixRel.close x hd Δ) hcl
  rwa [AbsFV.absFV_inst hfv] at this

end

end EraseProof.Machine

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The `letE` step over `StateOKMX`** (`visitExprM_letE_stepI` at the corrected
relation): for a fragment `Q` that passes to the value and to the opened body, and whose values
do not mention `Int.casesOn` (`MachineFreeM`, the frame lemma's premise), from the specification at
fuel `k` of the terms of `Q`, the specification at `k + 2` of a `let`. Counterpart: the `tLetIn`
case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecN_letE (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    {k : Nat} (ih : ∀ e, Q e → ExprSpecN E B view cfg decls k e) {x : Name} {T v b : Lean.Expr}
    {nd : Bool} (hq : Q (.letE x T v b nd)) :
    ExprSpecN E B view cfg decls (k + 2) (.letE x T v b nd) := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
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
  obtain ⟨herv, hdepsv, hokv, hxv, hnv⟩ := ih v hqv hv ⟨_, hvT⟩
    ((hctx.setLctx (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono (Nat.le_succ _)) hok hval'
  have hctx' := (hctx.pushLet (nm := x) hT hv hvT
    (tc.lctx.mkLetDecl (pureFVar ps.next) x T v nd)).mono hnv
  have hbody' : TrM E B lps Γ ((some (pureFVar ps.next), .vlet v') :: Δ)
      (b.instantiate1' (.fvar (pureFVar ps.next))) b' :=
    TrM.instN_fvar hb (InstFV.zeroLet hxΔ _)
  obtain ⟨herb, hdepsb, hokb, hxb, hnb⟩ := ih _ (hQb hq) hbody' ⟨_, hbR⟩ hctx' hokv hbody
  have hcl : closedn 0 tb = true := by
    have := ErasesM.closed hbody' herb.toM
    rwa [countP_none hctx'.nobv] at this
  have hfb : FVarsIn (· ≠ pureFVar ps.next) b := hfx (by simpa [MLCtx.findF] using hfv.2.2)
  exact ⟨.letE hv ⟨_, hvT⟩ herv (ErasesMR.abstract_let hG.prog hG.sub hxΔ rfl hfb hcl herb),
    .letIn (ErasesDepsMR.ext hxb hdepsv) (ErasesDepsMR.toBvar hdepsb 0), hokb, LenvExt.trans hxv hxb,
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnv hnb)⟩

end

end EraseProof.Machine.Iface4
