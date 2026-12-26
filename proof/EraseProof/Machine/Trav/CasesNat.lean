import EraseProof.Machine.Trav.Steps
import EraseProof.Core.StepsCasesCase

/-!
# The `casesNat` branch of `visitCasesOn`

Under `nat := .machine`, `visitCasesOn` on `Nat` (`LeanToLambdaBox/Erasure.lean`, the `Nat`
branch) erases the zero alternative, registers `Bool`, opens a local `n : Nat` and erases the
successor alternative applied to `Nat.sub n 1` and the condition `Nat.beq n 0` under it, and returns
`let n := d in case Bool (Nat.beq n 0) [s (Nat.sub n 1), z]`. `visitCasesOn_nat_run` decomposes a
successful run of the branch (both alternatives present, no catch-all, the shape `visitCases`
passes for `Nat.casesOn mot d z s`) into these runs.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); the
`.machine` encoding of `Nat.casesOn` has none in MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Trav

open Steps TravFrame

variable {pc : PureCtx}

/-- The local `n` of the `.machine` erasure of `Nat.casesOn`, opened as the next fresh variable. -/
def natLocalCtx (tc : TravCtx) (x : FVarId) : TravCtx :=
  { tc with lctx := tc.lctx.mkLocalDecl x `n (.const ``Nat List.nil) .default,
            locals := ⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals }

/-- **The run of the `Nat` branch of `visitCasesOn`** at `nat := .machine`, decomposed. -/
theorem visitCasesOn_nat_run {f : Nat} {iv : InductiveVal}
    {ctorAlts : AssocMap Name (Nat × Lean.Expr)} {idxVals : AssocMap Name (List (Option Lean.Expr))}
    {d : LBTerm} {st : ErasureState} {tc : TravCtx} {ps : PureState} {r : LBTerm}
    {st' : ErasureState} {ps' : PureState} {k₀ k₁ : Nat} {zarm sarm : Lean.Expr}
    (hm : tc.config.nat = .machine) (hn : iv.name = ``Nat)
    (hz : ctorAlts[``Nat.zero]? = some (k₀, zarm)) (hs : ctorAlts[``Nat.succ]? = some (k₁, sarm))
    (hrun : (visitCasesOn (m := PureM) (f + 1) iv ctorAlts idxVals none d).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    ∃ (z' : LBTerm) (st₁ : ErasureState) (ps₁ : PureState) (bool : ConstantInfo) (bid : InductiveId)
      (masks : InductiveArgMasks) (st₂ : ErasureState) (g' : LBTerm) (st₃ : ErasureState)
      (ps₃ : PureState) (c' : LBTerm),
      (visitExpr (m := PureM) f zarm).runPure st tc pc ps = .ok ((z', st₁), ps₁) ∧
      findConst pc.decls ``Bool = some bool ∧
      (register_inductive (m := PureM) bool.inductiveVal!).runPure st₁ tc pc ps₁ =
        .ok (((bid, masks), st₂), ps₁) ∧
      (visitExpr (m := PureM) f (sarm.app (mkAppN (.const ``Nat.sub List.nil)
          (List.toArray [.fvar (pureFVar ps₁.next), .lit (.natVal 1)])))).runPure st₂
          (natLocalCtx tc (pureFVar ps₁.next)) pc ⟨ps₁.next + 1⟩ = .ok ((g', st₃), ps₃) ∧
      (visitExpr (m := PureM) f (mkAppN (.const ``Nat.beq List.nil)
          (List.toArray [.fvar (pureFVar ps₁.next), .lit (.natVal 0)]))).runPure st₃
          (natLocalCtx tc (pureFVar ps₁.next)) pc ps₃ = .ok ((c', st'), ps') ∧
      r = .letIn (binderNameOf `n) d (_root_.abstract (pureFVar ps₁.next)
        (.case (bid, 0) c' (List.cons (List.nil, g') (List.cons (List.nil, z') List.nil)))) := by
  rw [Erasure.visitCasesOn.eq_def] at hrun
  dsimp only at hrun
  rw [runPure_bind, StepsCases.runPure_pure, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_read_bind, hn, hm] at hrun
  simp only [hz, hs] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨z', st₁⟩, ps₁⟩, hzr, h1⟩ := OracleWhnf.ok_of_bind hrun
  clear hrun
  dsimp only at h1
  rw [runPure_bind] at h1
  obtain ⟨⟨⟨ci, st₁'⟩, ps₁'⟩, hci, h2⟩ := OracleWhnf.ok_of_bind h1
  clear h1
  obtain ⟨hfc, h1a, h1b⟩ := getConst_run hci
  subst h1a h1b
  dsimp only at h2
  rw [runPure_bind] at h2
  obtain ⟨⟨⟨⟨bid, masks⟩, st₂⟩, ps₂⟩, hreg, h3⟩ := OracleWhnf.ok_of_bind h2
  clear h2
  have hps₂ := KeepsPS.register_inductive _ _ _ _ _ _ _ hreg
  subst hps₂
  dsimp only at h3
  simp only [withLocalDecl] at h3
  rw [runPure_bind, fresh_run, ok_bind'] at h3
  dsimp only at h3
  rw [runPure_withReader, runPure_bind] at h3
  obtain ⟨⟨⟨g', st₃⟩, ps₃⟩, hgr, h4⟩ := OracleWhnf.ok_of_bind h3
  clear h3
  dsimp only at h4
  rw [runPure_bind] at h4
  obtain ⟨⟨⟨c', st₄⟩, ps₄⟩, hcr, h5⟩ := OracleWhnf.ok_of_bind h4
  clear h4
  dsimp only at h5
  rw [runPure_bind, StepsCasesCase.mkAlt_run (xs := List.nil) (ns := List.nil) rfl, ok_bind'] at h5
  dsimp only at h5
  rw [runPure_bind, StepsCasesCase.mkAlt_run (xs := List.nil) (ns := List.nil) rfl, ok_bind'] at h5
  dsimp only at h5
  rw [mkLetIn_run (l := ⟨pureFVar ps₂.next, `n, .const ``Nat List.nil, none⟩) rfl rfl] at h5
  cases h5
  exact ⟨z', _, _, ci, bid, masks, st₂, g', st₃, ps₃, c', hzr, hfc, hreg, hgr, hcr, rfl⟩

/-- **The `casesNat` rule for the run's result**: when the alternatives' visits return `z'` and
`s'' (Nat.sub n 1)`, the condition's visit returns `Nat.beq n 0`, and the inductive id is λ□'s
`Bool` (`boolInd`), the result of `visitCasesOn_nat_run` is `casesNatT` of the erasures, so an
erasure of the `Nat.casesOn` spine by `ErasesM.casesNat` (the alternatives' erasures closed and
without the local `n`). -/
theorem step_casesNat {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {iv : InductiveVal} {mot de z s : Lean.Expr} {d z' s'' : LBTerm}
    {x : FVarId} (hco : σ.casesOn? c = some iv) (hn : iv.name = ``Nat)
    (hd : ErasesM E B lps σ Γ Δ de d) (hz : ErasesM E B lps σ Γ Δ z z')
    (hs : ErasesM E B lps σ Γ Δ s s'') (hzc : closedn 0 z' = true) (hsc : closedn 0 s'' = true)
    (hzx : hasFVar x z' = false) (hsx : hasFVar x s'' = false) :
    ErasesM E B lps σ Γ Δ (mkAppN (.const c us) (List.toArray [mot, de, z, s]))
      (.letIn (binderNameOf `n) d (_root_.abstract x (.case (boolInd, 0)
        (app2K ``Nat.beq (.fvar x) (primN 0))
        (List.cons (List.nil, .app s'' (app2K ``Nat.sub (.fvar x) (primN 1)))
          (List.cons (List.nil, z') List.nil))))) := by
  have h := ErasesM.casesNat (nn := binderNameOf `n) (mot := mot) (extra := List.nil)
    (extra' := List.nil) (us := us) hco hn hd hz hs rfl (fun _ _ _ h => by cases h)
  rw [TargetLift.lbLift_closedn 1 _ 0 hzc, TargetLift.lbLift_closedn 1 _ 0 hsc] at h
  have hx : (x == x) = true := beq_self_eq_true x
  simp only [mkApps, casesNatT] at h
  simp only [_root_.abstract, toBvar, toBvarAlts, app2K, primN, hx, ↓reduceIte, List.length_nil,
    Nat.add_zero, TargetLift.toBvar_noFVar x _ _ hzx, TargetLift.toBvar_noFVar x _ _ hsx]
  exact h

end EraseProof.Machine.Trav
