import Middle.Feat.Clo.Card
import LcnfProof.Init.FunAppN
import LcnfProof.Init.CloData

/-!
# Partial application of a function-typed variable (attempt)

`fchkR` applies a function-typed variable `f` only at its full type (`ftyEq` against
`data ⇒ … ⇒ data` with as many arguments as the code passes), so `let r := f y` with `f` of type
`data ⇒ data ⇒ data` is outside `CloGrammar` and rejected. The case it needs is `fsem_letF` with
the value of `let r := f y₁ … yⱼ` related at the remaining type `b`.

`vsemF_pap`: that value, from `LRel.appN` at the result type `b` (any `FTy`), under one premise
`hk`: every kernel value of the partial application `f y₁ … yⱼ` satisfies `KVal` at `b` (at a
function type `b`: it is a λ). `hk` is the missing lemma: `FRel`
records of a variable of `Φ` only that its kernel term is a λ (`KVal` at `arr`), not that it has
`j + 1` leading binders, so the value of its application to `j` arguments is not known to be a λ.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.Feat.Clo

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunAppN LcnfProof.Init.CloData

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- **The value of a partial application of a function-typed variable**, related at the remaining
type `b`, given that its kernel values are `KVal` at `b` (`hk`, the missing lemma). -/
theorem vsemF_pap {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f y : FVarId} {ys : List FVarId}
    {b : FTy} {lam : Lean.Expr}
    (hval : val = .fvar f ((List.cons y ys).map Arg.fvar).toArray) (hnd : (dom Φ).Nodup)
    (hm : (f, FTy.arrs ((List.cons y ys).map fun _ => FTy.data none) b, lam) ∈ Φ)
    (hy : ∀ z ∈ List.cons y ys, z ∉ dom Φ)
    (hk : ∀ θ va, SrcEval σ C (substF (phiSubst Φ ++ θ) 0
      (mkAppN (.fvar f) ((List.cons y ys).map Lean.Expr.fvar).toArray)) va → KVal σ C b va) :
    VSemF σ C P H Φ N R b val (mkAppN (.fvar f) ((List.cons y ys).map Lean.Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  have hkv' := hk θ va hev
  obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ f _ lam hm
  have hlam : IsLam lam := hkv.isLam (by intro c fs h; simp [FTy.arrs] at h)
  have hf : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lam := substF_fvar_some (sfind_phi_fun hnd hm)
  rw [substF_mkAppN, hf, mkAppN_eq_foldl, List.map_map] at hev
  obtain ⟨n0, T0, b0, bi0, rfl⟩ := hlam
  obtain ⟨hsp, hargs⟩ := spineEval_of_eval (fun g h => srcEval_lam_inv h)
    (fun c us h => by cases h) _ va hev
  have hb : ∀ z ∈ List.cons y ys, ∃ b, sfind θ z = some b := by
    intro z hz
    obtain ⟨a', ha'⟩ := hargs _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    change SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (.fvar z)) a' at ha'
    cases hs : sfind θ z with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rw [substF_fvar_none (by rw [sfind_phi_data (hy z hz)]; exact hs)] at ha'
      exact (srcEval_fvar_inv ha').elim
  obtain ⟨ws, hmw, hl⟩ := argRel (P := P) (Φ := Φ) hsr (List.cons y ys) hy hb
  obtain ⟨n, r, hap, hvr⟩ := LRel.appN hlr hl hsp
  refine ⟨n + 1, r, ?_, hkv', hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

end Middle.Feat.Clo
