import EraseProof.Machine.Value
import EraseProof.Machine.Zeta
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed

/-!
# Substitution of an evaluated value for a `let`-bound local

`inst_letM`: if the body of a `let` erases to `b'` and the value of the bound term erases to `val'`,
then `b'` with `val'` substituted is an erasure of the source body with the value substituted. A
value that is a special spine must have the shape of a constructor or `Quot.mk` value (`ShapeM`).

Reference: the `eval_zeta` case of MetaRocq's `erases_correct`
(`erasure/theories/ErasureCorrectness.v:110`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}


/-- Substituting an evaluated source value for a `let`-bound local whose denotation is
definitionally equal to the value's translation. -/
theorem inst_letM (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {val b : Lean.Expr} {b' val' : LBTerm} {v₀ tv b₀ T₀ U : Metalean.Expr ζ lps.length 0}
    (hval : SpecialSpine σ val → ShapeM σ val)
    (hb : ErasesMR E B lps σ .nil ([(none, .vlet v₀)] : MLCtx ζ lps.length 0) b b')
    (htb : TrM E B lps .nil ([(none, .vlet tv)] : MLCtx ζ lps.length 0) b b₀) (hbU : E[.nil] ⊢ b₀ : U)
    (hv₀ : E[.nil] ⊢ v₀ ≡ tv : T₀) (htv : TrM E B lps .nil List.nil val tv)
    (hv : ErasesMR E B lps σ .nil List.nil val val') :
    ErasesMR E B lps σ .nil List.nil (b.instantiate1' val) (csubst val' 0 b') := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  have hcg : InstPre.Cg E (v₀.subst Metalean.Subst.id) tv := by
    rw [Metalean.Expr.subst_id]
    intro Γ₁ Γ₂
    cases Γ₁
    exact .leaf hv₀
  have W : InstPre.MLCtx.InstA E B lps val 0 Metalean.Subst.id ([(none, .vlet v₀)] : MLCtx ζ lps.length 0) List.nil := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨tv, ?_, hcg⟩, by omega⟩
        rw [liftLooseBVars'_zero]; exact InstPre.PreTr.ofTrM htv
      | succ i => simp [MLCtx.findB] at ht
    · intro x t ht
      simp [MLCtx.findF] at ht
  have Ea : ErasesMR E B lps σ .nil List.nil (val.liftLooseBVars' 0 0) val' := by
    rw [liftLooseBVars'_zero]; exact hv
  refine (ErasesMR.instG hE hord hty (closed0M htv hv)).1 _ _ _ _ _ hb _ _ _ 0 _
    (fun _ => rfl) hok
    (Metalean.SubstWF.id hok) W Ea fun hs => ?_
  have hn := node_of_shapeM henv hsub (hval hs) htv
  have hhb : RelInst.HB E .nil v₀ := RelInst.HB.of_defeq_node hv₀ hn
  have hhb' : RelInst.HB E .nil tv := RelInst.HB.of_node hn
  refine ⟨hok, ?_, _, by simp [MLCtx.findB, MLDecl.denote], hhb⟩
  exact RelInst.PreTr.noHead hE hord (InstPre.PreTr.ofTrM htb) (ρ := Metalean.Ren.id)
    rfl hok (by rw [Metalean.Expr.rename_id]; exact hhb')
    ⟨_, by rw [Metalean.Expr.rename_id]; exact hbU⟩


end EraseProof.MachineMR
