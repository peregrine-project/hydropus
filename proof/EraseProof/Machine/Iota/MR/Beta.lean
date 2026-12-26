import EraseProof.Machine.HeadEval
import EraseProof.Machine.Beta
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
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App

/-!
# Substitution of a source value into an erased term

`ErasesMR.instS` and `ErasesAltMR.instS`: if a typed body `b` erases to `b'` and a typed value `a`
erases to a closed term `a'`, then `b` with `a` substituted erases to `b'` with `a'` substituted;
the second theorem is the same for a `casesOn` alternative. The premise on `a` is its shape: if
`a` is a spine with a special head, it has the form that source values have (`ShapeM`).

Counterpart: MetaRocq's `erases_subst0` (`MR E/ESubstitution.v:612`), as used in the `eval_beta`
case of MetaRocq's `erases_correct` (`erasure/theories/ErasureCorrectness.v:62`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

section
open Metalean InstPre RelInst
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- The premises of the generalised substitution at depth `0`, for a λ-bound variable. -/
theorem inst_setupS {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesMR E B lps σ Γ Δ a a') (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) :
    E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A ∧
      MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ ∧
      ErasesMR E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' ∧
      HeadInv σ E a (Γ.snoc A) (Δ.pushLam none) 0 b := by
  have hord := henv.metaOrderOK
  obtain ⟨u, hAu⟩ := hA.regular
  have hΓA : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨u, hAu⟩
  have W : MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨a₀, ?_, ?_⟩, by omega⟩
        · rw [liftLooseBVars'_zero]; exact PreTr.ofTrM hta
        · simp only [Expr.subst, Subst.extend_last]; exact fun {_ _} => .refl
      | succ i =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        refine ⟨by omega, by omega, fun _ => ⟨u, by simpa using hu, ?_⟩⟩
        rw [Expr.wk_subst_extend, Expr.subst_id]
        exact fun {_ _} => .refl
    · intro x t ht
      simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨u, hu, ?_⟩
      rw [Expr.wk_subst_extend, Expr.subst_id]
      exact fun {_ _} => .refl
  have hς : E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A :=
    SubstEq.extend (by simpa using hA) (SubstWF.id hΓ)
  have Ea : ErasesMR E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' := by
    rw [liftLooseBVars'_zero]; exact ha
  have hfd : (Δ.pushLam none).findB 0 = some (.var (Fin.last n)) := by
    simp [MLCtx.pushLam, MLCtx.findB, MLDecl.denote]
  refine ⟨hς, W, Ea, fun hs => ?_⟩
  have hhb := HB.var_of_node hΓ hΓA hA (node_of_shapeM henv hsub (hval hs) hta)
  refine ⟨hΓA, ?_, _, hfd, hhb⟩
  exact PreTr.noHead hE hord (PreTr.ofTrM htb) (ρ := Ren.id) hfd hΓA
    (by rw [Expr.rename_id]; exact hhb) ⟨_, by rw [Expr.rename_id]; exact hbT⟩

/-- Substitution of a typed source value for the innermost bound variable of a typed body, under
locals without fix variables: the erasure of the instantiated body is the closed substitution of
the value's erasure into the body's erasure. Reference: MetaRocq's `erases_subst0`
(`MR E/ESubstitution.v:612`), with MetaRocq's `wf_ext`, `wf_local` and the typings of the body and the value as `henv`, `hsub`, `hE`, `hΓ` and the
typed translations. -/
theorem _root_.EraseProof.Machine.ErasesMR.instS {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {b' a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (hb : ErasesMR E B lps σ (Γ.snoc A) (Δ.pushLam none) b b')
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesMR E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesMR E B lps σ Γ Δ (b.instantiate1' a) (csubst a' 0 b') := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupS henv hE hΓ hsub hval htb hbT ha hta hA
  exact (ErasesMR.instG hE henv.metaOrderOK hty hcl).1 _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ) hΓ hς
    W Ea hi

/-- Substitution of a typed source value into a `casesOn` alternative erased under its field
binders, under locals without fix variables: the branch's body is substituted below the field
binders (the step of `iotaRed`; MetaRocq's `iota_red`, `MR E/EGlobalEnv.v:281`). Reference:
MetaRocq's `erases_subst0` (`MR E/ESubstitution.v:612`) on the branches of MetaRocq's
`erases_tCase` (`MR E/Extract.v:111`).
-/
theorem _root_.EraseProof.Machine.ErasesAltMR.instS {P : List ConstantInfo} {σ : EvalEnv} {n k : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' t : LBTerm}
    {ns : List BinderName} {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SpecialSpine σ a → ShapeM σ a)
    (hb : ErasesAltMR E B lps σ (Γ.snoc A) (Δ.pushLam none) k b (ns, t))
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesMR E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesAltMR E B lps σ Γ Δ k (b.instantiate1' a) (ns, csubst a' ns.length t) := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupS henv hE hΓ hsub hval htb hbT ha hta hA
  have := (ErasesMR.instG hE henv.metaOrderOK hty hcl).2 _ _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ)
    hΓ hς W Ea hi
  simpa using this

end

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}





end EraseProof.MachineMR
