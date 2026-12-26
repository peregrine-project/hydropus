import EraseProof.Machine.HeadBetaA
import EraseProof.Machine.SimMACases3
import EraseProof.Simulation.Iota
import EraseProof.Machine.DriveMA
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
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2
import EraseProof.Machine.Iota.MR.SimMACases3
import EraseProof.Machine.Iota.MR.SimMACases4
import EraseProof.Machine.Iota.MR.SimMACases5
import EraseProof.Machine.Iota.MR.SimMACases6
import EraseProof.Machine.Iota.MR.SimMAEta

/-!
# The ι step on an erased alternative

`driveMA`: let `alt` be an alternative of a `casesOn`, erased under its field binders
(`ErasesAltMR`), and let the fields satisfy `FieldOKMA` (they have the shape of a value, evaluate
to themselves only, and have closed erasures). Then `alt` applied to the fields head-β reduces to a
term whose erasure is the λ□ ι-reduct, the erased branch with the fields' erasures substituted.
`ErasesAltMR.zero_inv` and `ErasesAltMR.succ_inv` invert the erasure of an alternative under zero
and `k + 1` binders; `erasesAltM_length` counts the binders of the branch.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open EraseProof.SimIota

namespace EraseProof.MachineMR
open EraseProof.Machine

section
open Metalean InstPre RelInst
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- An alternative erased under no field binder is an erasure of the alternative. Reference: the
branches of MetaRocq's `erases_tCase` (`MR E/Extract.v:111`). -/
theorem _root_.EraseProof.Machine.ErasesAltMR.zero_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {ns : List BinderName} {t : LBTerm}
    (h : ErasesAltMR E B lps σ Γ Δ 0 e (ns, t)) : ns = List.nil ∧ ErasesMR E B lps σ Γ Δ e t := by
  generalize hk : 0 = k at h
  generalize hbr : (ns, t) = br at h
  cases h with
  | done h => cases hbr; exact ⟨rfl, h⟩
  | lam | intro => cases hk

/-- An alternative erased under `k + 1` field binders is a λ whose body is erased under the
remaining `k` (`ErasesAltMR.lam`), or a typed term applied to a new bound variable, erased under the
remaining `k` (`ErasesAltMR.intro`, the η-introduction of `lambdaOrIntroToArity`,
`LeanToLambdaBox/Erasure.lean:592`). The step of MetaRocq's `iota_red` (`MR E/EGlobalEnv.v:281`) on
the first field is `ErasesAltMR.instS` on the body, or β on the η-introduced application. Reference:
the branches of MetaRocq's `erases_tCase` (`MR E/Extract.v:111`). -/
theorem _root_.EraseProof.Machine.ErasesAltMR.succ_inv {n k : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {ns : List BinderName} {t : LBTerm}
    (h : ErasesAltMR E B lps σ Γ Δ (k + 1) e (ns, t)) :
    (∃ x A b bi A' ns', e = .lam x A b bi ∧ ns = binderNameOf x :: ns' ∧
      TrM E B lps Γ Δ A A' ∧ E[Γ] ⊢ A' typ ∧
      ErasesAltMR E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns', t)) ∨
    (∃ e' A' B'' nm ns', ns = nm :: ns' ∧ TrM E B lps Γ Δ e e' ∧
      E[Γ] ⊢ e' : .forallE A' B'' ∧
      ErasesAltMR E B lps σ (Γ.snoc A') (Δ.pushLam none) k
        (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (ns', t)) := by
  generalize hk : k + 1 = k' at h
  generalize hbr : (ns, t) = br at h
  cases h with
  | done => cases hk
  | lam hA hAt hb =>
    cases hk; cases hbr
    exact .inl ⟨_, _, _, _, _, _, rfl, rfl, hA, hAt, hb⟩
  | intro he het hb =>
    cases hk; cases hbr
    exact .inr ⟨_, _, _, _, _, rfl, he, het, hb⟩

/-- An alternative erased under `k` field binders has `k` binder names. -/
theorem erasesAltM_length : ∀ {k n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {ns : List BinderName} {t : LBTerm},
    ErasesAltMR E B lps σ Γ Δ k e (ns, t) → ns.length = k
  | 0, _, _, _, _, _, _, h => by rw [(ErasesAltMR.zero_inv h).1]; rfl
  | k + 1, _, _, _, _, _, _, h => by
    rcases ErasesAltMR.succ_inv h with ⟨_, _, _, _, _, ns', _, rfl, _, _, h'⟩ |
      ⟨_, _, _, _, ns', rfl, _, _, h'⟩
    · simp [erasesAltM_length h']
    · simp [erasesAltM_length h']

/-- A field of a constructor value for the ι driver over `SrcEvalMA`: the shape of a value
(`valueSpecialA`), evaluating to itself only, with a closed erasure. -/
def FieldOKMA (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (C : Lean.Expr → Lean.Expr → Prop) (f : Lean.Expr) (f' : LBTerm) : Prop :=
  (SpecialSpine σ f → ShapeM σ f) ∧ FixedMA σ C f ∧ ErasesMR E B lps σ .nil List.nil f f' ∧
    closedn 0 f' = true

/-- The ι step on the alternative, field by field: substituting the fields' erasures into the
erased branch (`ErasesAltMR.instS`) erases a head-β-reduct of the alternative applied to the fields,
which has a typed translation. Reference: MetaRocq's `iota_red` (`MR E/EGlobalEnv.v:281`) with
MetaRocq's `erases_subst0` (`MR E/ESubstitution.v:612`). -/
theorem driveMA (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) :
    ∀ {fs : List Lean.Expr} {fs' : List LBTerm}, List.Forall₂ (FieldOKMA E B lps σ C) fs fs' →
    ∀ {alt : Lean.Expr} {ns : List BinderName} {t : LBTerm} {alt₀ : Metalean.Expr ζ lps.length 0}
      {fs₀ : List (Metalean.Expr ζ lps.length 0)},
      ErasesAltMR E B lps σ .nil List.nil fs.length alt (ns, t) → TrM E B lps .nil List.nil alt alt₀ →
      List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀ → (∃ T, E[.nil] ⊢ alt₀.appList fs₀ : T) →
      ∃ X tX, HeadBetaA σ C (mkAppN alt fs.toArray) X ∧
        ErasesMR E B lps σ .nil List.nil X (substl fs'.reverse t) ∧ TrM E B lps .nil List.nil X tX ∧
        ∃ T, E[.nil] ⊢ tX : T := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  intro fs fs' hfs
  induction hfs with
  | nil =>
    intro alt ns t alt₀ fs₀ halt hta hfs₀ hT
    cases hfs₀
    obtain ⟨rfl, h⟩ := ErasesAltMR.zero_inv halt
    exact ⟨alt, alt₀, .refl, by simpa [substl] using h, hta, by simpa using hT⟩
  | @cons f f' fs fs' hf hrest ih =>
    intro alt ns t alt₀ fs₀ halt hta hfs₀ hT
    obtain ⟨T, hT⟩ := hT
    cases hfs₀ with
    | @cons _ f₀ _ rest₀ hf₀ hrest₀ =>
    obtain ⟨hval, hfix, herf, hcl⟩ := hf
    have hfixs : ∀ a ∈ fs, FixedMA σ C a := forall₂_left (fun _ _ h => h.2.1) hrest
    have hcls : ∀ g ∈ fs', closedn 0 g = true := forall₂_right (fun _ _ h => h.2.2.2) hrest
    have hlen : fs.length = fs'.length := hrest.length_eq
    have hsubstl := substl_cons_closed (t := t) hcl hcls
    rw [Metalean.Expr.appList_cons] at hT
    obtain ⟨⟨G, hG⟩, -⟩ := InstPre.appList_inv hT
    obtain ⟨X₁, Y₁, halt₀T, hf₀T, -⟩ := hG.app_inv
    rcases ErasesAltMR.succ_inv halt with ⟨x, A, b, bi, A', ns', rfl, rfl, hA', hA't, hb⟩ |
      ⟨e', A'', B'', nm, ns', rfl, he', he'T, hb⟩
    · -- a λ peeled: β
      obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv hta
      obtain ⟨T₀, -, hb₀T, hπ⟩ := halt₀T.lam_inv
      have hf₀A₀ : E[.nil] ⊢ f₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hf₀T
      obtain ⟨u, hA₀u⟩ := hf₀A₀.regular
      obtain ⟨l, hl⟩ := hA't
      have hAA : E[.nil] ⊢ A₀ ≡ A' : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl
      have hb₀T' := Defeq.snocConv hAA hb₀T
      have hokA : E[Metalean.Ctx.nil.snoc A'] ⊢ ok := .snoc hok ⟨l, hl⟩
      have htb' := PreTr.recover hord (PreTr.ofTrM hb₀) (Thin.id _) hokA
        ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T'⟩
      have hinst := ErasesAltMR.instS henv hE hok hsub hval hb htb' hb₀T' herf hf₀
        (Defeq.defeqDF hAA hf₀A₀) hcl fun _ => rfl
      obtain ⟨tb', htb'', hdb'⟩ := TrM.inst hE hok hord hb₀ hf₀ hf₀A₀ hb₀T
      have hβ := WHRed.beta_defeq hE hok hG
      obtain ⟨T', hT'⟩ := SatTyped.appList_defeq hE hok rest₀ (SrcDefeq.dtrans hE hdb' hβ.symm) hT
      rw [erasesAltM_length hb] at hinst
      obtain ⟨X, tX, hXb, hXe, hXt, hXT⟩ := ih hinst htb'' hrest₀ ⟨T', hT'⟩
      refine ⟨X, tX, ?_, ?_, hXt, hXT⟩
      · rw [mkAppN_cons]
        exact .step (HStepA.spine (.beta hfix) hfixs) hXb
      · rw [hsubstl, ← hlen]; exact hXe
    · -- η-introduced: the alternative applied to the field
      have hdef := SimCases.trM_defeq hE hta he' halt₀T he'T
      have hTy : E[.nil] ⊢ .forallE A'' B'' ≡ .forallE X₁ Y₁ typ :=
        Defeq.uniqTy hE hok he'T hdef.right
      have hf₀A'' : E[.nil] ⊢ f₀ : A'' := (TypeEq.forallE_inj hE hok hTy.symm).1.conv hf₀T
      obtain ⟨u, hA''u⟩ := hf₀A''.regular
      have hokA : E[Metalean.Ctx.nil.snoc A''] ⊢ ok := .snoc hok ⟨u, hA''u⟩
      have hrn : E[Metalean.Ctx.nil.snoc A''] ⊢ e'.rename Fin.castSucc :
          (Metalean.Expr.forallE A'' B'').rename Fin.castSucc := by
        have := he'T.substitution (substWF_ofThin hokA (thin_snoc .nil A''))
        simpa only [Metalean.Expr.subst_vars] using this
      have htrn := TrM.rename hord hokA (MLCtx.Subs.bv List.nil) he' hrn
      have hvar : TrM E B lps (Metalean.Ctx.nil.snoc A'') (MLCtx.pushLam List.nil none) (.bvar 0)
          (.var (Fin.last 0)) := .bvar (by simp [MLCtx.pushLam, MLCtx.findB, MLDecl.denote])
      have hvarT : E[Metalean.Ctx.nil.snoc A''] ⊢ .var (Fin.last 0) : A''.rename Fin.castSucc := by
        have := hokA.varLast
        rwa [show A''.wk = A''.rename Fin.castSucc by
          rw [← Metalean.Expr.subst_wk, ← Metalean.Expr.subst_vars]; rfl] at this
      simp only [Metalean.Expr.rename] at hrn
      obtain ⟨_, hr⟩ := hrn.regular
      obtain ⟨l₁, l₂, hA, hB, -⟩ := hr.forallE_ty_inv
      have happ := Defeq.appDF hA hB hrn hvarT (hB.inst_congr hvarT)
      obtain ⟨b₀, hb₀, hred⟩ := TrM.apps htrn (List.Forall₂.cons hvar .nil)
      have hb₀T := (WHRedS.defeq hE hokA hred (by simpa using happ)).right
      rw [mkAppN_single] at hb₀
      have hinst := ErasesAltMR.instS henv hE hok hsub hval hb hb₀ hb₀T herf hf₀ hf₀A'' hcl
        fun _ => rfl
      have hai : (Lean.Expr.app (alt.liftLooseBVars' 0 1) (.bvar 0)).instantiate1' f = .app alt f := by
        simp only [Lean.Expr.instantiate1']
        rw [inst_lift_cancel f alt (c := 0) (j := 0) (n := 0) (Nat.le_refl 0) (by omega),
          liftLooseBVars'_zero]
        simp [liftLooseBVars'_zero]
      obtain ⟨t₁, ht₁, hred₁⟩ := TrM.apps hta (List.Forall₂.cons hf₀ .nil)
      have hd₁ := WHRedS.defeq hE hok hred₁ (by simpa using hG)
      obtain ⟨T', hT'⟩ := SatTyped.appList_defeq hE hok rest₀ hd₁.symm hT
      rw [erasesAltM_length hb, hai] at hinst
      rw [mkAppN_single] at ht₁
      obtain ⟨X, tX, hXb, hXe, hXt, hXT⟩ := ih hinst ht₁ hrest₀ ⟨T', hT'⟩
      exact ⟨X, tX, by rw [mkAppN_cons]; exact hXb, by rw [hsubstl, ← hlen]; exact hXe, hXt, hXT⟩

end

end EraseProof.MachineMR
