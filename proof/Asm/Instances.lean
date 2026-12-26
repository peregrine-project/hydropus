import Asm.Assembly
import LcnfProof.PassB5.BackApp0
import LcnfProof.PassB5.Compose
import LcnfProof.LBEnv.Det
import IRSem.LBox.Ref
import IRSem.Pure.Ref
import Pipeline.Instances

/-!
# Application structures of λ□, λ□env and λpure; the morphisms of the change of semantics and
of pass B

Application structures:

* `lboxStr lenv`: λ□ terms, `app f a v := Ref lenv (.app f a) v` (`Ref = LBEval defaultFlags`,
  guarded fixpoints, `IRSem/LBox/Ref.lean`). The values that the morphisms below cover are closed
  (`G0.ReprG.closed`) and final (`G0.ReprG.final`). Combinatory completeness: the closed λ-terms
  `λ λ 1` and `λ λ λ (2 0) (1 0)` are the usual candidates for `K` and `S`; their laws are not
  proved here and are not needed.
* `envStr lenv`: λ□env values, `app := ApplyV lenv`; deterministic (`envStr_det`, from
  `ApplyV.det`). No combinatory completeness is claimed: a value is a closure over a λ□ body, and
  the λ-abstraction of a closure is not a value of the structure without a code for it.
* `pureStr P`: λpure values of the program `P`, `app f a v := ∃ n, applyVal P n f [a] = .ok v`
  (existential fuel). No combinatory completeness: the closures are partial applications
  (`pap`) of the globals of `P`, and `P` is fixed.

Morphisms:

* (a) `morA lenv hcl hwl : AppMor (lboxStr lenv) (envStr lenv)`, `γ t e := G0.ReprG e t`;
  compatibility `G0.back_app_guarded` (with the relaxed condition on fixpoints). Side condition:
  `BodiesClosedL lenv` and `G0.LenvWfix lenv` (Boolean form `checkA`).
* (b) `morB hout hin : AppMor (envStr lenv) (pureStr (progOfDecls out.decls))`,
  `γ := W lenv (originOf out)`; compatibility `sim_applyV'` with `CodeHyp`, `ConstCode`,
  `LamCode`, `FixCode` derived from `passBOut lenv t = .ok out` and
  `inputCheck lenv t = true` (`appOut_of_passB`).
* (c) `morAB = (morA …).comp (morB …)`.

Programs: `main_image` carries the value of the main term: if `tb ⇓ f` in λ□, the λpure program
evaluates to a `γ`-image of `f` (any `f`, functions included); `fo_image` reads the image of a
first-order `f` as `PassBRel` of the λ□env value whose read-back is `f`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure
open Metalean (Defeq)

namespace AsmF

/-! ## The application structures -/

/-- λ□ under the reference semantics `LBEval defaultFlags`, over the environment `lenv`. -/
abbrev lboxStr (lenv : GlobalDeclarations) : AppStr.{0} where
  V := LBTerm
  app f a v := IRSem.LBox.Ref lenv (.app f a) v

/-- λ□env under `ApplyV`. -/
abbrev envStr (lenv : GlobalDeclarations) : AppStr.{0} where
  V := EVal
  app := ApplyV lenv

/-- λpure under `applyVal`, with existential fuel. -/
abbrev pureStr (P : IProg) : AppStr.{0} where
  V := IVal
  app f a v := ∃ n, LcnfProof.Impure.applyVal P n f [a] = .ok v

theorem envStr_det (lenv : GlobalDeclarations) : (envStr lenv).Det :=
  fun h h' => ApplyV.det h h'

/-! ## (a): λ□ → λ□env -/

/-- The Boolean side condition of `morA`. -/
def checkA (lenv : GlobalDeclarations) : Bool :=
  NaturalModel.LBEvalFuel.bodiesClosedB lenv && G0.lenvWfixB lenv

theorem checkA_spec {lenv : GlobalDeclarations} (h : checkA lenv = true) :
    BodiesClosedL lenv ∧ G0.LenvWfix lenv := by
  simp only [checkA, Bool.and_eq_true] at h
  exact ⟨NaturalModel.LBEvalFuel.bodiesClosed_of_B h.1, G0.lenvWfix_of_B h.2⟩

/-- **Morphism (a)**: the change of semantics from λ□ (guarded) to λ□env. -/
def morA (lenv : GlobalDeclarations) (hcl : BodiesClosedL lenv) (hwl : G0.LenvWfix lenv) :
    AppMor (lboxStr lenv) (envStr lenv) where
  γ t e := G0.ReprG e t
  compat hf ha h := G0.back_app_guarded hcl hwl hf ha h

/-- A first-order λ□env value represents its read-back. -/
theorem FOVal.reprG {w : EVal} (hw : FOVal w) : G0.ReprG w (rbE w) := by
  induction hw with
  | box => exact .box
  | prim p => exact .prim p
  | con _ ih =>
    rename_i ind c vs _
    simp only [rbE]
    refine .con ?_
    clear * - ih
    induction vs with
    | nil => exact .nil
    | cons x xs ihl =>
      exact .cons (ih x List.mem_cons_self)
        (ihl fun y hy => ih y (List.mem_cons_of_mem _ hy))

/-- The read-back of a first-order value is a first-order term. -/
theorem FOVal.foTerm {w : EVal} (hw : FOVal w) : FOTerm (rbE w) := by
  induction hw with
  | box => exact .box
  | prim p => exact .prim p
  | con _ ih =>
    simp only [rbE]
    refine .ctor fun a ha => ?_
    rw [rbEL_eq_map] at ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ih v hv

/-- The domain of `morA` contains the read-backs of first-order values (in particular `□` and
the constructor trees). -/
theorem morA_dom_fo {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : G0.LenvWfix lenv) {w : EVal} (hw : FOVal w) : (morA lenv hcl hwl).Dom (rbE w) :=
  ⟨w, FOVal.reprG hw⟩

/-- The domain of `morA` consists of closed terms. -/
theorem morA_dom_closed {lenv : GlobalDeclarations} {hcl : BodiesClosedL lenv}
    {hwl : G0.LenvWfix lenv} {t : LBTerm} (h : (morA lenv hcl hwl).Dom t) : closedn 0 t = true :=
  let ⟨_, r⟩ := h
  G0.ReprG.closed r

/-! ## (b): λ□env → λpure -/

/-- The simulation of every application of λ□env by λpure, for an output of `passB` under
`inputCheck` (with the hypotheses `CodeHyp`, `ConstCode`, `LamCode`, `FixCode` derived from
these). -/
theorem appOut_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ∀ {vf va v : EVal}, ApplyV lenv vf va v →
      AppOut lenv (progOfDecls out.decls) (originOf out) vf va v := by
  have HP := progHyp_of_passB hout hin
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨-, H, HK, -⟩ := progCheck_codeHyp hs HP.check HP.wrap
  intro vf va v h
  exact sim_applyV' H HK HP.lamCode HP.fixCode h

/-- **Morphism (b)**: pass B, from λ□env to λpure, for the program `(lenv, t)` compiled to
`out`. -/
def morB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    AppMor (envStr lenv) (pureStr (progOfDecls out.decls)) where
  γ := W lenv (originOf out)
  compat {_ f' _ a' _} hf ha h :=
    let ⟨n, w, hw, hW⟩ := appOut_of_passB hout hin h f' a' hf ha
    ⟨w, ⟨n, hw⟩, hW⟩

/-! ## (c): the composite -/

/-- **Morphism (c)**: λ□ → λpure. -/
def morAB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut} (hcl : BodiesClosedL lenv)
    (hwl : G0.LenvWfix lenv) (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    AppMor (lboxStr lenv) (pureStr (progOfDecls out.decls)) :=
  (morA lenv hcl hwl).comp (morB hout hin)

theorem morAB_γ {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    {hcl : BodiesClosedL lenv} {hwl : G0.LenvWfix lenv} {hout : passBOut lenv t = .ok out}
    {hin : inputCheck lenv t = true} {f : LBTerm} {w : IVal} :
    (morAB hcl hwl hout hin).γ f w ↔ ∃ e, G0.ReprG e f ∧ W lenv (originOf out) e w := Iff.rfl

/-- The composite on first-order terms: the image of a first-order `f` is `PassBRel`-related to
the λ□env value whose read-back is `f` (the relation of `passBPass`). -/
theorem fo_image {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    {hcl : BodiesClosedL lenv} {hwl : G0.LenvWfix lenv} {hout : passBOut lenv t = .ok out}
    {hin : inputCheck lenv t = true} {f : LBTerm} {w : IVal} (hf : FOTerm f)
    (h : (morAB hcl hwl hout hin).γ f w) :
    ∃ rv, FOVal rv ∧ rbE rv = f ∧ Pipeline.PassBRel lenv rv w := by
  obtain ⟨e, r, hW⟩ := h
  have r' := r.repr_fo hf
  have he := r'.fo hf
  exact ⟨e, he, r'.eq_rbE.symm, ⟨_, hW⟩, fun O w' hW' => W_fo_det e he hW' hW⟩

/-- The converse on first-order values. -/
theorem image_of_fo {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    {hcl : BodiesClosedL lenv} {hwl : G0.LenvWfix lenv} {hout : passBOut lenv t = .ok out}
    {hin : inputCheck lenv t = true} {rv : EVal} {w : IVal} (hv : FOVal rv)
    (hW : W lenv (originOf out) rv w) : (morAB hcl hwl hout hin).γ (rbE rv) w :=
  ⟨rv, FOVal.reprG hv, hW⟩

/-! ## The main term -/

/-- **The value of the main term is carried**: if the main term `tb` evaluates in λ□ to `f` (any
`f`, functions included), the λpure program evaluates, with enough fuel, to a `γ`-image of `f`
under the composite morphism. -/
theorem main_image {lenv : GlobalDeclarations} {tb f : LBTerm} {out : PassBOut}
    (hcl : BodiesClosedL lenv) (hwl : G0.LenvWfix lenv) (hc : closedn 0 tb = true)
    (hw : G0.wfix tb = true) (hout : passBOut lenv tb = .ok out) (hin : inputCheck lenv tb = true)
    (h : IRSem.LBox.Ref lenv tb f) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n LcnfProof.PassB.mainName = .ok w ∧
      (morAB hcl hwl hout hin).γ f w := by
  obtain ⟨rv, d, r⟩ := G0.lbox_env_correct_guarded hcl hwl h hc hw
  obtain ⟨n, w, hrun, hW⟩ := passB_correct3 d hout hin
  exact ⟨n, w, hrun, rv, r, hW⟩

/-! ## The side conditions on the eraser's output -/

/-- Every side condition of `morAB` and `main_image` holds for the output of the eraser. -/
theorem erase_side {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t)
    (hty : ∃ T, E[.nil] ⊢ t : T) (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl)) :
    BodiesClosedL lenv ∧ G0.LenvWfix lenv ∧ closedn 0 tb = true ∧ G0.wfix tb = true ∧
      inputCheck lenv tb = true := by
  obtain ⟨lenv2, tb2, hp2, hc, hcl, hin⟩ :=
    LcnfProof.PassB5.eraseEntry_inputCheck henv hwf hview hpre he hty hfrag hrun
  obtain ⟨lenv3, tb3, hp3, hwo⟩ := LcnfProof.PassB5.eraseEntry_wfixOut henv hwf hview hpre he hty hfrag hrun
  cases hp2
  cases hp3
  exact ⟨hcl, hwo.env, hc, hwo.main, hin⟩

end AsmF
