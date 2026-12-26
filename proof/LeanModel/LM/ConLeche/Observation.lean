import LM.Erasure
import LM.Instances
import LM.ConLeche.NatValue
import CLB.Berase

/-!
# First-order observations in con-leche's model and in the interface

* `lm_value_of_defeq`: a term that Metalean proves equal to the numeral `n` denotes the numeral
  `n` in every model of its environment in every `LeanModel` (Metalean's soundness through the
  tagged model, `soundness_tagged`).
* `fo_value_conleche`: for one Lean program, under the hypotheses of
  `berase_correct_defeq` with a literal value `n`, and a con-leche-accepted stream that declares
  `r : Nat` with the checked equation `r = n`: the λ□ program evaluates to the erasure of `n`; in
  every model of the stream con-leche's value of `r`, read in the natural numbers of the instance
  `conlecheModel V`, is the interface's numeral `n` (`cl_value_interface`); and in every model of
  the program's environment in every `LeanModel`, `conlecheModel V` among them, the program
  denotes the numeral `n`.
* `fo_observation_conleche_tower`: `fo_observation_model_independent` at
  `conlecheModel V` and at `towerLeanModel κ`, for programs without
  axioms: the two models agree on the first-order observation of the same syntax.
  `fo_observation_conleche_tower_cl` takes con-leche's `clSetTheory` and the tower of
  `Cardinal.exists_inaccessibles`.
-/

namespace LM.CL

open Lean Erasure Metalean Metalean.StructSemantics EraseProof

universe u w

variable {ζ : Sigs}

/-- **The interface's first-order observation**: a term Metalean proves equal to the numeral `n`
denotes the numeral `n` in every model of `E` in every `LeanModel`. -/
theorem lm_value_of_defeq {E : Env ζ} (hwf : EnvWF E) {t T : Metalean.Expr ζ 0 0}
    {ηN : Head ζ (.inductive natSig)} {n : Nat} (hd : E[.nil] ⊢ t ≡ natLitM ηN n : T)
    (D : EnvModelOf.{w} E) : denC D.M E D.H t = denC D.M E D.H (natLitM ηN n) :=
  (soundness_tagged D.M D.Ind D.models hwf (fun _ => 0) hd .nil Fin.elim0 trivial).1

/-- The instance has a model of every well-formed environment without axioms. -/
noncomputable def conlecheEnvModel (V : Type u) [_root_.ConLeche.SetTheory V] {E : Env ζ}
    (hwf : EnvWF E) (hna : NoAxiom E) : EnvModelOf.{u} E :=
  ⟨conlecheModel V, (conlecheModel V).blocksT,
    Classical.choose (models_of_noAxiom (conlecheModel V) E hwf hna),
    Classical.choose_spec (models_of_noAxiom (conlecheModel V) E hwf hna)⟩

/-- **Con-leche's first-order value equals the interface's.** For one Lean program with
a literal value `n` (the hypotheses of `berase_correct_defeq`, `v' = n`): the λ□ program evaluates
to the erasure of `n`; for every con-leche model of a stream that declares con-leche's prelude
`Nat` and `Eq`, `r : Nat` and the equation `obs : r = n`, con-leche's value of `r` read in the
instance's natural numbers is the interface's numeral `n`; and in every model of the program's
environment in every `LeanModel` (the instance's among them) the program denotes the numeral `n`. -/
theorem fo_value_conleche {V : Type (u + 1)} [_root_.ConLeche.SetTheory V]
    {model : _root_.ConLeche.Name → List Nat → V} {R : _root_.ConLeche.ConstantInfo → Prop}
    (hcl : _root_.ConLeche.IsModel V model R) (hp : NatPrelude R) {r obs : _root_.ConLeche.Name}
    {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ} {view view' : EnvView}
    {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername} {n : Nat}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hv' : v' = .lit (.natVal n))
    (hr : _root_.ConLeche.HasConstant R r List.nil (.const _root_.ConLeche.natName List.nil))
    (hobs : _root_.ConLeche.HasConstant R obs List.nil
      (_root_.ConLeche.eqApp (.succ .zero) (.const _root_.ConLeche.natName List.nil)
        (.const r List.nil) (.lit (.natVal n)))) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      clNatIso hcl hp ⟨model r List.nil, mem_clNat_of_decl hcl hp hr⟩ = (conlecheModel V).numW n ∧
      ∃ ηN : Head ζ (.inductive natSig), B ``Nat = some (.ind ηN 0) ∧
        ∀ D : EnvModelOf.{w} E, denC D.M E D.H t = denC D.M E D.H (natLitM ηN n) := by
  obtain ⟨lenv, tb, hp', hlb, tv, tv', -, htv', ht', -⟩ :=
    berase_correct_model.{w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  subst hv'
  obtain ⟨ηN, hBN, rfl⟩ := CLB.trM_lit_inv htv'
  exact ⟨lenv, tb, hp', hlb, cl_value_interface hcl hp hr hobs, ηN, hBN,
    lm_value_of_defeq hwf ht'⟩

/-- **`fo_observation_model_independent` at con-leche's model and at the tower model.**
For a program without axioms, under the hypotheses of `berase_correct_defeq`: the λ□ program
evaluates to the first-order erasure of `v'`, and con-leche's instance `conlecheModel V` and the
tower instance `towerLeanModel κ` both give the input the denotation of the translated value. -/
theorem fo_observation_conleche_tower (V : Type u) [_root_.ConLeche.SetTheory V]
    (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P P' decls : List ConstantInfo} {E E' : Env ζ}
    {B : Binds ζ} {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr}
    {t T : Metalean.Expr ζ 0 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hax : NoAxiomP P) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv' : Metalean.Expr ζ 0 0, TrM0 E' B v' tv' ∧
        (∃ H₁ : HeadSem ζ (conlecheModel V).tagged,
          Models (conlecheModel V).taggedQuot (conlecheModel V).blocksT E H₁ ∧
          denC (conlecheModel V) E H₁ t = denC (conlecheModel V) E H₁ tv') ∧
        (∃ H₂ : HeadSem ζ (towerLeanModel κ hm hi).tagged,
          Models (towerLeanModel κ hm hi).taggedQuot (towerLeanModel κ hm hi).blocksT E H₂ ∧
          denC (towerLeanModel κ hm hi) E H₂ t = denC (towerLeanModel κ hm hi) E H₂ tv') := by
  have hna := progEnv_noAxiom henv hax
  obtain ⟨H₁, hH₁⟩ := models_of_noAxiom (conlecheModel V) E hwf hna
  obtain ⟨H₂, hH₂⟩ := models_of_noAxiom (towerLeanModel κ hm hi) E hwf hna
  obtain ⟨lenv, tb, hp, hlb, tv', htv', h₁, h₂⟩ :=
    fo_observation_model_independent henv hwf hview henv' hwf' hview' hpre' hbodies he hty he'
      hty' hfrag' hrun' hev hev' hfo' ⟨conlecheModel V, _, H₁, hH₁⟩ ⟨towerLeanModel κ hm hi, _, H₂, hH₂⟩
  exact ⟨lenv, tb, hp, hlb, tv', htv', ⟨H₁, hH₁, h₁⟩, ⟨H₂, hH₂, h₂⟩⟩

/-- The same with no parameter: con-leche's set theory `clSetTheory` on `ZFSet` and the tower of
`Cardinal.exists_inaccessibles` (both from Metalean's axiom). -/
theorem fo_observation_conleche_tower_cl {P P' decls : List ConstantInfo} {E E' : Env ζ}
    {B : Binds ζ} {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr}
    {t T : Metalean.Expr ζ 0 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hax : NoAxiomP P) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv' : Metalean.Expr ζ 0 0, TrM0 E' B v' tv' ∧
        (∃ H₁ : HeadSem ζ (@conlecheModel ZFSet.{u} CLB.clSetTheory).tagged,
          Models (@conlecheModel ZFSet.{u} CLB.clSetTheory).taggedQuot
            (@conlecheModel ZFSet.{u} CLB.clSetTheory).blocksT E H₁ ∧
          denC (@conlecheModel ZFSet.{u} CLB.clSetTheory) E H₁ t =
            denC (@conlecheModel ZFSet.{u} CLB.clSetTheory) E H₁ tv') ∧
        ∃ M : LeanModel.{w}, ∃ H₂ : HeadSem ζ M.tagged, Models M.taggedQuot M.blocksT E H₂ ∧
          denC M E H₂ t = denC M E H₂ tv' := by
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{w}
  obtain ⟨lenv, tb, hp, hlb, tv', htv', h₁, H₂, hH₂, h₂⟩ :=
    @fo_observation_conleche_tower ζ ZFSet.{u} CLB.clSetTheory κ hm hi P P' decls E E' B view view'
      cfg e v v' t T p inl henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty' hfrag'
      hrun' hev hev' hfo' hax
  exact ⟨lenv, tb, hp, hlb, tv', htv', h₁, _, H₂, hH₂, h₂⟩

end LM.CL
