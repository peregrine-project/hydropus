import LM.Tagged
import EraseProof.BErase.Main

/-!
# Erasure correctness against the interface

`berase_correct_defeq` is a statement about Metalean's derivations: the value
computed by the λ□ program that `#erase` emits is the first-order erasure of a value `v'` whose
translation `tv'` is definitionally equal, in the source environment `E`, to the translation `t`
of the input. Its semantic reading in this file is against the interface: in every
`LM.LeanModel` (through its tagged model `M.tagged`, `LM/Tagged.lean`), for every
interpretation of inductive blocks and every model `H` of `E`, the input and the value have the
same denotation (`berase_correct_model`).

The observation is model-independent: the λ□ value is computed once, from the syntax, and the
same term `tv'` is its source in every model (`fo_observation_model_independent`: two models,
possibly in different universes, agree that the input denotes what the observation is the
erasure of).
-/

namespace LM

open Lean Erasure Metalean Metalean.StructSemantics EraseProof

universe w w₁ w₂

variable {ζ : Sigs}

/-- The denotation of a closed term in a model `H` of `E` (level parameters at `0`). -/
noncomputable abbrev denC (M : LeanModel.{w}) (E : Env ζ) (H : HeadSem ζ M.tagged)
    (e : Metalean.Expr ζ 0 0) : M.tagged.Obj :=
  den E M.tagged H (fun _ => 0) .nil e Fin.elim0

/-- A model of `E` in a `LeanModel`, with its interpretation of inductive blocks. -/
structure EnvModelOf (E : Env ζ) : Type (w + 1) where
  M : LeanModel.{w}
  Ind : IndInterp M.tagged
  H : HeadSem ζ M.tagged
  models : Models M.taggedQuot Ind E H

/-- **Erasure correctness against the interface.** Under the hypotheses of
`berase_correct_defeq`, the λ□ program evaluates to the first-order erasure of `v'`, and in every
`LeanModel` and every model of `E`, the input `t`, the value `tv`
computed in `P` and the value `tv'` computed in `P'` have the same denotation, a member of the
decoded type `T`. -/
theorem berase_correct_model {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ t ≡ tv' : T ∧
        ∀ D : EnvModelOf.{w} E,
          denC D.M E D.H t = denC D.M E D.H tv' ∧
          denC D.M E D.H tv = denC D.M E D.H tv' ∧
          D.M.tagged.Mem (denC D.M E D.H t) (D.M.tagged.decode (denC D.M E D.H T)) := by
  obtain ⟨lenv, tb, hp, hlb⟩ := erase_correct_firstorder henv' hwf' hview' hpre' he' ⟨T, hty'⟩
    hfrag' hrun' hev' hfo'
  obtain ⟨tv, tv', htv, htv', htd, -, hm⟩ :=
    berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  have ht' : E[.nil] ⊢ t ≡ tv' : T := htd.trans hm
  refine ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht', fun D => ?_⟩
  obtain ⟨h1, hmem⟩ :=
    soundness_tagged D.M D.Ind D.models hwf (fun _ => 0) ht' .nil Fin.elim0 trivial
  obtain ⟨h2, -⟩ := soundness_tagged D.M D.Ind D.models hwf (fun _ => 0) hm .nil Fin.elim0 trivial
  exact ⟨h1, h2, hmem⟩

/-- **First-order observations do not depend on the model.** Under the hypotheses of
`berase_correct_defeq`, there is one term `tv'`, determined by the syntax, such that the λ□
program evaluates to the first-order erasure of its Lean form, and two arbitrary models of `E`
(in any universes) both give the input the denotation of `tv'`. -/
theorem fo_observation_model_independent {P P' decls : List ConstantInfo} {E E' : Env ζ}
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
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v')
    (D₁ : EnvModelOf.{w₁} E) (D₂ : EnvModelOf.{w₂} E) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv' : Metalean.Expr ζ 0 0, TrM0 E' B v' tv' ∧
        denC D₁.M E D₁.H t = denC D₁.M E D₁.H tv' ∧
        denC D₂.M E D₂.H t = denC D₂.M E D₂.H tv' := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', -, htv', ht', hD⟩ :=
    berase_correct_model.{w₁} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  refine ⟨lenv, tb, hp, hlb, tv', htv', (hD D₁).1, ?_⟩
  obtain ⟨h, -⟩ := soundness_tagged D₂.M D₂.Ind D₂.models hwf (fun _ => 0) ht' .nil Fin.elim0 trivial
  exact h

/-! ## Programs without axioms: a model in every `LeanModel` -/

/-- An environment without axiom entries. -/
def NoAxiom : {ζ : Sigs} → Env ζ → Prop
  | _, .nil => True
  | _, .snoc E entry => NoAxiom E ∧ ¬ IsAxiom entry

/-- **Every well-formed environment without axioms has a model in every `LeanModel`**: definitions
by their values, opaque constants (Lean's theorems and opaques) by the value of a typed
inhabitant (`EntryWF`), inductive blocks by the model's universe chain (`blocksT`), quotients by
the model's quotients. -/
theorem models_of_noAxiom (M : LeanModel.{w}) :
    ∀ {ζ : Sigs} (E : Env ζ), EnvWF E → NoAxiom E → ∃ H, Models M.taggedQuot M.blocksT E H
  | _, .nil, _, _ => ⟨_, .nil⟩
  | _, .snoc E entry, hE, h => by
    have hna : NoAxiom E := h.1
    have hnot : ¬ IsAxiom entry := h.2
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_noAxiom M E hE' hna
    cases entry with
    | «axiom» t => exact absurd (.intro t) hnot
    | «opaque» t =>
      obtain ⟨e, he⟩ : ∃ e, E[.nil] ⊢ e : t := by
        cases entryWF_of_snoc hE with | «opaque» he _ => exact ⟨_, he⟩
      exact ⟨_, .val (entry := .opaque t) (fun us => den E M.tagged H us .nil e Fin.elim0)
        (by decide) hH fun us => (hH.soundness hE' us he .nil Fin.elim0 trivial).2⟩
    | «def» t e => exact ⟨_, .defn hH⟩
    | «inductive» I => exact ⟨_, .ind hH⟩
    | quot η => exact ⟨_, .quot hH⟩

/-- A Lean program without axioms. -/
def NoAxiomP (P : List ConstantInfo) : Prop := ∀ v : AxiomVal, ConstantInfo.axiomInfo v ∉ P

theorem NoAxiomP.of_append {P Q : List ConstantInfo} (h : NoAxiomP (Q ++ P)) : NoAxiomP P :=
  fun v hv => h v (List.mem_append_right _ hv)

/-- The Metalean environment of a Lean program without axioms has no axiom entries. -/
theorem progEnv_noAxiom {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    (h : ProgEnv P ζ E B) (hP : NoAxiomP P) : NoAxiom E := by
  induction h with
  | nil => trivial
  | «axiom» _ _ _ _ _ _ => exact absurd List.mem_cons_self (hP _)
  | defn _ _ _ _ _ _ _ ih =>
    exact ⟨ih fun v hv => hP v (List.mem_cons_of_mem _ hv), fun h => nomatch h⟩
  | thm _ _ _ _ _ _ _ ih =>
    exact ⟨ih fun v hv => hP v (List.mem_cons_of_mem _ hv), fun h => nomatch h⟩
  | «opaque» _ _ _ _ _ _ _ _ ih =>
    exact ⟨ih fun v hv => hP v (List.mem_cons_of_mem _ hv), fun h => nomatch h⟩
  | induct _ _ _ _ _ _ _ ih => exact ⟨ih hP.of_append, fun h => nomatch h⟩
  | quot _ _ _ _ _ _ _ ih => exact ⟨ih hP.of_append, fun h => nomatch h⟩

/-- **Erasure correctness in every `LeanModel`, for programs without axioms**, with no model
hypothesis: under the hypotheses of `berase_correct_defeq` and `NoAxiomP P`, the λ□ program
evaluates to the first-order erasure of `v'`, and every `LeanModel` has a model of `E` in which
the input and the value have the same denotation, a member of the decoded type `T`. -/
theorem berase_correct_noAxiom {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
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
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ t ≡ tv' : T ∧
        ∀ M : LeanModel.{w}, ∃ H : HeadSem ζ M.tagged, Models M.taggedQuot M.blocksT E H ∧
          denC M E H t = denC M E H tv' ∧ denC M E H tv = denC M E H tv' ∧
          M.tagged.Mem (denC M E H t) (M.tagged.decode (denC M E H T)) := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht', hD⟩ :=
    berase_correct_model.{w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  refine ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht', fun M => ?_⟩
  obtain ⟨H, hH⟩ := models_of_noAxiom M E hwf (progEnv_noAxiom henv hax)
  exact ⟨H, hH, hD ⟨M, M.blocksT, H, hH⟩⟩

end LM
