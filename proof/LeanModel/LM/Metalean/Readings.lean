import LM.Metalean.ReadBack
import LM.Erasure
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Main
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import EraseProof.Bridge.Proj

/-!
# The material and the structural reading of erasure correctness

Metalean has two interpretations of its syntax.

* The **material** one, `Expr.denote ε`: a term denotes a set, at an interpretation `ε` of the
  atoms (constants, inductive heads, quotient heads). A set model of an environment `E`
  (`Env.Model E`) gives atoms for which Metalean's `soundness` holds: definitionally equal terms
  denote the same set, a member of the denotation of their type. `setDen m e` is the
  denotation of a closed term `e` in `m`.
* The **structural** one, `den E M H`: a term denotes a value of a structural model `M` at a model
  `H` of `E`. Every `LM.LeanModel` gives one through its tagged model (`M.tagged`,
  `soundness_tagged`); `denC D.M E D.H e` is the denotation of a closed term in a model
  `D : EnvModelOf E`.

`metaleanModel C` (`LM/Metalean/Instance.lean`) is Metalean's set model as an `LM.LeanModel`:
its codes of level `ℓ` are the members of Metalean's set `S_ ℓ` for `Sort ℓ`, its elements their
members, its `Π`-codes Aczel's function sets. The two readings of a
judgment `E[.nil] ⊢ a ≡ b : T` are `defeq_set` (in every set model `m` of `E`) and
`defeq_struct` (in every `D : EnvModelOf E`, in particular at `metaleanModel C`).

`berase_correct_readings`: under the hypotheses of `berase_correct_defeq`, there are terms `tv`,
`tv'` (the translations of the values computed in `P` and `P'`) such that both readings hold at
the same terms: the input `t`, `tv` and `tv'` have the same material denotation in every set
model of `E` and the same structural denotation in every model of `E` in every `LeanModel`.
`berase_correct_defeq` and `berase_correct_model` are its projections
(`berase_correct_defeq_of_readings`, `berase_correct_model_of_readings`). Both readings are
non-vacuous at the same environments: every well-formed extension of `ClassicalEnv.E` without
further axioms has a set model (`Env.Model.classical.extend`) and a model in
`metaleanModel C` (`exists_both_models`).

`fo_link_set`, `fo_link_struct`: on a closed term `t` whose normal form is a constructor term `c` (as the values of
erasure are), the material and the structural denotation of `t` are those of `c`; the
structural denotation of `c` determines its constructor and the structural denotations of its
fields (`den_ctor_inj`, `LM/Metalean/ReadBack.lean`). The two interpretations of the same
inductive type are not the same sets (Metalean's packing `ctorResult` against the chain's code
of the tree type), so the relation between them is through the normal form, not an equation of
sets.
-/

namespace LM.SetInst

open Lean Erasure Metalean Metalean.StructSemantics EraseProof ZFSet
open Metalean.OldSet

universe u w

variable {ζ ζ' : Sigs}

/-- The material denotation of a closed term in a set model of `E`. -/
noncomputable abbrev setDen {E : Env ζ} (m : Env.Model.{u} E) (e : Metalean.Expr ζ 0 0) :
    ZFSet.{u} :=
  Metalean.OldSet.Expr.denote m.atoms ![] ![] e

/-- **The material reading of a judgment**: Metalean's `soundness` in a set model. -/
theorem defeq_set {E : Env ζ} (hE : EnvWF E) {a b T : Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ a ≡ b : T) (m : Env.Model.{u} E) :
    setDen m a = setDen m b ∧ setDen m a ∈ setDen m T := by
  have hs := Metalean.OldSet.soundness m.semDecls m.semDeclRules hE h ![] SemCtx.nil
  exact ⟨hs.eq, hs.mem⟩

/-- **The structural reading of a judgment**: `soundness_tagged` in a model of `E` in a
`LeanModel`. -/
theorem defeq_struct {E : Env ζ} (hE : EnvWF E) {a b T : Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ a ≡ b : T) (D : EnvModelOf.{w} E) :
    denC D.M E D.H a = denC D.M E D.H b ∧
      D.M.tagged.Mem (denC D.M E D.H a) (D.M.tagged.decode (denC D.M E D.H T)) :=
  soundness_tagged D.M D.Ind D.models hE (fun _ => 0) h .nil Fin.elim0 trivial

/-- A model of `E` in Metalean's set model at the chain `C`. -/
abbrev MetaleanEnvModel (C : SetChain.{u}) (E : Env ζ) : Type (u + 2) :=
  {D : EnvModelOf.{u + 1} E // D.M = metaleanModel C}

/-- Metalean states "no axiom entry" twice, for its material and for its structural semantics;
the two predicates agree. -/
theorem isAxiom_struct_iff {ζ' : Sigs} {sig : Sig} (entry : Entry ζ' sig) :
    StructSemantics.IsAxiom entry ↔ Metalean.OldSet.IsAxiom entry :=
  ⟨fun ⟨t⟩ => ⟨t⟩, fun ⟨t⟩ => ⟨t⟩⟩

theorem forall_noAxiom_struct {E₁ : Env ζ} {E₂ : Env ζ'} {pre : E₁.as ⟶ E₂.as}
    (h : pre.Forall fun entry => ¬ Metalean.OldSet.IsAxiom entry) :
    pre.Forall fun entry => ¬ StructSemantics.IsAxiom entry := by
  induction h with
  | refl => exact .refl
  | step _ hn ih => exact .step ih fun ha => hn ((isAxiom_struct_iff _).mp ha)

/-- **Both readings exist at the same environments**: every well-formed extension of
`ClassicalEnv.E` without further axioms has a set model and a model in `metaleanModel C`. -/
theorem exists_both_models (C : SetChain.{u}) {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.OldSet.IsAxiom entry) (hE : EnvWF E) :
    Nonempty (Env.Model.{u} E) ∧ Nonempty (MetaleanEnvModel C E) := by
  refine ⟨⟨Env.Model.classical.extend pre hax hE⟩, ?_⟩
  obtain ⟨H, hM⟩ := models_of_classical_extension_tagged (metaleanModel C) pre
    (forall_noAxiom_struct hax) hE
  exact ⟨⟨⟨metaleanModel C, _, H, hM⟩, rfl⟩⟩

/-- **Erasure correctness, both readings at the same terms.** Under the hypotheses of
`berase_correct_defeq`: the λ□ program evaluates to the first-order erasure of `v'`, and the
translations `tv`, `tv'` of the values computed in `P` and `P'` are definitionally equal to each
other and to the input `t` in `E`; in every set model of `E` (Metalean's material denotation)
and in every model of `E` in every `LeanModel` (the structural denotation), `t`, `tv` and `tv'`
have the same denotation, a member of the denotation of `T`. -/
theorem berase_correct_readings {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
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
        E[.nil] ⊢ t ≡ tv' : T ∧ E[.nil] ⊢ tv ≡ tv' : T ∧
        (∀ m : Env.Model.{u} E,
          setDen m t = setDen m tv' ∧ setDen m tv = setDen m tv' ∧ setDen m t ∈ setDen m T) ∧
        ∀ D : EnvModelOf.{w} E,
          denC D.M E D.H t = denC D.M E D.H tv' ∧
          denC D.M E D.H tv = denC D.M E D.H tv' ∧
          D.M.tagged.Mem (denC D.M E D.H t) (D.M.tagged.decode (denC D.M E D.H T)) := by
  obtain ⟨lenv, tb, hp, hlb⟩ := erase_correct_firstorder henv' hwf' hview' hpre' he' ⟨T, hty'⟩
    hfrag' hrun' hev' hfo'
  obtain ⟨tv, tv', htv, htv', htd, -, hm⟩ :=
    berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  have ht' : E[.nil] ⊢ t ≡ tv' : T := htd.trans hm
  refine ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht', hm, fun m => ?_, fun D => ?_⟩
  · obtain ⟨h1, hmem⟩ := defeq_set hwf ht' m
    exact ⟨h1, (defeq_set hwf hm m).1, hmem⟩
  · obtain ⟨h1, hmem⟩ := defeq_struct hwf ht' D
    exact ⟨h1, (defeq_struct hwf hm D).1, hmem⟩

/-- `berase_correct_defeq` is the syntactic projection of `berase_correct_readings`. -/
theorem berase_correct_defeq_of_readings {P P' decls : List ConstantInfo} {E E' : Env ζ}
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
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ tv ≡ tv' : T := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', -, hm, -, -⟩ :=
    berase_correct_readings.{0, 0} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  exact ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', hm⟩

/-- `berase_correct_model` is the structural projection of `berase_correct_readings`. -/
theorem berase_correct_model_of_readings {P P' decls : List ConstantInfo} {E E' : Env ζ}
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
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ t ≡ tv' : T ∧
        ∀ D : EnvModelOf.{w} E,
          denC D.M E D.H t = denC D.M E D.H tv' ∧
          denC D.M E D.H tv = denC D.M E D.H tv' ∧
          D.M.tagged.Mem (denC D.M E D.H t) (D.M.tagged.decode (denC D.M E D.H T)) := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht, -, -, hD⟩ :=
    berase_correct_readings.{0, w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  exact ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', ht, hD⟩

/-- **Erasure correctness in Metalean's set model, both readings.** At `metaleanModel C`: in
every set model `m` of `E` and every model `D` of `E` in Metalean's set model, the input and
the value have the same material and the same structural denotation. -/
theorem berase_correct_metalean (C : SetChain.{u}) {P P' decls : List ConstantInfo}
    {E E' : Env ζ} {B : Binds ζ} {view view' : EnvView} {cfg : ErasureConfig}
    {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0} {p : Program} {inl : List Kername}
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
      ∃ tv' : Metalean.Expr ζ 0 0, TrM0 E' B v' tv' ∧
        ∀ (m : Env.Model.{u} E) (D : MetaleanEnvModel C E),
          setDen m t = setDen m tv' ∧ denC D.1.M E D.1.H t = denC D.1.M E D.1.H tv' := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', -, htv', -, -, hS, hD⟩ :=
    berase_correct_readings.{u, u + 1} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he'
      hty' hfrag' hrun' hev hev' hfo'
  exact ⟨lenv, tb, hp, hlb, tv', htv', fun m D => ⟨(hS m).1, (hD D.1).1⟩⟩

/-! ## First-order terms -/

/-- **The material denotation of a closed term with a constructor normal form is the atom of
the normal form.** -/
theorem fo_link_set {E : Env ζ} (hE : EnvWF E) {t T : Metalean.Expr ζ 0 0} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Metalean.Expr ζ 0 0}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ t ≡ .ctor η s c ls ps fds recFds : T) (m : Env.Model.{u} E) :
    setDen m t = m.atoms (.ctor η s c ls (fun p => setDen m (ps p)) (fun f => setDen m (fds f))
        (fun f => setDen m (recFds f))) := by
  refine (defeq_set hE h m).1.trans ?_
  rw [setDen, Metalean.OldSet.Expr.denote]

/-- **The structural denotation of a closed term with a constructor normal form is the value of
the constructor head at the normal form's arguments.** -/
theorem fo_link_struct {E : Env ζ} (hE : EnvWF E) {t T : Metalean.Expr ζ 0 0} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Metalean.Expr ζ 0 0}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ t ≡ .ctor η s c ls ps fds recFds : T) (D : EnvModelOf.{w} E) :
    denC D.M E D.H t = D.H.ctor η s c (fun i => (ls i).eval fun _ => 0)
        (fun p => denC D.M E D.H (ps p)) (fun f => denC D.M E D.H (fds f))
        (fun f => denC D.M E D.H (recFds f)) := by
  refine (defeq_struct hE h D).1.trans ?_
  rw [denC, den]

/-- **Read-back of a first-order value, one layer, in every model of a `LeanModel` with the block
interpretation.** Two closed terms with constructor normal forms of a sort without indices, at the
same parameters, with the same structural denotation (not a proof), have normal forms with the
same constructor and fields of the same structural denotation. -/
theorem fo_readBack {E : Env ζ} (hE : EnvWF E) (M : LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) {t t' T T' : Metalean.Expr ζ 0 0} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Metalean.Expr ζ 0 0}
    {c c' : Fin (ι.nctors s)}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ 0 0}
    {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ t ≡ .ctor η s c ls ps fds recFds : T)
    (h' : E[.nil] ⊢ t' ≡ .ctor η s c' ls ps fds' recFds' : T')
    (heq : denC M E H t = denC M E H t') (hne : denC M E H t ≠ none) :
    ∃ hc : c = c', ∀ f, denC M E H (fds f) = denC M E H (fds' (hc ▸ f)) := by
  have e1 : denC M E H t = _ :=
    (soundness_tagged M M.blocksT hM hE (fun _ => 0) h .nil Fin.elim0 trivial).1
  have e2 : denC M E H t' = _ :=
    (soundness_tagged M M.blocksT hM hE (fun _ => 0) h' .nil Fin.elim0 trivial).1
  rw [e1, e2] at heq
  rw [e1] at hne
  exact ReadBack.den_ctor_inj M hM hE (fun _ => 0) η hs0 ls ps heq hne

/-- **Erasure correctness reads back a constructor, in both readings.** Under the hypotheses of
`berase_correct_defeq`, when the value `v'` computed in `P'` is a saturated constructor spine
`C as` (as the first-order values of `FirstOrderValue.ctor` are), its translation is a constructor
term (`TrM.ctor_inv`), and the input `t` denotes, in every set model of `E` and in every model of
`E` in every `LeanModel`, the constructor value at the denotations of the translated arguments. -/
theorem berase_readBack {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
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
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v')
    {C : Name} {us : List Lean.Level} {as : List Lean.Expr} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {order : List Nat}
    (hv' : v' = mkAppN (.const C us) as.toArray) (hB : B C = some (.ctor η s k order))
    (hlen : as.length = ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Metalean.Expr ζ 0 0)
        (fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ 0 0)
        (recFds : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ 0 0),
        TrM0 E' B v' (.ctor η s k ls ps fds recFds) ∧
        E[.nil] ⊢ t ≡ .ctor η s k ls ps fds recFds : T ∧
        (∀ m : Env.Model.{u} E,
          setDen m t = m.atoms (.ctor η s k ls (fun p => setDen m (ps p))
            (fun f => setDen m (fds f)) (fun f => setDen m (recFds f)))) ∧
        ∀ D : EnvModelOf.{w} E,
          denC D.M E D.H t = D.H.ctor η s k (fun i => (ls i).eval fun _ => 0)
            (fun p => denC D.M E D.H (ps p)) (fun f => denC D.M E D.H (fds f))
            (fun f => denC D.M E D.H (recFds f)) := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', -, htv', ht, -, -, -⟩ :=
    berase_correct_readings.{u, w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he'
      hty' hfrag' hrun' hev hev' hfo'
  have htv'' := htv'
  rw [hv'] at htv''
  obtain ⟨ls, ps, fds, recFds, fs, rfl, -, -⟩ := TrM.ctor_inv hB hlen htv''
  exact ⟨lenv, tb, hp, hlb, ls, ps, fds, recFds, htv', ht, fun m => fo_link_set hwf ht m,
    fun D => fo_link_struct hwf ht D⟩

end LM.SetInst
