import NaturalModel.Struct3.AsmInst

/-!
# Small types chosen with the block

`blockInterp S R BR` interprets every block with one `SmallModel S`, whose code of a
small type `X` is a function of `X`. In the assembly tower the relation of a code is stored in its
tag, so with one `S` the relation of the code of a tree type cannot depend on the block whose trees
it holds.

Every rule proved for a block (`BlockOK.sound_ind`, `sound_ctor`, `sound_recr`,
`sound_etaStruct`, `sound_iota`, the validity of `Eq`, `Iff`, `Nonempty`) takes the validity
`BlockOK S R E H η` of a single head. So the small types can be chosen per block:

* `BKey M`: a block in its environment, `(ζ, E, H, ι, I)`, as `blockSem` receives it.
* `blockInterpK SF`: the interpretation of `I` in `E` under `H` is `blockSem (SF ⟨E, H, I⟩)`; a head
  is valid when it is valid for some small-type model (`OKK`). All rules hold (`blockInterpK`,
  `blockInterpK_classical`), from Metalean's per-head lemmas with no change.
* `asmSmallK RK`: in the assembly tower, the small types of the block `D` carry the relation
  `RK D`; `relP W D` is the relation that reads a tree of `D` through every presentation of the
  type as trees of `D`, and `rel_codeK` computes the relation of the code of a tree type when the
  presentation is unique (`ArgsUnique`: no levels, parameters or indices and one sort).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics Cardinal

universe u w

/-! ## Interpretations with small types per block -/

/-- A block in its environment, as `blockSem` receives it. -/
structure BKey (M : StructModel.{w}) where
  ζ : Sigs
  E : Env ζ
  H : HeadSem ζ M
  ι : IndSig
  I : Inductive ζ ι

variable {M : StructModel.{w}} (SF : BKey M → SmallModel M)

/-- The values of the block `I`, with the small types of its key. -/
noncomputable def blockSemK {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig}
    (I : Inductive ζ ι) : IndSem M ι :=
  blockSem (SF ⟨ζ, E, H, ι, I⟩) (recrVal (SF ⟨ζ, E, H, ι, I⟩)) E H I

/-- A head is valid when it is valid for some small-type model. -/
def OKK {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig} (η : Head ζ (.inductive ι)) :
    Prop :=
  ∃ S : SmallModel M, BlockOK S (recrVal S) E H η

/-- **The interpretation of blocks with small types per block.** -/
noncomputable def blockInterpK : IndInterp M where
  sem E H _ I := blockSemK SF E H I
  OK E H _ η := OKK E H η
  sound := fun {_ _ _} hE hok {_} ν =>
    ⟨fun _ _ _ ihps ihis => (Classical.choose_spec (hok _)).sound_ind ihps ihis,
      fun hΓ hps hfds hrec _ _ ihps ihfds ihrec _ =>
        BlockOK.sound_ctor hE (Classical.choose_spec (hok _)) hΓ hps hfds hrec ihps ihfds ihrec,
      fun hΓ _ hps hms hmins _ _ _ ihps ihms ihmins ihis ihmaj ihres =>
        BlockOK.sound_recr _ (caseRule _) hE (Classical.choose_spec (hok _)) hΓ hps hms hmins
          ihps ihms ihmins ihis ihmaj ihres,
      fun h hΓ hps _ _ ihps ihmaj ihreb =>
        BlockOK.sound_etaStruct _ hE (Classical.choose_spec (hok _)) h hΓ hps ihps ihmaj ihreb,
      fun hΓ hRA hps hms hmins hfds hrecFds _ _ _ ihps ihms ihmins ihfds ihrecFds ihlhs _ =>
        BlockOK.sound_iota _ (recIndep _) hE (Classical.choose_spec (hok _)) hΓ hRA hps hms
          hmins hfds hrecFds ihps ihms ihmins ihfds ihrecFds ihlhs⟩
  there := fun _ X _ _ ⟨S, h⟩ => ⟨S, BlockOK.there S (recrVal S) X h⟩
  here {_ E H _ I} hE HS := ⟨SF ⟨_, E, H, _, I⟩, BlockOK.here _ _ hE HS⟩
  eqValid η hE hok heq := by
    obtain ⟨S, h⟩ := hok
    exact eqValid_of_blockOK S (recrVal S) hE h heq

theorem blockInterpK_classical : ClassicalInterp (blockInterpK SF) where
  iffValid η hE hok hiff := by
    obtain ⟨S, h⟩ := hok
    exact iffValid_of_blockOK S (recrVal S) hE h hiff
  nonemptyValid η hE hok hne := by
    obtain ⟨S, h⟩ := hok
    exact nonemptyValid_of_blockOK S (recrVal S) hE h hne

/-- The head values of a block declared in a model of `blockInterpK SF`. -/
theorem blockSemK_ctor {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig}
    (I : Inductive ζ ι) (s c us pv fv rv) :
    (blockSemK SF E H I).ctor s c us pv fv rv =
      Block.ctorVal E M H I us pv (SF ⟨ζ, E, H, ι, I⟩) s c fv rv := rfl

theorem blockSemK_ind {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig}
    (I : Inductive ζ ι) (s us pv iv) :
    (blockSemK SF E H I).ind s us pv iv = Block.indVal E M H I us pv (SF ⟨ζ, E, H, ι, I⟩) s iv :=
  rfl

/-! ## The assembly tower -/

open AsmTower Tower

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} #Λ < κ 0) (P : RealizerAlg.{u} Λ)

/-- A relation per small type, for every block. -/
abbrev RelFam (M : StructModel.{u}) (Λ : Type) : Type (u + 1) :=
  BKey M → ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop

/-- **The small types of the assembly tower with a relation chosen with the block.** -/
noncomputable def asmSmallK (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ) :
    BKey (asmTower κ hm hi hΛ P) → SmallModel (asmTower κ hm hi hΛ P) :=
  fun D => asmSmallF hm hi hΛ P (RK D)

/-- **The block interpretation of the assembly tower with a relation chosen with the block.** -/
noncomputable def asmIndK (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ) :
    IndInterp (asmTower κ hm hi hΛ P) :=
  blockInterpK (asmSmallK hm hi hΛ P RK)

theorem asmIndK_classical (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ) :
    ClassicalInterp (asmIndK hm hi hΛ P RK) :=
  blockInterpK_classical _

/-- **A model of every well-formed axiom-free environment**, with relations chosen per block. -/
theorem asmK_models_of_extension (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ) {ζ : Sigs}
    {E : Env ζ} (pre : E₀.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    (hE : EnvWF E) : ∃ H, Models (asmQuot hm hi hΛ P) (asmIndK hm hi hΛ P RK) E H :=
  (Models.nil (Q := asmQuot hm hi hΛ P) (Ind := asmIndK hm hi hΛ P RK)).extend pre hax hE

/-- **A model of every well-formed axiom-free extension of `ClassicalEnv.E`**, with relations
chosen per block. -/
theorem asmK_models_of_classical_extension (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ)
    {ζ : Sigs} {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models (asmQuot hm hi hΛ P) (asmIndK hm hi hΛ P RK) E H := by
  obtain ⟨_, hM⟩ := classical_model (Q := asmQuot hm hi hΛ P) (asmIndK_classical hm hi hΛ P RK)
  exact hM.extend pre hax hE

theorem rel_codeK (RK : RelFam (κ := κ) (asmTower κ hm hi hΛ P) Λ) (D : BKey (asmTower κ hm hi hΛ P))
    {k : ℕ} {X : Type u} (h : (asmSmallK hm hi hΛ P RK D).Small k X)
    (x : (asmTower κ hm hi hΛ P).El ((asmSmallK hm hi hΛ P RK D).code h)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmallK hm hi hΛ P RK D).code h) x v ↔
      RK D h ((asmSmallK hm hi hΛ P RK D).codeEquiv h x) v :=
  rel_codeF hm hi hΛ P (RK D) h x v

/-! ## Relations read through the presentations of a type as trees of the block -/

/-- The trees of the block of a key. -/
abbrev KTree {M : StructModel.{u}} (D : BKey M) (us : Fin D.ι.nlevels → ℕ)
    (pv : Fin D.ι.nparams → M.Obj) (xi : IdxSet M D.ι) : Type u :=
  Block.Tree D.E M D.H D.I us pv xi

/-- A relation on the trees of every block. -/
abbrev TreeRel (M : StructModel.{u}) (Λ : Type) : Type u :=
  ∀ (D : BKey M) (us : Fin D.ι.nlevels → ℕ) (pv : Fin D.ι.nparams → M.Obj) (xi : IdxSet M D.ι),
    KTree D us pv xi → Λ → Prop

/-- **The relation of a small type for the block `D`**: an element is related to `v` when it is
related through every presentation of its type as trees of `D`. -/
def relP {M : StructModel.{u}} (W : TreeRel M Λ) (D : BKey M) :
    ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop :=
  fun {_ X} _ x v => ∀ us pv xi (e : X = KTree D us pv xi), W D us pv xi (cast e x) v

/-- The arguments of the trees of `D` are unique (no levels, parameters, indices; one sort). -/
def ArgsUnique {M : StructModel.{u}} (D : BKey M) : Prop :=
  ∀ (us us' : Fin D.ι.nlevels → ℕ) (pv pv' : Fin D.ι.nparams → M.Obj) (xi xi' : IdxSet M D.ι),
    us = us' ∧ pv = pv' ∧ xi = xi'

theorem argsUnique_of {M : StructModel.{u}} (D : BKey M) (hl : D.ι.nlevels = 0)
    (hp : D.ι.nparams = 0) (hs : D.ι.nsorts = 1) (hx : ∀ s, D.ι.nindices s = 0) :
    ArgsUnique D := by
  intro us us' pv pv' xi xi'
  refine ⟨funext fun i => absurd i.isLt (by omega), funext fun i => absurd i.isLt (by omega), ?_⟩
  obtain ⟨s, iv⟩ := xi
  obtain ⟨s', iv'⟩ := xi'
  obtain rfl : s = s' := Fin.ext (by have := s.isLt; have := s'.isLt; omega)
  obtain rfl : iv = iv' := funext fun i => absurd i.isLt (by have := hx s; omega)
  rfl

theorem relP_iff {M : StructModel.{u}} (W : TreeRel M Λ) {D : BKey M} (hU : ArgsUnique D)
    {k : ℕ} {us : Fin D.ι.nlevels → ℕ} {pv : Fin D.ι.nparams → M.Obj} {xi : IdxSet M D.ι}
    (h : #(KTree D us pv xi) < κ k) (t : KTree D us pv xi) (v : Λ) :
    relP (κ := κ) W D h t v ↔ W D us pv xi t v := by
  constructor
  · intro hr; exact hr us pv xi rfl
  · intro hw us' pv' xi' e
    obtain ⟨rfl, rfl, rfl⟩ := hU us us' pv pv' xi xi'
    exact hw

/-- **The relation of the code of a tree type**, with relations read through presentations. -/
theorem rel_codeK_tree (W : TreeRel (asmTower κ hm hi hΛ P) Λ) {D : BKey (asmTower κ hm hi hΛ P)}
    (hU : ArgsUnique D) {k : ℕ} {us : Fin D.ι.nlevels → ℕ}
    {pv : Fin D.ι.nparams → (asmTower κ hm hi hΛ P).Obj} {xi : IdxSet (asmTower κ hm hi hΛ P) D.ι}
    (h : (asmSmallK hm hi hΛ P (fun D => relP (κ := κ) W D) D).Small k (KTree D us pv xi))
    (x : (asmTower κ hm hi hΛ P).El ((asmSmallK hm hi hΛ P (fun D => relP (κ := κ) W D) D).code h))
    (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmallK hm hi hΛ P (fun D => relP (κ := κ) W D) D).code h)
        x v ↔
      W D us pv xi ((asmSmallK hm hi hΛ P (fun D => relP (κ := κ) W D) D).codeEquiv h x) v :=
  (rel_codeK hm hi hΛ P _ D h x v).trans (relP_iff W hU h _ v)

end NaturalModel.Struct3
