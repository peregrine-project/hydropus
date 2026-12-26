import NaturalModel.Struct3.SK.IndIndep
import NaturalModel.Struct3.AsmInst

/-!
# The assembly tower with codes chosen per block and per tree arguments

`structInterpK S`: Metalean's block interpretation restated over `SmallModelK` (this directory),
with all its rules (`blockRules_of_etaIota`, `etaIotaOpen_of_iota`, `iotaOpen_of_indep`,
`recIndep`), and its classical part.

`asmSmallKK W`: in the assembly tower, the code of the tree type `Block.Tree E M H I us pv x` has
the relation `W E H I us pv x` on its trees. The relation is that of the block at those arguments,
with no condition on the presentation of the type (`rel_codeKK`): blocks with levels, parameters,
indices and several sorts are included. `asmKK_models_of_extension`,
`asmKK_models_of_classical_extension`: models of every well-formed environment.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics Cardinal Set

universe u w

/-- **The block interpretation over `SmallModelK`**, all rules proved. -/
noncomputable def structInterpK {M : StructModel.{w}} (S : SmallModelK M) : IndInterp M :=
  blockInterp S (recrVal S)
    (blockRules_of_etaIota S (etaIotaOpen_of_iota S (iotaOpen_of_indep S (recIndep S))))

theorem structInterpK_classical {M : StructModel.{w}} (S : SmallModelK M) :
    ClassicalInterp (structInterpK S) :=
  blockInterp_classical S (recrVal S)
    (blockRules_of_etaIota S (etaIotaOpen_of_iota S (iotaOpen_of_indep S (recIndep S))))

open AsmTower Tower

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} #Λ < κ 0) (P : RealizerAlg.{u} Λ)

/-- A relation on the trees of every block at every argument tuple. -/
abbrev TreeRelK (M : StructModel.{u}) (Λ : Type) : Type u :=
  ∀ {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig} (I : Inductive ζ ι)
    (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj) (x : IdxSet M ι),
    Block.Tree E M H I us pv x → Λ → Prop

/-- The code of a tree type, with the relation of its block at its arguments. -/
noncomputable def codeKA (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (asmTower κ hm hi hΛ P)} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → (asmTower κ hm hi hΛ P).Obj}
    {x : IdxSet (asmTower κ hm hi hΛ P) ι} {k : ℕ}
    (h : #(Block.Tree E (asmTower κ hm hi hΛ P) H I us pv x) < κ k) : U κ (k + 1) :=
  let a := Classical.choose (small_code (κ := κ k) _ h)
  let e : Iio a ≃ Block.Tree E (asmTower κ hm hi hΛ P) H I us pv x :=
    (Classical.choose_spec (small_code (κ := κ k) _ h)).some
  ((a, atag hm hi hΛ k (none, ⟨a, fun y v => W E H I us pv x (e y) v⟩)) : K κ k × K κ k)

/-- **Small types of the assembly tower whose tree codes carry the relation of their block.** -/
noncomputable def asmSmallKK (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) :
    SmallModelK (asmTower κ hm hi hΛ P) where
  toSmallModel := asmSmall hm hi hΛ P (fun _ => True)
  codeK := fun h => codeKA hm hi hΛ P W h
  codeKEquiv := fun h => (Classical.choose_spec (small_code _ h)).some

/-- **The relation of a tree code** is the relation of its block at its arguments. -/
theorem rel_codeKK (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (asmTower κ hm hi hΛ P)} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → (asmTower κ hm hi hΛ P).Obj}
    {x : IdxSet (asmTower κ hm hi hΛ P) ι} {k : ℕ}
    (h : (asmSmallKK hm hi hΛ P W).Small k (Block.Tree E (asmTower κ hm hi hΛ P) H I us pv x))
    (y : (asmTower κ hm hi hΛ P).El ((asmSmallKK hm hi hΛ P W).codeK h)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmallKK hm hi hΛ P W).codeK h) y v ↔
      W E H I us pv x ((asmSmallKK hm hi hΛ P W).codeKEquiv h y) v :=
  rel_mk hm hi hΛ _ _ _ y v

/-- The block interpretation of the assembly tower with these codes. -/
noncomputable abbrev asmIndKK (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) :
    IndInterp (asmTower κ hm hi hΛ P) :=
  structInterpK (asmSmallKK hm hi hΛ P W)

/-- **A model of every well-formed axiom-free environment.** -/
theorem asmKK_models_of_extension (W : TreeRelK (asmTower κ hm hi hΛ P) Λ) {ζ : Sigs}
    {E : Env ζ} (pre : E₀.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    (hE : EnvWF E) : ∃ H, Models (asmQuot hm hi hΛ P) (asmIndKK hm hi hΛ P W) E H :=
  (Models.nil (Q := asmQuot hm hi hΛ P) (Ind := asmIndKK hm hi hΛ P W)).extend pre hax hE

/-- **A model of every well-formed axiom-free extension of Metalean's `ClassicalEnv.E`.** -/
theorem asmKK_models_of_classical_extension (W : TreeRelK (asmTower κ hm hi hΛ P) Λ)
    {ζ : Sigs} {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models (asmQuot hm hi hΛ P) (asmIndKK hm hi hΛ P W) E H := by
  obtain ⟨_, hM⟩ := classical_model (Q := asmQuot hm hi hΛ P)
    (structInterpK_classical (asmSmallKK hm hi hΛ P W))
  exact hM.extend pre hax hE

end NaturalModel.Struct3.SK
