import PolyFun.PFunctor.NaturalModel
import NaturalModel.Nested
import NaturalModel.ModelCore

/-!
# Models of Lean's type theory over `Type`

`LeanModel` is a natural model in the sense of Awodey (equivalently a category with families,
Dybjer) over `Type`, with the structure of Lean's type theory. Sort levels are natural numbers:
level `0` is `Prop`, level `ℓ + 1` is `Type ℓ`. A model has, for each level `ℓ`, a type of codes
`U ℓ` and a decoding `El : U ℓ → Type w`, which is PolyFun's universe polynomial
`NaturalModel.univPoly El` at that level. On it the model has:

* universes: a code `univ ℓ : U (ℓ + 1)` decoding to the codes of level `ℓ`;
* `Π`-types along every pair of levels, landing in `Nat.imax ℓ ℓ'` (Lean's `imax`), so `Prop` is
  closed under `Π` along every universe (impredicativity); at a fixed level this is PolyFun's
  `PiCodes`, equivalently a cartesian lens `piPoly El → univPoly El`;
* `Σ`-types landing in `max 1 ℓ ℓ'` (Lean's `PSigma`), PolyFun's `SigmaCodes` at a fixed level;
* `Prop`: every code of level `0` decodes to a subsingleton (definitional proof irrelevance);
* propositional truncation `trunc` (Lean's `Nonempty`);
* equality `eq A a b : U 0`, inhabited exactly when `a = b`;
* quotients `quot A r`, decoding to the quotient by the relation `r` (Lean's `Quot`; `Quot.sound`
  holds in every model, as in Lean, where it is a theorem of the quotient extension);
* finite enumerations `fin n : U 1` decoding to `Fin n`: the constructor tags of an inductive
  type, so that its shapes are `Σ c : fin n, fields c`;
* W-types of indexed polynomials (`IPoly`) at every level `k + 1`, with a constructor map `sup`
  that is a good algebra in PolyFun's sense (`IPFunctor.W.IsGood`: injective, with the induction
  principle). By PolyFun's `IPFunctor.W.equivOfGood` the decoding of a W-type is the indexed
  W-type of the decoded polynomial, so it is an initial algebra.

## Strict and propositional equalities

A model over `Type` interprets judgemental equality as equality of elements of `El A`; every
equation in this file is such an equation, hence strict. In particular the structure asks the
following strictly:

* `β` and `η` for `Π` and `Σ`: `piEquiv` and `sigEquiv` are equivalences, so both round trips are
  equations of elements;
* the decoding of a universe code: `univEquiv`;
* `ι` for W-types: the fold of `sup` is computed by an equation of elements;
* `ι` for quotients: the lift of a function to a quotient is computed on the class of an element
  through `quotEquiv`.

The propositional equality of the theory is `eq`. Since `eq_iff` identifies inhabitation of
`El (eq A a b)` with `a = b`, a model over `Type` validates equality reflection; this holds for
the set model and for models whose types are sets with structure (assemblies, reflexive graphs).

## What the core does not contain

The structure does not ask for Lean's axioms `propext` and `Classical.choice`. With them `Prop` has
at most two codes up to equality; the core structure does not force this, so that a realizability model, in which no program realises
`Classical.choice : Nonempty α → α`, can be an instance of the core.

Inductive predicates are not a field; they are the truncations of W-types: Lean's `Prop`-valued inductive
types eliminate only into `Prop` (outside syntactic subsingletons), and their induction principle
with `Prop` motives follows from that of the W-type.

Large indices (an index type of a level above the W-type) are not covered: in the set model their
W-types are not small for the given level.

## The core

`LeanModel` extends `Metalean.StructSemantics.ModelCore`, the fields it shares with Metalean's
`StructModel`: `U`, `El`, `univ`, `univEquiv`, `pi`, `piEquiv`, `prop_subsingleton`.
-/

namespace NaturalModel

universe w v u'

/-- An indexed polynomial with codes, for a W-type of level `k + 1`: an index code `I`, shape
codes `A i`, arity codes `B i a`, and the source index `src i a b` of each recursive position.
The codes may live at any level up to `k + 1`. -/
structure IPoly {U : Nat → Type w} (El : (ℓ : Nat) → U ℓ → Type w) (k : Nat) where
  /-- The level of the index code. -/
  lI : Nat
  /-- The level of the shape codes. -/
  lA : Nat
  /-- The level of the arity codes. -/
  lB : Nat
  hI : lI ≤ k + 1
  hA : lA ≤ k + 1
  hB : lB ≤ k + 1
  /-- The index code. -/
  I : U lI
  /-- The shapes at each index. -/
  A : El lI I → U lA
  /-- The recursive positions of a shape. -/
  B : (i : El lI I) → El lA (A i) → U lB
  /-- The index of the child at a recursive position. -/
  src : (i : El lI I) → (a : El lA (A i)) → El lB (B i a) → El lI I

namespace IPoly

variable {U : Nat → Type w} {El : (ℓ : Nat) → U ℓ → Type w} {k : Nat}

/-- The decoded polynomial: PolyFun's indexed polynomial endofunctor on `El I`. -/
def toIPF (P : IPoly El k) : IPFunctor.Endo.{w, w, w} (El P.lI P.I) where
  A i := El P.lA (P.A i)
  B i a := El P.lB (P.B i a)
  src := P.src

end IPoly

/-- **A model of Lean's type theory over `Type`.** See the module docstring for the fields and
for which equations are strict. -/
structure LeanModel : Type (w + 1) extends Metalean.StructSemantics.ModelCore.{w} where
  /-- `Σ`-types (`PSigma`). -/
  sig : {ℓ ℓ' : Nat} → (A : U ℓ) → (El A → U ℓ') → U (max 1 (max ℓ ℓ'))
  /-- `Σ`-types decode to dependent pairs, strictly (`η` for structures). -/
  sigEquiv : {ℓ ℓ' : Nat} → (A : U ℓ) → (B : El A → U ℓ') → El (sig A B) ≃ Σ x, El (B x)
  /-- Propositional truncation (`Nonempty`). -/
  trunc : {ℓ : Nat} → U ℓ → U 0
  trunc_iff : ∀ {ℓ : Nat} (A : U ℓ), Nonempty (El (trunc A)) ↔ Nonempty (El A)
  /-- Equality (`Eq`). -/
  eq : {ℓ : Nat} → (A : U ℓ) → El A → El A → U 0
  eq_iff : ∀ {ℓ : Nat} (A : U ℓ) (a b : El A), Nonempty (El (eq A a b)) ↔ a = b
  /-- Quotients (`Quot`). -/
  quot : {ℓ : Nat} → (A : U ℓ) → (El A → El A → U 0) → U ℓ
  /-- A quotient decodes to the quotient by the decoded relation. -/
  quotEquiv : ∀ {ℓ : Nat} (A : U ℓ) (r : El A → El A → U 0),
    El (quot A r) ≃ Quot fun a b => Nonempty (El (r a b))
  /-- Finite enumerations (`Fin n`), the constructor tags of inductive types. -/
  fin : Nat → U 1
  finEquiv : ∀ n : Nat, El (fin n) ≃ Fin n
  /-- W-types of indexed polynomials at level `k + 1`. -/
  W : {k : Nat} → (P : IPoly (fun ℓ (A : U ℓ) => El A) k) → El P.I → U (k + 1)
  /-- The constructor map of a W-type. -/
  sup : {k : Nat} → (P : IPoly (fun ℓ (A : U ℓ) => El A) k) → {i : El P.I} → (a : El (P.A i)) →
    ((b : El (P.B i a)) → El (W P (P.src i a b))) → El (W P i)
  /-- The constructor map is a good algebra: injective, with the induction principle. -/
  sup_good : ∀ {k : Nat} (P : IPoly (fun ℓ (A : U ℓ) => El A) k),
    IPFunctor.W.IsGood (P := P.toIPF) (X := fun i => El (W P i)) (sup P)

namespace LeanModel

variable (M : LeanModel.{w})

/-- The indexed polynomials of a model. -/
abbrev Poly (k : Nat) : Type w := IPoly (fun ℓ (A : M.U ℓ) => M.El A) k

/-! ## Universe polynomials and PolyFun's natural model -/

/-- The universe polynomial of level `ℓ` (`ModelCore.poly`). -/
abbrev poly (ℓ : Nat) : PFunctor.{w, w} := M.toModelCore.poly ℓ

/-- Transport of a code along an equality of levels (`ModelCore.castU`). -/
def castU {ℓ ℓ' : Nat} (h : ℓ = ℓ') (A : M.U ℓ) : M.U ℓ' := M.toModelCore.castU h A

/-- Transport along an equality of levels does not change the decoding (`ModelCore.elCast`). -/
def elCast {ℓ ℓ' : Nat} (h : ℓ = ℓ') (A : M.U ℓ) : M.El (M.castU h A) ≃ M.El A :=
  M.toModelCore.elCast h A

theorem imax_self (ℓ : Nat) : Nat.imax ℓ ℓ = ℓ := Metalean.StructSemantics.ModelCore.imax_self ℓ

/-- At every level the `Π`-structure is PolyFun's `PiCodes` (`ModelCore.piCodes`). -/
def piCodes (ℓ : Nat) : PFunctor.NaturalModel.PiCodes (M.El (ℓ := ℓ)) :=
  M.toModelCore.piCodes ℓ

/-- The cartesian lens `piPoly El → univPoly El` of the `Π`-structure at level `ℓ`
(`ModelCore.piStructure`). -/
def piStructure (ℓ : Nat) : PFunctor.NaturalModel.PiStructure (M.El (ℓ := ℓ)) :=
  M.toModelCore.piStructure ℓ

/-- The `Π`-codes of a `LeanModel` factor through the natural model of its core: they are the
`Π`-codes of the `Π`-structure of `M.toModelCore.toNaturalModel`. -/
theorem piCodes_eq_toNaturalModel (ℓ : Nat) :
    M.piCodes ℓ =
      (PFunctor.NaturalModel.piCodesEquiv _).symm (M.toModelCore.toNaturalModel.pi ℓ) :=
  NaturalModel.piCodes_eq_toNaturalModel M.toModelCore ℓ

/-- The `Π`-structure of a `LeanModel` is that of the natural model of its core. -/
theorem piStructure_eq_toNaturalModel (ℓ : Nat) :
    M.piStructure ℓ = M.toModelCore.toNaturalModel.pi ℓ :=
  rfl

/-! ## W-types are initial algebras -/

section W

variable {M} {k : Nat} (P : M.Poly k)

/-- The decoding of a W-type is PolyFun's indexed W-type of the decoded polynomial. -/
noncomputable def equivW (i : M.El P.I) : M.El (M.W P i) ≃ IPFunctor.W P.toIPF i :=
  (IPFunctor.W.equivOfGood (M.sup_good P) i).symm

theorem equivW_sup {i : M.El P.I} (a : M.El (P.A i))
    (f : (b : M.El (P.B i a)) → M.El (M.W P (P.src i a b))) :
    equivW P i (M.sup P a f) = .mk (P := P.toIPF) a fun b => equivW P _ (f b) := by
  rw [equivW, Equiv.symm_apply_eq]
  show M.sup P a f = M.sup P a fun b =>
    IPFunctor.W.fold (X := fun i => M.El (M.W P i)) (M.sup P) (equivW P _ (f b))
  congr 1
  funext b
  exact ((equivW P _).symm_apply_apply (f b)).symm

variable {X : M.El P.I → Sort u'}

/-- The fold of a W-type into an algebra on a family of types. -/
noncomputable def fold {X : M.El P.I → Type v}
    (alg : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i)
    {i : M.El P.I} (x : M.El (M.W P i)) : X i :=
  IPFunctor.W.fold (P := P.toIPF) alg (equivW P i x)

/-- **`ι` for W-types**, strictly: the fold of `sup a f` is the algebra at the folds of the
children. -/
theorem fold_sup {X : M.El P.I → Type v}
    (alg : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i)
    {i : M.El P.I} (a : M.El (P.A i)) (f : (b : M.El (P.B i a)) → M.El (M.W P (P.src i a b))) :
    fold P alg (M.sup P a f) = alg a fun b => fold P alg (f b) := by
  unfold fold
  rw [equivW_sup]
  rfl

/-- A good algebra on a family of types for the decoded polynomial is isomorphic to the W-type
of the model, compatibly with the constructors (`goodAlgEquiv_mk`). -/
noncomputable def goodAlgEquiv {X : M.El P.I → Type v}
    {mk : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i}
    (h : IPFunctor.W.IsGood (P := P.toIPF) (X := X) mk) (i : M.El P.I) :
    X i ≃ M.El (M.W P i) :=
  (IPFunctor.W.equivOfGood h i).symm.trans (equivW P i).symm

theorem goodAlgEquiv_mk {X : M.El P.I → Type v}
    {mk : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i}
    (h : IPFunctor.W.IsGood (P := P.toIPF) (X := X) mk) {i : M.El P.I} (a : M.El (P.A i))
    (f : (b : M.El (P.B i a)) → X (P.src i a b)) :
    goodAlgEquiv P h i (mk a f) = M.sup P a fun b => goodAlgEquiv P h _ (f b) := by
  apply (equivW P i).injective
  rw [equivW_sup]
  have hL : ∀ j (x : X j), equivW P j (goodAlgEquiv P h j x) =
      (IPFunctor.W.equivOfGood h j).symm x := fun j x => Equiv.apply_symm_apply _ _
  refine (hL i _).trans ?_
  refine ((IPFunctor.W.equivOfGood h i).symm_apply_eq).mpr ?_
  refine Eq.trans ?_ (congrArg (fun g => (IPFunctor.W.equivOfGood h i)
    (IPFunctor.W.mk (P := P.toIPF) a g)) (funext fun b => (hL _ (f b)).symm))
  exact congrArg (mk a) (funext fun b =>
    ((IPFunctor.W.equivOfGood h _).apply_symm_apply (f b)).symm)

/-- **Initiality, dependent form**: two dependent functions out of a W-type satisfying the same
`ι`-equations agree. -/
theorem rec_unique {Mot : ∀ i, M.El (M.W P i) → Sort u'}
    (minor : ∀ {i : M.El P.I} (a : M.El (P.A i)) (f : (b : M.El (P.B i a)) → M.El (M.W P (P.src i a b))),
      (∀ b, Mot _ (f b)) → Mot i (M.sup P a f))
    {fX gX : ∀ i x, Mot i x}
    (hf : ∀ i a f, fX i (M.sup P a f) = minor a f fun b => fX _ (f b))
    (hg : ∀ i a f, gX i (M.sup P a f) = minor a f fun b => gX _ (f b)) (i : M.El P.I)
    (x : M.El (M.W P i)) : fX i x = gX i x :=
  IPFunctor.W.rec_unique (P := P.toIPF) (X := fun i => M.El (M.W P i)) (mk := M.sup P)
    minor (M.sup_good P) hf hg i x

/-- **Initiality**: the fold is the unique map out of a W-type satisfying the `ι`-equations. -/
theorem fold_unique {X : M.El P.I → Type v}
    (alg : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i)
    (h : ∀ i, M.El (M.W P i) → X i)
    (hh : ∀ i (a : M.El (P.A i)) f, h i (M.sup P a f) = alg a fun b => h _ (f b))
    (i : M.El P.I) (x : M.El (M.W P i)) : h i x = fold P alg x :=
  rec_unique P (Mot := fun i _ => X i) (fun a _ ih => alg a ih) hh
    (fun _ a f => fold_sup P alg a f) i x

/-- The induction principle of a W-type with `Prop` motives. -/
theorem W_ind (C : ∀ i, M.El (M.W P i) → Prop)
    (h : ∀ i (a : M.El (P.A i)) f, (∀ b, C _ (f b)) → C i (M.sup P a f)) (i : M.El P.I)
    (x : M.El (M.W P i)) : C i x :=
  (M.sup_good P).ind C h i x

end W

/-! ## Initiality in cover form

The induction principle of a W-type, stated for an algebra presented by a constructor map
`ctor : S → X` and the children `child s j` of each constructor value. Metalean's set model
gives its inductive denotations in this form: every element is a constructor value (`ind_cover`)
and the induction is on the rank of sets. Uniqueness of structurally recursive definitions is a
consequence of this initiality alone (`unique_of_coverInd`). -/

/-- Initiality in cover form: the induction principle with respect to `ctor` and `child`. -/
def CoverInd {X : Sort u'} {S : Sort v} {J : S → Sort w} (ctor : S → X) (child : ∀ s, J s → X) :
    Prop :=
  ∀ C : X → Prop, (∀ s, (∀ j, C (child s j)) → C (ctor s)) → ∀ x, C x

/-- Uniqueness from initiality in cover form: dependent functions with the same clauses agree. -/
theorem unique_of_coverInd {X : Sort u'} {S : Sort v} {J : S → Sort w} {ctor : S → X}
    {child : ∀ s, J s → X} (hind : CoverInd ctor child) {Y : X → Sort*}
    (minor : ∀ s, (∀ j, Y (child s j)) → Y (ctor s)) {f g : ∀ x, Y x}
    (hf : ∀ s, f (ctor s) = minor s fun j => f (child s j))
    (hg : ∀ s, g (ctor s) = minor s fun j => g (child s j)) (x : X) : f x = g x :=
  hind (fun x => f x = g x)
    (fun s ih => (hf s).trans ((congrArg (minor s) (funext ih)).trans (hg s).symm)) x

/-- Initiality in cover form relative to predicates: `T` on the carrier (for instance a typing
judgement on valuations) and `D` on the constructor data. -/
def CoverIndOn {X : Sort u'} {S : Sort v} {J : S → Sort w} (T : X → Prop) (D : S → Prop)
    (ctor : S → X) (child : ∀ s, J s → X) : Prop :=
  ∀ C : X → Prop, (∀ s, D s → (∀ j, C (child s j)) → C (ctor s)) → ∀ x, T x → C x

theorem coverInd_iff {X : Sort u'} {S : Sort v} {J : S → Sort w} (ctor : S → X)
    (child : ∀ s, J s → X) :
    CoverInd ctor child ↔ CoverIndOn (fun _ => True) (fun _ => True) ctor child :=
  ⟨fun h C hC x _ => h C (fun s => hC s trivial) x,
    fun h C hC x => h C (fun s _ => hC s) x trivial⟩

/-- Uniqueness from initiality in cover form relative to predicates. -/
theorem unique_of_coverIndOn {X : Sort u'} {S : Sort v} {J : S → Sort w} {T : X → Prop}
    {D : S → Prop} {ctor : S → X} {child : ∀ s, J s → X} (hind : CoverIndOn T D ctor child)
    {Y : X → Sort*} (minor : ∀ s, (∀ j, Y (child s j)) → Y (ctor s)) {f g : ∀ x, Y x}
    (hf : ∀ s, D s → f (ctor s) = minor s fun j => f (child s j))
    (hg : ∀ s, D s → g (ctor s) = minor s fun j => g (child s j)) (x : X) (hx : T x) :
    f x = g x :=
  hind (fun x => f x = g x)
    (fun s hs ih => (hf s hs).trans ((congrArg (minor s) (funext ih)).trans (hg s hs).symm)) x hx

/-- The W-types of a model are initial in cover form, with constructor values `sup a f`. -/
theorem W_coverInd {k : Nat} (P : M.Poly k) :
    CoverInd (X := Σ i, M.El (M.W P i))
      (S := Σ (i : M.El P.I) (a : M.El (P.A i)),
        (b : M.El (P.B i a)) → M.El (M.W P (P.src i a b)))
      (J := fun s => M.El (P.B s.1 s.2.1))
      (fun s => ⟨s.1, M.sup P s.2.1 s.2.2⟩) (fun s b => ⟨_, s.2.2 b⟩) := by
  intro C h x
  obtain ⟨i, x⟩ := x
  exact W_ind P (fun i x => C ⟨i, x⟩) (fun i a f ih => h ⟨i, a, f⟩ ih) i x

/-! ## Derived codes -/

/-- `Π` into `Prop`, landing in `Prop` (impredicativity; `ModelCore.piProp`). -/
def piProp {ℓ : Nat} (A : M.U ℓ) (B : M.El A → M.U 0) : M.U 0 := M.toModelCore.piProp A B

/-- Inductive predicates: the truncation of a W-type. -/
def indPred {k : Nat} (P : M.Poly k) (i : M.El P.I) : M.U 0 := M.trunc (M.W P i)

/-- The induction principle of an inductive predicate with `Prop` motives on the index. -/
theorem indPred_ind {k : Nat} (P : M.Poly k) (C : M.El P.I → Prop)
    (h : ∀ i (a : M.El (P.A i)), (∀ b, C (P.src i a b)) → C i) (i : M.El P.I)
    (hi : M.El (M.indPred P i)) : C i := by
  obtain ⟨x⟩ := (M.trunc_iff _).mp ⟨hi⟩
  exact W_ind P (fun i _ => C i) (fun i a _ ih => h i a ih) i x

noncomputable def indPred_intro {k : Nat} (P : M.Poly k) {i : M.El P.I} (a : M.El (P.A i))
    (f : (b : M.El (P.B i a)) → M.El (M.indPred P (P.src i a b))) : M.El (M.indPred P i) := by
  refine Classical.choice ((M.trunc_iff _).mpr ⟨M.sup P a fun b => ?_⟩)
  exact Classical.choice ((M.trunc_iff _).mp ⟨f b⟩)

/-- `Quot.sound` in every model. -/
theorem quot_sound {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → M.U 0) {a b : M.El A}
    (h : M.El (r a b)) :
    (M.quotEquiv A r).symm (Quot.mk _ a) = (M.quotEquiv A r).symm (Quot.mk _ b) :=
  congrArg _ (Quot.sound ⟨h⟩)

/-! ## Lean's axioms as an extension -/

/-- Lean's axioms `propext` and `Classical.choice` (`Quot.sound` holds in every model). -/
structure Classical : Prop where
  /-- Propositional extensionality: equivalent propositions have equal codes. -/
  propext : ∀ p q : M.U 0, (Nonempty (M.El p) ↔ Nonempty (M.El q)) → p = q
  /-- Choice: an element of `Nonempty A → A` for every type `A`. -/
  choice : ∀ {ℓ : Nat} (A : M.U ℓ), Nonempty (M.El (M.pi (M.trunc A) fun _ => A))

/-- With Lean's axioms `Prop` is two-valued: among three propositions two are equal. -/
theorem Classical.twoValued {M : LeanModel.{w}} (hM : M.Classical) (p q r : M.U 0) :
    p = q ∨ q = r ∨ p = r := by
  classical
  have key := hM.propext
  by_cases hp : Nonempty (M.El p) <;> by_cases hq : Nonempty (M.El q) <;>
    by_cases hr : Nonempty (M.El r)
  · exact Or.inl (key p q (iff_of_true hp hq))
  · exact Or.inl (key p q (iff_of_true hp hq))
  · exact Or.inr (Or.inr (key p r (iff_of_true hp hr)))
  · exact Or.inr (Or.inl (key q r (iff_of_false hq hr)))
  · exact Or.inr (Or.inl (key q r (iff_of_true hq hr)))
  · exact Or.inr (Or.inr (key p r (iff_of_false hp hr)))
  · exact Or.inl (key p q (iff_of_false hp hq))
  · exact Or.inl (key p q (iff_of_false hp hq))

end LeanModel

end NaturalModel
