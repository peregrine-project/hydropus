import NaturalModel.LeanModel
import MetaleanExt.StructSemantics.SmallModel

/-!
# A structural interface for models of Lean's type theory

`LM.LeanModel` is a model of Lean's type theory in the category of types (Lean's `Type w`), given
by the universal properties of its formers, in the form of a natural model (Awodey) / category
with families with one universe polynomial per level (`NaturalModel.LeanModel`, which this
structure extends). Sort levels are natural numbers: level `0` is `Prop`, level `ℓ + 1` is
`Type ℓ`.

The fields, each a universal property in `Type`:

* **`Π`** (`pi`, `piEquiv`, from `ModelCore`): the dependent product; `piEquiv` is the bijection
  between elements of `pi A B` and sections of `B`. Landing in `Nat.imax`, so `Prop` is closed
  under `Π` along every level (impredicativity).
* **`Σ`, truncation, equality, finite enumerations** (`sig`, `trunc`, `eq`, `fin`, from
  `NaturalModel.LeanModel`): the dependent sum, the support (the image in the subobject
  classifier), the equaliser of two global elements, the coproduct of `n` copies of `1`.
* **`Ω`** (`omega`, `omega_spec`): `U 0` is the subobject classifier of `Type`: a code of level
  `0` is determined by whether it is inhabited, and every truth value has a code. Every code of
  level `0` decodes to a subsingleton (`prop_subsingleton`: proof irrelevance).
* **Universes by what they classify** (T. Streicher, *Universes in toposes*): the chain is a
  parameter of the model, the predicate `Small k` on types (the types of `Type k`). `Small k` is
  closed under subobjects (`small_ofInjective`), `Σ`, `1`, finite enumerations and indexed W-types
  with small shapes and positions (`small_iw`, at any index type, so large indices are covered);
  every decoding of a code of level `≤ k + 1` is small (`small_el`), and every small type has a
  code (`code`, `codeEquiv`). The universe code `univ k` decodes to the codes of level `k`
  (`univEquiv`), so `U (k + 1)` contains `Ω` (`small_omega`) and is closed under `Π`
  (`small_pi`), `Σ` and quotients (`small_quot`): these are derived.
* **Inductive types** (`W`, `sup`, `sup_good`, from `NaturalModel.LeanModel`): indexed W-types of
  polynomials whose constructor map is a good algebra, hence the initial algebra of the
  polynomial endofunctor (the fold computes on `sup` and is the only algebra map; `rec_unique`).
  Mutual blocks are one indexed family (the index carries the member).
* **Quotients** (`quot`, `quotEquiv`): the coequaliser of the relation; its universal property is
  `quotLiftEquiv` (maps out of the quotient are the maps out of the carrier that respect the
  relation).

No field mentions a set, a membership relation, a particular cardinal or a value of proofs.

`PiMono` says that the `Π`-codes that are not propositions are injective in their data, which
Metalean's untyped interpretation needs. It is not a universal property and not a field: it
holds in the models whose codes carry their construction (Metalean's tower model) and fails in
the plain set model (`Π`-sets with an empty fibre coincide). Every `LeanModel` has a tagged
model with the same elements in which it holds (`LM/Tagged.lean`), so the soundness theorems do
not assume it.
-/

namespace LM

universe w v u'

open Metalean.StructSemantics (PiData IW)

/-- **A model of Lean's type theory, by universal properties.** -/
structure LeanModel : Type (w + 1) extends NaturalModel.LeanModel.{w} where
  /-- `Ω`: the codes of level `0` are the truth values. -/
  omega : U 0 ≃ ULift.{w} Prop
  /-- A code of level `0` is inhabited exactly when its truth value holds. -/
  omega_spec : ∀ p : U 0, Nonempty (El p) ↔ (omega p).down
  /-- The universe chain: `Small k X` says that `X` is a type of `Type k`. -/
  Small : Nat → Type w → Prop
  /-- Decodings of codes of level `≤ k + 1` are small at `k`. -/
  small_el : ∀ {ℓ k : Nat}, ℓ ≤ k + 1 → ∀ A : U ℓ, Small k (El A)
  /-- Subobjects of small types are small. -/
  small_ofInjective : ∀ {k : Nat} {X Y : Type w} (f : X → Y), Function.Injective f →
    Small k Y → Small k X
  /-- Small types are closed under `Σ`. -/
  small_sigma : ∀ {k : Nat} {X : Type w} {Y : X → Type w}, Small k X → (∀ x, Small k (Y x)) →
    Small k (Σ x, Y x)
  /-- The terminal type is small. -/
  small_punit : ∀ k : Nat, Small k PUnit
  /-- Finite enumerations are small. -/
  small_fin : ∀ k n : Nat, Small k (ULift (Fin n))
  /-- Indexed W-types with small shapes and positions are small, at any index type. -/
  small_iw : ∀ {k : Nat} {X : Type w} {A : X → Type w} {B : (x : X) → A x → Type w}
    {src : (x : X) → (a : A x) → B x a → X}, (∀ x, Small k (A x)) → (∀ x a, Small k (B x a)) →
    ∀ x, Small k (IW A B src x)
  /-- The universe of level `k + 1` classifies the small types: the code of a small type. -/
  code : ∀ {k : Nat} {X : Type w}, Small k X → U (k + 1)
  /-- The code of a small type decodes to it. -/
  codeEquiv : ∀ {k : Nat} {X : Type w} (h : Small k X), El (code h) ≃ X

/-- The extension needed by Metalean's untyped interpretation: the `Π`-codes that are not
propositions are injective in their data. -/
structure LeanModel.PiMono (M : LeanModel.{w}) : Prop where
  pi_inj : ∀ d₁ d₂ : PiData M.U M.El, d₁.l₂ ≠ 0 → d₂.l₂ ≠ 0 →
    (⟨_, M.pi d₁.A d₁.B⟩ : Σ n, M.U n) = ⟨_, M.pi d₂.A d₂.B⟩ → d₁ = d₂

namespace LeanModel

variable (M : LeanModel.{w})

/-! ## `Π`: the dependent product -/

/-- The universal property of `Π` against a context `Γ`: maps into `El (pi A B)` are the
families of sections of `B` (exponential transpose). -/
def piHom (Γ : Sort u') {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') :
    (Γ → M.El (M.pi A B)) ≃ ((γ : Γ) → (x : M.El A) → M.El (B x)) where
  toFun f γ := M.piEquiv A B (f γ)
  invFun g γ := (M.piEquiv A B).symm (g γ)
  left_inv f := funext fun γ => (M.piEquiv A B).symm_apply_apply (f γ)
  right_inv g := funext fun γ => (M.piEquiv A B).apply_symm_apply (g γ)

/-- `piHom` is natural in the context. -/
theorem piHom_comp {Γ Δ : Sort u'} (σ : Δ → Γ) {ℓ ℓ' : Nat} (A : M.U ℓ)
    (B : M.El A → M.U ℓ') (f : Γ → M.El (M.pi A B)) :
    M.piHom Δ A B (f ∘ σ) = fun δ => M.piHom Γ A B f (σ δ) := rfl

/-- `β` and `η` for `Π`, strictly. -/
theorem pi_beta {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') (g : ∀ x, M.El (B x))
    (x : M.El A) : M.piEquiv A B ((M.piEquiv A B).symm g) x = g x := by
  rw [Equiv.apply_symm_apply]

theorem pi_eta {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ') (f : M.El (M.pi A B)) :
    (M.piEquiv A B).symm (fun x => M.piEquiv A B f x) = f :=
  (M.piEquiv A B).symm_apply_apply f

/-! ## `Ω`: the subobject classifier -/

/-- The code of a truth value. -/
def propCode (p : Prop) : M.U 0 := M.omega.symm ⟨p⟩

theorem propCode_iff (p : Prop) : Nonempty (M.El (M.propCode p)) ↔ p := by
  rw [M.omega_spec, propCode, Equiv.apply_symm_apply]

/-- `propext` for codes: a code of level `0` is determined by its inhabitation. -/
theorem prop_ext {p q : M.U 0} (h : Nonempty (M.El p) ↔ Nonempty (M.El q)) : p = q := by
  apply M.omega.injective
  apply ULift.ext
  exact propext ((M.omega_spec p).symm.trans (h.trans (M.omega_spec q)))

/-- Every code of level `0` is the code of its inhabitation. -/
theorem propCode_nonempty (p : M.U 0) : M.propCode (Nonempty (M.El p)) = p :=
  M.prop_ext ((M.propCode_iff _).trans Iff.rfl)

/-- **`Ω` classifies subsingletons**: a subsingleton type is the decoding of the code of its
inhabitation. -/
noncomputable def omegaClassify (X : Type w) [Subsingleton X] :
    M.El (M.propCode (Nonempty X)) ≃ X := by
  haveI := M.prop_subsingleton (M.propCode (Nonempty X))
  refine equivOfSubsingletonOfSubsingleton (fun x => Classical.choice ((M.propCode_iff _).mp ⟨x⟩))
    (fun x => Classical.choice ((M.propCode_iff _).mpr ⟨x⟩))

/-- The classifying code of a subsingleton is unique. -/
theorem omega_unique (X : Type w) (p : M.U 0) (e : M.El p ≃ X) :
    p = M.propCode (Nonempty X) :=
  M.prop_ext ((Equiv.nonempty_congr e).trans (M.propCode_iff _).symm)

/-! ## Universes: what they classify -/

/-- `Ω` is small at every level: the universe of level `k + 1` contains `Prop`. -/
theorem small_omega (k : Nat) : M.Small k (M.U 0) :=
  M.small_ofInjective (M.univEquiv 0).symm (M.univEquiv 0).symm.injective
    (M.small_el (Nat.succ_le_succ (Nat.zero_le k)) (M.univ 0))

/-- **Streicher's universe**: `U (k + 1)` classifies exactly the small types of level `k`. -/
theorem small_iff_code {k : Nat} (X : Type w) :
    M.Small k X ↔ ∃ A : M.U (k + 1), Nonempty (M.El A ≃ X) :=
  ⟨fun h => ⟨M.code h, ⟨M.codeEquiv h⟩⟩, fun ⟨A, ⟨e⟩⟩ =>
    M.small_ofInjective e.symm e.symm.injective (M.small_el le_rfl A)⟩

theorem small_of_equiv {k : Nat} {X Y : Type w} (e : X ≃ Y) (h : M.Small k Y) : M.Small k X :=
  M.small_ofInjective e e.injective h

/-- The universes are closed under `Π` (derived). -/
theorem small_pi {k : Nat} {X : Type w} {Y : X → Type w} (hX : M.Small k X)
    (hY : ∀ x, M.Small k (Y x)) : M.Small k (∀ x, Y x) := by
  let A := M.code hX
  let B : M.El A → M.U (k + 1) := fun a => M.code (hY (M.codeEquiv hX a))
  have h := M.small_el (le_of_eq (Metalean.StructSemantics.ModelCore.imax_self (k + 1)))
    (M.pi A B)
  refine M.small_of_equiv ?_ h
  refine Equiv.trans ?_ (M.piEquiv A B).symm
  refine (Equiv.piCongrLeft' _ (M.codeEquiv hX).symm).trans (Equiv.piCongrRight fun a => ?_)
  exact Equiv.trans (Equiv.cast (by simp)) (M.codeEquiv (hY (M.codeEquiv hX a))).symm

/-- The universe of level `k + 1` is small at `k + 1`. -/
theorem small_univ (k : Nat) : M.Small (k + 1) (M.U (k + 1)) :=
  M.small_of_equiv (M.univEquiv (k + 1)).symm (M.small_el le_rfl (M.univ (k + 1)))

/-! ## Quotients: the coequaliser -/

/-- The quotient map. -/
def quotMk {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → M.U 0) (a : M.El A) :
    M.El (M.quot A r) :=
  (M.quotEquiv A r).symm (Quot.mk _ a)

/-- The quotient map coequalises the relation (`Quot.sound`). -/
theorem quotMk_sound {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → M.U 0) {a b : M.El A}
    (h : M.El (r a b)) : M.quotMk A r a = M.quotMk A r b :=
  congrArg (M.quotEquiv A r).symm (Quot.sound ⟨h⟩)

/-- **The universal property of the quotient**: maps out of `quot A r` are the maps out of `A`
that respect `r`. -/
def quotLiftEquiv {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → M.U 0) (X : Sort u') :
    (M.El (M.quot A r) → X) ≃ {f : M.El A → X // ∀ a b, M.El (r a b) → f a = f b} where
  toFun g := ⟨fun a => g (M.quotMk A r a), fun _ _ h => congrArg g (M.quotMk_sound A r h)⟩
  invFun f q := Quot.lift f.1 (fun a b ⟨h⟩ => f.2 a b h) (M.quotEquiv A r q)
  left_inv g := by
    funext q
    obtain ⟨a, ha⟩ := Quot.exists_rep (M.quotEquiv A r q)
    have : q = M.quotMk A r a := by
      rw [quotMk, ha, Equiv.symm_apply_apply]
    subst this
    simp only [quotMk, Equiv.apply_symm_apply]
  right_inv f := by
    apply Subtype.ext
    funext a
    simp only [quotMk, Equiv.apply_symm_apply]

/-- The quotient is small when its carrier is (derived). -/
theorem small_quot {ℓ k : Nat} (hℓ : ℓ ≤ k + 1) (A : M.U ℓ) (r : M.El A → M.El A → M.U 0) :
    M.Small k (M.El (M.quot A r)) :=
  M.small_el hℓ _

/-! ## Inductive types: the initial algebras -/

/-- The fold out of a W-type: the unique algebra map. -/
theorem W_initial {k : Nat} (P : M.Poly k) {X : M.El P.I → Type v}
    (alg : ∀ {i : M.El P.I} (a : M.El (P.A i)), ((b : M.El (P.B i a)) → X (P.src i a b)) → X i) :
    (∀ {i : M.El P.I} (a : M.El (P.A i)) (f : (b : M.El (P.B i a)) → M.El (M.W P (P.src i a b))),
        NaturalModel.LeanModel.fold P alg (M.sup P a f) =
          alg a fun b => NaturalModel.LeanModel.fold P alg (f b)) ∧
      ∀ h : ∀ i, M.El (M.W P i) → X i,
        (∀ i (a : M.El (P.A i)) f, h i (M.sup P a f) = alg a fun b => h _ (f b)) →
          ∀ i x, h i x = NaturalModel.LeanModel.fold P alg x :=
  ⟨fun a f => NaturalModel.LeanModel.fold_sup P alg a f,
    fun h hh i x => NaturalModel.LeanModel.fold_unique P alg h hh i x⟩

end LeanModel

end LM
