import NaturalModel.AsmEnc
import NaturalModel.SetModel
import NaturalModel.RealFund

/-!
# The assembly model over λ□

`asmModel ρ : LeanModel`: a code of level `ℓ` is a set-model code `car : SU ℓ` together with a
realizer relation `rel : SEl car → LBTerm → Prop` (`AU ℓ`). The relation is part of the code, so two types with the same set-model denotation and
different realizers (`True` and `True → True`) are different codes.

## Choice of the carrier

A code decodes to the whole set-model carrier, `El c = SEl c.car`, not to its realised elements.
With the realised elements as carrier the `Π`-field cannot be an equivalence: `piEquiv` must
identify `El (pi A B)` with all dependent functions `∀ x : El A, El (B x)`, while the realised
elements of a `Π`-code are the functions tracked by a λ□ term, and a function between realised
elements need not be tracked. Realizability is therefore a predicate on the carrier (the relation
of the code); the soundness theorem for the model states that the interpretation of a term is
realised by the erasure of the term. Every `LeanModel` field then holds strictly, with the set
model's equivalences (all fields except `univEquiv` are the set model's on the carriers).

## Universes

The universe code `univ ℓ` must decode to the codes `AU ℓ` (`univEquiv`), which carry relations.
Its carrier is therefore not `S_ ℓ` but the set `V ℓ ∈ S_ (ℓ + 1)` of the codes encoded as sets:
`encode (A, R) = (A, {(x, ⌜v⌝) | R x v})`, with `⌜v⌝ = tset v` the numeral of an injective
coding of λ□ terms (`AsmEnc.lean`). The relation of a universe code is `v = □`: a type is
realised by `□`.

## Realizers

* `Π` (Kleene): `v` realises `f` when for every argument `x` realised by `vx`, `v · vx` evaluates
  and each result realises `f x` (`Comp`).
* `Σ`: `pairV v₁ v₂` with realised components.
* equality: every term.
* truncation: every term, when some element of the type is realised.
* quotients: the realizers of a representative.
* finite enumerations, universes: `□`.
* W-types: the inductive relation `WRel` of node values `nodeV va vk`, with `va` realising the
  shape and `vk` realising the children (`Π`-realizability into the W-type).

## The forgetful map

`car` on codes and the identity on elements (`El c = setModel.El c.car`). It commutes strictly
with `Π`, `Σ`, truncation, equality, quotients, finite enumerations and W-types (`forget_pi`,
`forget_sig` and so on, all `rfl`). At the universe it is the lax map `forgetUniv : El (univ ℓ) → setModel.El
(setModel.univ ℓ)`, `c ↦ c.car`: the carrier of `univ ℓ` is `V ℓ`, not `S_ ℓ`, since a code of
the assembly model carries more than its carrier.
-/

namespace NaturalModel.Asm

open ZFSet NaturalModel.SetModel EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A code of the assembly model: a set-model code and a realizer relation. -/
structure AU (ℓ : Nat) : Type (u + 1) where
  car : SU.{u} ℓ
  rel : SEl car → LBTerm → Prop

/-- The decoding: the set-model carrier. -/
abbrev AEl {ℓ : Nat} (c : AU.{u} ℓ) : Type (u + 1) := SEl c.car

/-! ## Codes as sets -/

section Enc

/-- The set of pairs `(x, ⌜v⌝)` with `R x v`. -/
noncomputable def relSet {ℓ : Nat} (A : SU.{u} ℓ) (R : SEl A → LBTerm → Prop) : ZFSet.{u} :=
  (prod A.1 Lam).sep fun p => ∃ x : SEl A, ∃ v, R x v ∧ p = pair x.1 (tset v)

theorem mem_relSet {ℓ : Nat} {A : SU.{u} ℓ} {R : SEl A → LBTerm → Prop} (x : SEl A)
    (v : LBTerm) : pair x.1 (tset v) ∈ relSet A R ↔ R x v := by
  constructor
  · intro h
    obtain ⟨_, x', v', hR, he⟩ := mem_sep.mp h
    obtain ⟨h1, h2⟩ := pair_inj.mp he
    have hx : x = x' := Subtype.ext h1
    have hv : v = v' := tset_injective h2
    subst hx hv
    exact hR
  · intro h
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨x.2, tset_mem_Lam v⟩, x, v, h, rfl⟩

/-- The set encoding a code. -/
noncomputable def encode {ℓ : Nat} (c : AU.{u} ℓ) : ZFSet.{u} :=
  pair c.car.1 (relSet c.car c.rel)

theorem encode_injective {ℓ : Nat} : Function.Injective (encode.{u} (ℓ := ℓ)) := by
  rintro ⟨A, R⟩ ⟨A', R'⟩ h
  obtain ⟨h1, h2⟩ := pair_inj.mp h
  have hA : A = A' := Subtype.ext h1
  subst hA
  have hR : R = R' := funext fun x => funext fun v => propext <| by
    rw [← mem_relSet (R := R), ← mem_relSet (R := R')]
    exact Iff.of_eq (congrArg (fun s => pair x.1 (tset v) ∈ s) h2)
  subst hR
  rfl

/-- The set of the codes of level `ℓ`. -/
noncomputable def V (ℓ : Nat) : ZFSet.{u} :=
  (prod (S_ ℓ) (powerset (prod (⋃₀ S_ ℓ) Lam))).sep fun c => ∃ a : AU.{u} ℓ, c = encode a

theorem encode_mem {ℓ : Nat} (a : AU.{u} ℓ) : encode a ∈ V.{u} ℓ := by
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a.car.2, mem_powerset.mpr fun z hz => ?_⟩, a, rfl⟩
  have hz' := sep_subset hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hz'
  exact pair_mem_prod.mpr ⟨mem_sUnion.mpr ⟨a.car.1, a.car.2, hx⟩, hy⟩

theorem V_mem (ℓ : Nat) : V.{u} ℓ ∈ S_ (ℓ + 1) := by
  show V.{u} ℓ ∈ U_ ℓ
  have hS : S_ ℓ ∈ U_ ℓ := sort_mem_succ.{u} ℓ
  exact sep_mem_type (prod_mem_type hS (powerset_mem_type
    (prod_mem_type (sUnion_mem_type hS) (Lam_mem_type ℓ))))

/-- The members of `V ℓ` are the codes. -/
noncomputable def VEquiv (ℓ : Nat) : ↥(V.{u} ℓ) ≃ AU.{u} ℓ where
  toFun z := Classical.choose (mem_sep.mp z.2).2
  invFun a := ⟨encode a, encode_mem a⟩
  left_inv z := Subtype.ext (Classical.choose_spec (mem_sep.mp z.2).2).symm
  right_inv a := encode_injective
    (Classical.choose_spec (mem_sep.mp (encode_mem a)).2).symm

end Enc

/-! ## The type formers -/

variable (ρ : RParams)

/-- `t` evaluates, and every result is a closed final value realising `x` in `c`. -/
def Comp {ℓ : Nat} (c : AU.{u} ℓ) (x : AEl c) (t : LBTerm) : Prop :=
  (∃ w, Ev ρ t w) ∧ ∀ w, Ev ρ t w → Final ρ w ∧ closedn 0 w = true ∧ c.rel x w

/-- The universe code: the codes of level `ℓ`, realised by `□`. -/
noncomputable def auniv (ℓ : Nat) : AU.{u} (ℓ + 1) := ⟨⟨V ℓ, V_mem ℓ⟩, fun _ v => v = .box⟩

/-- `Π`-codes, with Kleene realizability: a realizer is a closed final value which, applied to
a closed final realizer of an argument, evaluates, and every result is a closed final realizer
of the value (the restriction to closed final values is what the `λ` case of the soundness
theorem needs: β-reduction with a value argument). -/
noncomputable def api {ℓ ℓ' : Nat} (A : AU.{u} ℓ) (B : AEl A → AU.{u} ℓ') :
    AU.{u} (Nat.imax ℓ ℓ') where
  car := spi A.car fun x => (B x).car
  rel f v := Final ρ v ∧ closedn 0 v = true ∧ ∀ x vx, Final ρ vx → closedn 0 vx = true →
    A.rel x vx → Comp ρ (B x) (spiEquiv A.car (fun x => (B x).car) f x) (.app v vx)

/-- `Σ`-codes: pair values with realised components. -/
noncomputable def asig {ℓ ℓ' : Nat} (A : AU.{u} ℓ) (B : AEl A → AU.{u} ℓ') :
    AU.{u} (max 1 (max ℓ ℓ')) where
  car := ssig A.car fun x => (B x).car
  rel z v := ∃ v₁ v₂, v = ρ.pairV v₁ v₂ ∧
    A.rel (ssigEquiv A.car (fun x => (B x).car) z).1 v₁ ∧
    (B _).rel (ssigEquiv A.car (fun x => (B x).car) z).2 v₂

/-- Truncation: every term, when some element is realised. -/
noncomputable def atrunc {ℓ : Nat} (A : AU.{u} ℓ) : AU.{u} 0 where
  car := strunc A.car
  rel _ _ := ∃ x w, A.rel x w

/-- Equality: every term. -/
noncomputable def aeq {ℓ : Nat} (A : AU.{u} ℓ) (a b : AEl A) : AU.{u} 0 where
  car := seq A.car a b
  rel _ _ := True

/-- Quotients: the realizers of a representative. -/
noncomputable def aquot {ℓ : Nat} (A : AU.{u} ℓ) (r : AEl A → AEl A → AU.{u} 0) : AU.{u} ℓ where
  car := squot A.car fun a b => (r a b).car
  rel q v := ∃ a, squotEquiv A.car (fun a b => (r a b).car) q = Quot.mk _ a ∧ A.rel a v

/-- Finite enumerations, realised by `□`. -/
noncomputable def afin (n : Nat) : AU.{u} 1 := ⟨sfin n, fun _ v => v = .box⟩

/-- The indexed polynomials of the assembly model. -/
abbrev APoly (k : Nat) := IPoly (fun ℓ (A : AU.{u} ℓ) => AEl A) k

/-- The polynomial of the carriers. -/
def carP {k : Nat} (P : APoly.{u} k) : IPoly (fun ℓ (A : SU.{u} ℓ) => SEl A) k where
  lI := P.lI
  lA := P.lA
  lB := P.lB
  hI := P.hI
  hA := P.hA
  hB := P.hB
  I := P.I.car
  A i := (P.A i).car
  B i a := (P.B i a).car
  src := P.src

/-- The realizability relation of a W-type: node values `nodeV va vk` with `va` realising the
shape and `vk` realising the children. -/
inductive WRel {k : Nat} (P : APoly.{u} k) : (i : AEl P.I) → SEl (sW (carP P) i) → LBTerm → Prop
  | sup {i : AEl P.I} {a : AEl (P.A i)}
      (f : (b : AEl (P.B i a)) → SEl (sW (carP P) (P.src i a b))) (va vk : LBTerm)
      (ha : (P.A i).rel a va)
      (hex : ∀ b vb, (P.B i a).rel b vb → ∃ w, Ev ρ (.app vk vb) w)
      (hk : ∀ b vb, (P.B i a).rel b vb → ∀ w, Ev ρ (.app vk vb) w →
        WRel P (P.src i a b) (f b) w) :
      WRel P i (ssup (carP P) a f) (ρ.nodeV va vk)

/-- W-type codes. -/
noncomputable def aW {k : Nat} (P : APoly.{u} k) (i : AEl P.I) : AU.{u} (k + 1) :=
  ⟨sW (carP P) i, WRel ρ P i⟩

/-- **The assembly model.**
The model assumes exactly a tower of universes: its universes `S_ ℓ` rest on Metalean's axiom
`Cardinal.exists_inaccessibles`. -/
noncomputable def asmModel : LeanModel.{u + 1} where
  U := AU.{u}
  El A := AEl A
  univ := auniv
  univEquiv := VEquiv
  pi := api ρ
  piEquiv A B := spiEquiv A.car fun x => (B x).car
  sig := asig ρ
  sigEquiv A B := ssigEquiv A.car fun x => (B x).car
  prop_subsingleton p := sprop_subsingleton p.car
  trunc := atrunc
  trunc_iff A := strunc_iff A.car
  eq := aeq
  eq_iff A := seq_iff A.car
  quot := aquot
  quotEquiv A r := squotEquiv A.car fun a b => (r a b).car
  fin := afin
  finEquiv := sfinEquiv
  W := aW ρ
  sup P := ssup (carP P)
  sup_good P := ssup_good (carP P)

/-! ## The forgetful map to the set model -/

/-- The forgetful map on codes. -/
def forget {ℓ : Nat} (c : (asmModel.{u} ρ).U ℓ) : setModel.{u}.U ℓ := c.car

/-- On elements the forgetful map is the identity. -/
theorem forget_El {ℓ : Nat} (c : (asmModel.{u} ρ).U ℓ) :
    (asmModel.{u} ρ).El c = setModel.{u}.El (forget ρ c) := rfl

theorem forget_pi {ℓ ℓ' : Nat} (A : (asmModel.{u} ρ).U ℓ) (B : (asmModel ρ).El A → (asmModel ρ).U ℓ') :
    forget ρ ((asmModel ρ).pi A B) = setModel.pi (forget ρ A) fun x => forget ρ (B x) := rfl

theorem forget_piEquiv {ℓ ℓ' : Nat} (A : (asmModel.{u} ρ).U ℓ)
    (B : (asmModel ρ).El A → (asmModel ρ).U ℓ') (f : (asmModel ρ).El ((asmModel ρ).pi A B)) :
    (asmModel ρ).piEquiv A B f = setModel.piEquiv (forget ρ A) (fun x => forget ρ (B x)) f := rfl

theorem forget_sig {ℓ ℓ' : Nat} (A : (asmModel.{u} ρ).U ℓ)
    (B : (asmModel ρ).El A → (asmModel ρ).U ℓ') :
    forget ρ ((asmModel ρ).sig A B) = setModel.sig (forget ρ A) fun x => forget ρ (B x) := rfl

theorem forget_sigEquiv {ℓ ℓ' : Nat} (A : (asmModel.{u} ρ).U ℓ)
    (B : (asmModel ρ).El A → (asmModel ρ).U ℓ') (z : (asmModel ρ).El ((asmModel ρ).sig A B)) :
    (asmModel ρ).sigEquiv A B z = setModel.sigEquiv (forget ρ A) (fun x => forget ρ (B x)) z :=
  rfl

theorem forget_trunc {ℓ : Nat} (A : (asmModel.{u} ρ).U ℓ) :
    forget ρ ((asmModel ρ).trunc A) = setModel.trunc (forget ρ A) := rfl

theorem forget_eq {ℓ : Nat} (A : (asmModel.{u} ρ).U ℓ) (a b : (asmModel ρ).El A) :
    forget ρ ((asmModel ρ).eq A a b) = setModel.eq (forget ρ A) a b := rfl

theorem forget_quot {ℓ : Nat} (A : (asmModel.{u} ρ).U ℓ)
    (r : (asmModel ρ).El A → (asmModel ρ).El A → (asmModel ρ).U 0) :
    forget ρ ((asmModel ρ).quot A r) = setModel.quot (forget ρ A) fun a b => forget ρ (r a b) :=
  rfl

theorem forget_quotEquiv {ℓ : Nat} (A : (asmModel.{u} ρ).U ℓ)
    (r : (asmModel ρ).El A → (asmModel ρ).El A → (asmModel ρ).U 0)
    (q : (asmModel ρ).El ((asmModel ρ).quot A r)) :
    (asmModel ρ).quotEquiv A r q =
      setModel.quotEquiv (forget ρ A) (fun a b => forget ρ (r a b)) q := rfl

theorem forget_fin (n : Nat) : forget ρ ((asmModel.{u} ρ).fin n) = setModel.fin n := rfl

/-- The forgetful map on polynomials. -/
def forgetP {k : Nat} (P : (asmModel.{u} ρ).Poly k) : setModel.{u}.Poly k := carP P

theorem forget_W {k : Nat} (P : (asmModel.{u} ρ).Poly k) (i : (asmModel ρ).El P.I) :
    forget ρ ((asmModel ρ).W P i) = setModel.W (forgetP ρ P) i := rfl

theorem forget_sup {k : Nat} (P : (asmModel.{u} ρ).Poly k) {i : (asmModel ρ).El P.I}
    (a : (asmModel ρ).El (P.A i))
    (f : (b : (asmModel ρ).El (P.B i a)) → (asmModel ρ).El ((asmModel ρ).W P (P.src i a b))) :
    (asmModel ρ).sup P a f = setModel.sup (forgetP ρ P) a f := rfl

/-- At the universe the forgetful map is lax: an element of `univ ℓ` (a code) is sent to its
carrier, an element of the set model's universe. -/
noncomputable def forgetUniv (ℓ : Nat) (c : (asmModel.{u} ρ).El ((asmModel ρ).univ ℓ)) :
    setModel.{u}.El (setModel.univ ℓ) :=
  forget ρ ((asmModel ρ).univEquiv ℓ c)

theorem forgetUniv_spec (ℓ : Nat) (c : (asmModel.{u} ρ).El ((asmModel ρ).univ ℓ)) :
    setModel.univEquiv ℓ (forgetUniv ρ ℓ c) = forget ρ ((asmModel ρ).univEquiv ℓ c) := rfl

/-- Codes are not determined by their carriers: two codes of `Fin 1` that differ in their
relation. -/
theorem codes_ne : (⟨sfin 1, fun _ _ => True⟩ : AU.{u} 1) ≠ ⟨sfin 1, fun _ _ => False⟩ := by
  intro h
  have h' := congrArg (fun c : AU.{u} 1 => ∃ x : AEl c, ∃ v, c.rel x v) h
  obtain ⟨_, _, hf⟩ := Eq.mp h' ⟨(sfinEquiv 1).symm 0, .box, trivial⟩
  exact hf

/-! ## Realizability facts -/

/-- Realised elements. -/
def Realised {ℓ : Nat} (c : AU.{u} ℓ) (x : AEl c) : Prop := ∃ v, c.rel x v

/-- Application of realizers: a realizer of `f` applied to a realizer of `x` computes a realizer
of `f x`. -/
theorem api_app {ℓ ℓ' : Nat} {A : AU.{u} ℓ} {B : AEl A → AU.{u} ℓ'} {f : AEl (api ρ A B)}
    {v : LBTerm} (hf : (api ρ A B).rel f v) {x : AEl A} {vx : LBTerm} (hx : A.rel x vx) :
    Final ρ vx → closedn 0 vx = true →
    Comp ρ (B x) (spiEquiv A.car (fun x => (B x).car) f x) (.app v vx) :=
  fun h1 h2 => hf.2.2 x vx h1 h2 hx

/-- Types are realised by `□`. -/
theorem auniv_rel (ℓ : Nat) (c : AEl (auniv.{u} ℓ)) : (auniv.{u} ℓ).rel c .box := rfl

end NaturalModel.Asm
