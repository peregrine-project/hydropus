module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Choose
public import Metalean.Level.Quot.Nat

/-!
# The common core of the models of Lean's type theory

`ModelCore` has the fields that Metalean's `StructModel` and lean-to-lambdabox's
`NaturalModel.LeanModel` share, with the same names and types: `U`, `El`, `univ`, `univEquiv`,
`pi` into `Nat.imax`, `piEquiv`, `prop_subsingleton`. Sort levels are natural numbers: level `0`
is `Prop`, level `ℓ + 1` is `Type ℓ`. `StructModel` extends it with propositions as truth values
and injective `Π`-codes; `LeanModel` extends it with `Σ`-types, truncation, equality, quotients,
finite enumerations and W-types.

On this interface:
* semantic types `Ty`, their elements `Elt`, values `Obj` (`none` is the value of every proof),
  the encoding `enc` and membership `Mem`;
* types as values: `tyVal`, injective (`tyVal_inj`);
* the semantic `Π`-type `piTy`, its elements `piElt`, impredicativity (`mem_piTy_zero`);
* the graph of application `R` and application `app` of untyped values; abstraction `lam`, which
  takes the level of its body, with `lam_eq` and `lam_mem`.

The functional law of `R`, and with it `β` and `η`, needs the injectivity of the `Π`-codes; it is
proved for `StructModel` (`StructModel.app_enc`, `StructModel.beta`, `StructModel.eta`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

/-- The data of a `Π`-type: the levels of domain and codomain, the domain and the family. -/
structure PiData (U : Nat → Type w) (El : {ℓ : Nat} → U ℓ → Type w) : Type w where
  l₁ : Nat
  l₂ : Nat
  A : U l₁
  B : El A → U l₂

/-- **The common core of the models of Lean's type theory**: sorts, universes, `Π` into
`Nat.imax`, and definitional proof irrelevance. -/
structure ModelCore : Type (w + 1) where
  /-- Codes of level `ℓ` (`ℓ = 0` is `Prop`, `ℓ + 1` is `Type ℓ`). -/
  U : Nat → Type w
  /-- Decoding of codes. -/
  El : {ℓ : Nat} → U ℓ → Type w
  /-- The code of the universe of level `ℓ`. -/
  univ : (ℓ : Nat) → U (ℓ + 1)
  /-- The universe code decodes to the codes. -/
  univEquiv : (ℓ : Nat) → El (univ ℓ) ≃ U ℓ
  /-- `Π`-types; `Prop` is closed under `Π` along every level. -/
  pi : {ℓ ℓ' : Nat} → (A : U ℓ) → (El A → U ℓ') → U (Nat.imax ℓ ℓ')
  /-- `Π`-types decode to dependent functions. -/
  piEquiv : {ℓ ℓ' : Nat} → (A : U ℓ) → (B : El A → U ℓ') → El (pi A B) ≃ ∀ x, El (B x)
  /-- Definitional proof irrelevance. -/
  prop_subsingleton : ∀ p : U 0, Subsingleton (El p)

namespace ModelCore

variable (M : ModelCore.{w})

/-- A semantic type: a level and a code of that level. -/
abbrev Ty := Σ ℓ : Nat, M.U ℓ

/-- Elements of a semantic type. -/
abbrev Elt (A : M.Ty) : Type w := M.El A.2

/-- Values; `none` is the value of every proof. -/
abbrev Obj := Option (Σ ℓ : Nat, Σ c : M.U ℓ, M.El c)

/-- The value of an element of a semantic type. -/
def enc (A : M.Ty) (x : M.Elt A) : M.Obj := if A.1 = 0 then none else some ⟨A.1, A.2, x⟩

/-- Membership of a value in a semantic type. -/
def Mem (o : M.Obj) (A : M.Ty) : Prop := ∃ x : M.Elt A, M.enc A x = o

theorem enc_zero {A : M.Ty} (h : A.1 = 0) (x : M.Elt A) : M.enc A x = none := by
  simp [enc, h]

theorem enc_ne_zero {A : M.Ty} (h : A.1 ≠ 0) (x : M.Elt A) : M.enc A x = some ⟨A.1, A.2, x⟩ := by
  simp [enc, h]

theorem enc_inj (A : M.Ty) {x y : M.Elt A} (h : M.enc A x = M.enc A y) : x = y := by
  obtain ⟨l, c⟩ := A
  by_cases hl : l = 0
  · subst hl
    exact (M.prop_subsingleton c).elim x y
  · rw [M.enc_ne_zero hl, M.enc_ne_zero hl] at h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2)).2

theorem mem_zero {o : M.Obj} {p : M.U 0} : M.Mem o ⟨0, p⟩ ↔ o = none ∧ Nonempty (M.El p) :=
  ⟨fun ⟨x, h⟩ => ⟨h.symm.trans (M.enc_zero rfl x), ⟨x⟩⟩,
    fun ⟨h, ⟨x⟩⟩ => ⟨x, (M.enc_zero (A := ⟨0, p⟩) rfl x).trans h.symm⟩⟩

theorem mem_of_zero {o : M.Obj} {A : M.Ty} (h : A.1 = 0) (hm : M.Mem o A) : o = none := by
  obtain ⟨x, rfl⟩ := hm
  exact M.enc_zero h x

/-! ## Types as values -/

/-- The value of a semantic type, an element of its universe. -/
def tyVal (A : M.Ty) : M.Obj := M.enc ⟨A.1 + 1, M.univ A.1⟩ ((M.univEquiv A.1).symm A.2)

theorem tyVal_eq (A : M.Ty) :
    M.tyVal A = some ⟨A.1 + 1, M.univ A.1, (M.univEquiv A.1).symm A.2⟩ :=
  M.enc_ne_zero (A := ⟨A.1 + 1, M.univ A.1⟩) (Nat.succ_ne_zero _) _

theorem tyVal_inj {A B : M.Ty} (h : M.tyVal A = M.tyVal B) : A = B := by
  obtain ⟨l, c⟩ := A
  obtain ⟨l', c'⟩ := B
  simp only [tyVal_eq] at h
  have h1 := Sigma.mk.inj_iff.1 (Option.some.inj h)
  obtain rfl : l = l' := Nat.succ.inj h1.1
  have h2 := Sigma.mk.inj_iff.1 (eq_of_heq h1.2)
  have h3 : (M.univEquiv l).symm c = (M.univEquiv l).symm c' := eq_of_heq h2.2
  rw [(M.univEquiv l).symm.injective h3]

theorem mem_univ_iff {o : M.Obj} {l : Nat} :
    M.Mem o ⟨l + 1, M.univ l⟩ ↔ ∃ c, o = M.tyVal ⟨l, c⟩ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨M.univEquiv l x, by simp [tyVal]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, rfl⟩

/-! ## `Π`-types, the graph of application and abstraction -/

/-- The semantic `Π`-type. -/
def piTy (A : M.Ty) (l : Nat) (B : M.Elt A → M.U l) : M.Ty := ⟨Nat.imax A.1 l, M.pi A.2 B⟩

/-- The element of a `Π`-type given by a dependent function. -/
def piElt (A : M.Ty) (l : Nat) (B : M.Elt A → M.U l) (g : ∀ x, M.El (B x)) :
    M.Elt (M.piTy A l B) := (M.piEquiv A.2 B).symm g

/-- The graph of application. -/
def R (f a r : M.Obj) : Prop :=
  ∃ (A : M.Ty) (l : Nat) (_ : l ≠ 0) (B : M.Elt A → M.U l) (g : ∀ x, M.El (B x)) (x : M.Elt A),
    f = M.enc (M.piTy A l B) (M.piElt A l B g) ∧ a = M.enc A x ∧ r = M.enc ⟨l, B x⟩ (g x)

theorem imax_ne_zero {a b : Nat} (h : b ≠ 0) : Nat.imax a b ≠ 0 := by
  rw [Nat.imax_eq_max h]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_max_right a b))

theorem piTy_ne_zero (A : M.Ty) {l : Nat} (h : l ≠ 0) (B : M.Elt A → M.U l) :
    (M.piTy A l B).1 ≠ 0 := imax_ne_zero h

theorem piTy_zero (A : M.Ty) (B : M.Elt A → M.U 0) : (M.piTy A 0 B).1 = 0 :=
  Nat.imax_zero_right (n := A.1)

open Classical in
/-- Application of untyped values. -/
noncomputable def app (f a : M.Obj) : M.Obj :=
  if h : ∃ r, M.R f a r then h.choose else none

open Classical in
/-- Abstraction of a function on the elements of the domain; `l = 0` gives a proof. -/
noncomputable def lamAux (A : M.Ty) (l : Nat) (body : M.Elt A → M.Obj) : M.Obj :=
  if l = 0 then none else
    if h : ∃ p : Σ B : M.Elt A → M.U l, ∀ x, M.El (B x),
        ∀ x, body x = M.enc ⟨l, p.1 x⟩ (p.2 x)
    then M.enc (M.piTy A l h.choose.1) (M.piElt A l _ h.choose.2) else none

/-- Abstraction; `l` is the level of the body, and `l = 0` gives a proof. -/
noncomputable def lam (A : M.Ty) (l : Nat) (body : M.Obj → M.Obj) : M.Obj :=
  M.lamAux A l fun x => body (M.enc A x)

theorem app_none (a : M.Obj) : M.app none a = none := by
  classical
  rw [app, dif_neg]
  rintro ⟨r, A, l, hl, B, g, x, hf, -⟩
  rw [M.enc_ne_zero (M.piTy_ne_zero A hl B)] at hf
  cases hf

theorem lam_zero (A : M.Ty) (body : M.Obj → M.Obj) : M.lam A 0 body = none := by
  simp [lam, lamAux]

theorem lam_eq (A : M.Ty) {l : Nat} (hl : l ≠ 0) {body : M.Obj → M.Obj} (B : M.Elt A → M.U l)
    (g : ∀ x, M.El (B x)) (h : ∀ x, body (M.enc A x) = M.enc ⟨l, B x⟩ (g x)) :
    M.lam A l body = M.enc (M.piTy A l B) (M.piElt A l B g) := by
  have he : ∃ p : Σ B : M.Elt A → M.U l, ∀ x, M.El (B x),
      ∀ x, body (M.enc A x) = M.enc ⟨l, p.1 x⟩ (p.2 x) := ⟨⟨B, g⟩, h⟩
  have hp : he.choose = ⟨B, g⟩ := by
    have hc := he.choose_spec
    generalize he.choose = p at hc
    obtain ⟨b, k⟩ := p
    have hs := fun x => (hc x).symm.trans (h x)
    have hs' : ∀ x, (⟨b x, k x⟩ : Σ c : M.U l, M.El c) = ⟨B x, g x⟩ := fun x => by
      have := hs x
      rw [M.enc_ne_zero (A := ⟨l, b x⟩) hl, M.enc_ne_zero (A := ⟨l, B x⟩) hl] at this
      exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj this)).2
    obtain rfl : b = B := funext fun x => congrArg Sigma.fst (hs' x)
    obtain rfl : k = g := funext fun x => eq_of_heq (Sigma.mk.inj_iff.1 (hs' x)).2
    rfl
  rw [lam, lamAux, if_neg hl, dif_pos he, hp]

/-- `lam` only looks at the body on elements of the domain. -/
theorem lam_congr (A : M.Ty) (l : Nat) {body body' : M.Obj → M.Obj}
    (h : ∀ x, body (M.enc A x) = body' (M.enc A x)) : M.lam A l body = M.lam A l body' := by
  unfold lam
  rw [funext h]

theorem lam_mem (A : M.Ty) {l : Nat} {body : M.Obj → M.Obj} (B : M.Elt A → M.U l)
    (h : ∀ x, M.Mem (body (M.enc A x)) ⟨l, B x⟩) : M.Mem (M.lam A l body) (M.piTy A l B) := by
  by_cases hl : l = 0
  · subst hl
    rw [M.lam_zero]
    choose g hg using h
    exact ⟨M.piElt A 0 B g, M.enc_zero (M.piTy_zero A B) _⟩
  · choose g hg using h
    exact ⟨_, (M.lam_eq A hl B g fun x => (hg x).symm).symm⟩

theorem piTy_congr (A : M.Ty) (l : Nat) {B B' : M.Elt A → M.U l} (h : ∀ x, B x = B' x) :
    M.piTy A l B = M.piTy A l B' := by rw [funext h]

/-- Membership in a `Π`-type of propositions (impredicativity). -/
theorem mem_piTy_zero {o : M.Obj} (A : M.Ty) (B : M.Elt A → M.U 0) :
    M.Mem o (M.piTy A 0 B) ↔ o = none ∧ ∀ x, Nonempty (M.El (B x)) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨M.enc_zero (M.piTy_zero A B) y, fun x => ⟨M.piEquiv A.2 B y x⟩⟩
  · rintro ⟨rfl, h⟩
    have g : ∀ x, M.El (B x) := fun x => Classical.choice (h x)
    exact ⟨M.piElt A 0 B g, M.enc_zero (M.piTy_zero A B) _⟩

/-- Proof irrelevance: all members of a proposition are equal. -/
theorem proof_irrel {o o' : M.Obj} {p : M.U 0} (h : M.Mem o ⟨0, p⟩) (h' : M.Mem o' ⟨0, p⟩) :
    o = o' := (M.mem_of_zero rfl h).trans (M.mem_of_zero rfl h').symm

/-- A `Π`-type that is not a proposition differs from every proposition, also at an empty
domain. -/
theorem piTy_ne_prop (A : M.Ty) {l : Nat} (hl : l ≠ 0) (B : M.Elt A → M.U l) (p : M.U 0) :
    M.piTy A l B ≠ ⟨0, p⟩ := fun h => M.piTy_ne_zero A hl B (congrArg Sigma.fst h)

end ModelCore

end Metalean.StructSemantics
