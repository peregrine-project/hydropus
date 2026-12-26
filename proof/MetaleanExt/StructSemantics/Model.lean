module

public import MetaleanExt.StructSemantics.Core

/-!
# A structural set model of Lean's type theory: the interface

`StructModel` extends `ModelCore` (`Core.lean`), the fields it shares with
`NaturalModel.LeanModel` (lean-to-lambdabox): `U`, `El`, `univ`, `univEquiv`, `pi` into
`Nat.imax`, `piEquiv`, `prop_subsingleton`. Sort levels are natural numbers: level `0` is `Prop`,
level `ℓ + 1` is `Type ℓ`.

In addition:
* propositions are truth values: `propEquiv : U 0 ≃ ULift Prop`, and a code of level `0` is
  inhabited exactly when its truth value holds (`prop_nonempty_iff`); `propext` holds by
  construction (`prop_ext`);
* the `Π`-codes that are not propositions are injective (`pi_inj`).

No membership relation, rank or cardinal occurs. Values `Obj`, membership, the semantic
`Π`-type, application `app` and abstraction `lam` are defined on `ModelCore`. On this interface:
* the decoding of values to semantic types (`decode`, `decodeAt`), which uses `propEquiv` for a
  default code;
* the functional law of the graph of application (`R_functional`), from `pi_inj`;
* `app_enc`, `app_mem`, `beta` and `eta`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

/-- **A structural set model of Lean's type theory** (sorts, `Π`, propositions as truth values):
the core `ModelCore` with propositions as truth values and injective `Π`-codes. -/
structure StructModel : Type (w + 1) extends ModelCore.{w} where
  /-- Propositions are truth values. -/
  propEquiv : U 0 ≃ ULift.{w} Prop
  /-- A proposition is inhabited exactly when its truth value holds. -/
  prop_nonempty_iff : ∀ p : U 0, Nonempty (El p) ↔ (propEquiv p).down
  /-- The `Π`-codes that are not propositions are injective. -/
  pi_inj : ∀ d₁ d₂ : PiData U El, d₁.l₂ ≠ 0 → d₂.l₂ ≠ 0 →
    (⟨_, pi d₁.A d₁.B⟩ : Σ n, U n) = ⟨_, pi d₂.A d₂.B⟩ → d₁ = d₂

namespace StructModel

variable (M : StructModel.{w})

/-- `propext` holds by construction. -/
theorem prop_ext {p q : M.U 0} (h : Nonempty (M.El p) ↔ Nonempty (M.El q)) : p = q := by
  apply M.propEquiv.injective
  apply ULift.ext
  exact propext ((M.prop_nonempty_iff p).symm.trans (h.trans (M.prop_nonempty_iff q)))

/-- A default code at each level. -/
def defaultCode : (l : Nat) → M.U l
  | 0 => M.propEquiv.symm ⟨True⟩
  | l + 1 => M.univ l

open Classical in
/-- The semantic type that a value denotes. -/
noncomputable def decode (o : M.Obj) : M.Ty :=
  if h : ∃ A, M.tyVal A = o then h.choose else ⟨0, M.defaultCode 0⟩

open Classical in
/-- The code of a given level that a value denotes. -/
noncomputable def decodeAt (l : Nat) (o : M.Obj) : M.U l :=
  if h : ∃ c, M.tyVal ⟨l, c⟩ = o then h.choose else M.defaultCode l

@[simp] theorem decode_tyVal (A : M.Ty) : M.decode (M.tyVal A) = A := by
  have h : ∃ B, M.tyVal B = M.tyVal A := ⟨A, rfl⟩
  rw [decode, dif_pos h]
  exact M.tyVal_inj h.choose_spec

@[simp] theorem decodeAt_tyVal (A : M.Ty) : M.decodeAt A.1 (M.tyVal A) = A.2 := by
  have h : ∃ c, M.tyVal ⟨A.1, c⟩ = M.tyVal A := ⟨A.2, rfl⟩
  rw [decodeAt, dif_pos h]
  have := M.tyVal_inj h.choose_spec
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

theorem decodeAt_tyVal' (l : Nat) (c : M.U l) : M.decodeAt l (M.tyVal ⟨l, c⟩) = c :=
  M.decodeAt_tyVal ⟨l, c⟩

/-! ## Application through the injective `Π`-codes -/

/-- Injectivity of the relevant `Π`-codes, on semantic types and elements. -/
theorem pi_enc_inj {A A' : M.Ty} {l l' : Nat} (hl : l ≠ 0) (hl' : l' ≠ 0)
    {B : M.Elt A → M.U l} {B' : M.Elt A' → M.U l'} {g : ∀ x, M.El (B x)} {g' : ∀ x, M.El (B' x)}
    (h : M.enc (M.piTy A l B) (M.piElt A l B g) = M.enc (M.piTy A' l' B') (M.piElt A' l' B' g')) :
    A = A' ∧ l = l' ∧ HEq B B' ∧ HEq g g' := by
  rw [M.enc_ne_zero (M.piTy_ne_zero A hl B), M.enc_ne_zero (M.piTy_ne_zero A' hl' B')] at h
  have h1 := Option.some.inj h
  have hs : (⟨_, M.pi A.2 B⟩ : Σ n, M.U n) = ⟨_, M.pi A'.2 B'⟩ := by
    have := congrArg (fun p : Σ ℓ : Nat, Σ c : M.U ℓ, M.El c => (⟨p.1, p.2.1⟩ : Σ n, M.U n)) h1
    simpa [ModelCore.piTy] using this
  have hd := M.pi_inj ⟨A.1, l, A.2, B⟩ ⟨A'.1, l', A'.2, B'⟩ hl hl' hs
  obtain ⟨a, c⟩ := A
  obtain ⟨a', c'⟩ := A'
  cases hd
  refine ⟨rfl, rfl, HEq.rfl, ?_⟩
  have h2 := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
  have h3 : M.piElt ⟨a, c⟩ l B g = M.piElt ⟨a, c⟩ l B g' := eq_of_heq h2.2
  exact heq_of_eq ((M.piEquiv c B).symm.injective h3)

theorem R_functional {f a r r' : M.Obj} (h : M.R f a r) (h' : M.R f a r') : r = r' := by
  obtain ⟨A, l, hl, B, g, x, hf, ha, rfl⟩ := h
  obtain ⟨A', l', hl', B', g', x', hf', ha', rfl⟩ := h'
  obtain ⟨rfl, rfl, hB, hg⟩ := M.pi_enc_inj hl hl' (hf.symm.trans hf')
  cases hB; cases hg
  obtain rfl : x = x' := M.enc_inj A (ha.symm.trans ha')
  rfl

theorem app_eq {f a r : M.Obj} (h : M.R f a r) : M.app f a = r := by
  have he : ∃ r, M.R f a r := ⟨r, h⟩
  rw [ModelCore.app, dif_pos he]
  exact M.R_functional he.choose_spec h

theorem app_enc (A : M.Ty) {l : Nat} (hl : l ≠ 0) (B : M.Elt A → M.U l) (g : ∀ x, M.El (B x))
    (x : M.Elt A) :
    M.app (M.enc (M.piTy A l B) (M.piElt A l B g)) (M.enc A x) = M.enc ⟨l, B x⟩ (g x) :=
  M.app_eq ⟨A, l, hl, B, g, x, rfl, rfl, rfl⟩

theorem app_mem {A : M.Ty} {l : Nat} {B : M.Elt A → M.U l} {f : M.Obj} (x : M.Elt A)
    (hf : M.Mem f (M.piTy A l B)) : M.Mem (M.app f (M.enc A x)) ⟨l, B x⟩ := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨g, rfl⟩ : ∃ g, M.piElt A l B g = v := (M.piEquiv A.2 B).symm.surjective v
  by_cases hl : l = 0
  · subst hl
    have h0 : ∀ y, M.enc (M.piTy A 0 B) y = none := fun y => M.enc_zero (M.piTy_zero A B) y
    simp only [h0, M.app_none]
    exact ⟨g x, M.enc_zero (A := ⟨0, B x⟩) rfl _⟩
  · exact ⟨g x, (M.app_enc A hl B g x).symm⟩

theorem beta (A : M.Ty) {l : Nat} {body : M.Obj → M.Obj} (B : M.Elt A → M.U l) (x : M.Elt A)
    (h : ∀ x, M.Mem (body (M.enc A x)) ⟨l, B x⟩) :
    M.app (M.lam A l body) (M.enc A x) = body (M.enc A x) := by
  by_cases hl : l = 0
  · subst hl
    rw [M.lam_zero, M.app_none]
    exact (M.mem_of_zero rfl (h x)).symm
  · choose g hg using h
    rw [M.lam_eq A hl B g fun x => (hg x).symm]
    exact (M.app_enc A hl B g x).trans (hg x)

theorem eta {A : M.Ty} {l : Nat} {B : M.Elt A → M.U l} {f : M.Obj}
    (hf : M.Mem f (M.piTy A l B)) : M.lam A l (M.app f) = f := by
  by_cases hl : l = 0
  · subst hl
    rw [M.lam_zero]
    exact (M.mem_of_zero (M.piTy_zero A B) hf).symm
  · obtain ⟨v, rfl⟩ := hf
    obtain ⟨g, rfl⟩ : ∃ g, M.piElt A l B g = v := (M.piEquiv A.2 B).symm.surjective v
    exact M.lam_eq A hl B g fun x => M.app_enc A hl B g x

end StructModel

end Metalean.StructSemantics
