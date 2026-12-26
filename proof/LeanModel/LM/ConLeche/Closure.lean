import MetaleanExt.StructSemantics.SmallModel

/-!
# Indexed W-types from the closure of a class of small types

`LM.CL.Closure S` says that a predicate `S` on `Type u` is closed under equivalence,
subobjects, `Σ`, `Π`, the terminal type and the natural numbers. `Closure.iw` derives the closure
under indexed W-types with small shapes and positions, at an index type of any size, as the
interface's field `small_iw` asks:

* the indices reachable from the root form a small type (`Closure.small_reach`: a countable union
  of images of small types);
* a tree is determined by its labelling of paths (`Closure.label_injective`): a path is a list of
  positions, a label the shape found at the end of the path, if any;
* the labellings are a small function space (lists, `Option` and finite enumerations are small).

This is the argument of a Grothendieck universe's closure under W-types by the labelling of
well-founded trees (Moerdijk–Palmgren, *Wellfounded trees in categories*, §5), with the support
bounded by the reachable indices. No set, membership relation or cardinal appears: `S` is any
class with the closure properties, and the instance of `LM/ConLeche/Model.lean` takes for `S` the
types in bijection with the members of a member of one of con-leche's universes.
-/

namespace LM.CL

open Metalean.StructSemantics (IW)

universe u

/-- **The closure properties of a class of small types.** -/
structure Closure (S : Type u → Prop) : Prop where
  ofInjective : ∀ {X Y : Type u} (f : X → Y), Function.Injective f → S Y → S X
  sigma : ∀ {X : Type u} {Y : X → Type u}, S X → (∀ x, S (Y x)) → S (Σ x, Y x)
  pi : ∀ {X : Type u} {Y : X → Type u}, S X → (∀ x, S (Y x)) → S (∀ x, Y x)
  punit : S PUnit
  nat : S (ULift Nat)

namespace Closure

variable {S : Type u → Prop} (hS : Closure S)
include hS

theorem of_equiv {X Y : Type u} (e : X ≃ Y) (h : S Y) : S X :=
  hS.ofInjective e e.injective h

/-- The image of a small type is small. -/
theorem of_surjective {X Y : Type u} (f : X → Y) (hf : Function.Surjective f) (h : S X) : S Y :=
  hS.ofInjective (Function.surjInv hf) (Function.injective_surjInv hf) h

theorem fin (n : Nat) : S (ULift (Fin n)) :=
  hS.ofInjective (fun i : ULift (Fin n) => ULift.up i.down.val)
    (fun a b h => by
      cases a; cases b
      simp only [ULift.up.injEq] at h
      exact congrArg ULift.up (Fin.ext h)) hS.nat

theorem bool : S (ULift Bool) :=
  hS.ofInjective (fun b : ULift Bool => ULift.up (if b.down then 1 else 0 : Nat))
    (fun a b h => by
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all) hS.nat

theorem sum {X Y : Type u} (hX : S X) (hY : S Y) : S (X ⊕ Y) :=
  hS.of_equiv ((Equiv.sumEquivSigmaBool X Y).trans
      (Equiv.sigmaCongrLeft (β := fun b : ULift Bool => bif b.down then Y else X)
        Equiv.ulift.symm))
    (hS.sigma hS.bool fun b => by cases b with | up b => cases b <;> assumption)

theorem option {X : Type u} (hX : S X) : S (Option X) :=
  hS.of_equiv ((Equiv.optionEquivSumPUnit X)) (hS.sum hX hS.punit)

theorem list {X : Type u} (hX : S X) : S (List X) :=
  hS.of_equiv (List.equivSigmaTuple.trans
      (Equiv.sigmaCongrLeft (β := fun n : ULift Nat => Fin n.down → X) Equiv.ulift.symm))
    (hS.sigma hS.nat fun n =>
      hS.of_equiv (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl X)) (hS.pi (hS.fin n.down)
        fun _ => hX))

theorem arrow {X Y : Type u} (hX : S X) (hY : S Y) : S (X → Y) := hS.pi hX fun _ => hY

end Closure

/-! ## Reachable indices -/

section Reach

variable {X : Type u} (A : X → Type u) (B : (x : X) → A x → Type u)
  (src : (x : X) → (a : A x) → B x a → X)

/-- The indices reachable from `x` in `m` steps. -/
def ReachN (x : X) : Nat → X → Prop
  | 0, y => y = x
  | m + 1, y => ∃ z, ReachN x m z ∧ ∃ (a : A z) (b : B z a), src z a b = y

/-- The indices reachable from `x`. -/
def Reach (x : X) : Type u := {y : X // ∃ m, ReachN A B src x m y}

theorem reach_src {x y : X} (hy : ∃ m, ReachN A B src x m y) (a : A y) (b : B y a) :
    ∃ m, ReachN A B src x m (src y a b) := by
  obtain ⟨m, hm⟩ := hy
  exact ⟨m + 1, y, hm, a, b, rfl⟩

variable {S : Type u → Prop} (hS : Closure S)
include hS

theorem small_reachN (hA : ∀ x, S (A x)) (hB : ∀ x a, S (B x a)) (x : X) :
    ∀ m, S {y // ReachN A B src x m y}
  | 0 => hS.of_equiv
      { toFun := fun _ => PUnit.unit, invFun := fun _ => ⟨x, rfl⟩,
        left_inv := fun ⟨y, hy⟩ => by cases hy; rfl, right_inv := fun _ => rfl } hS.punit
  | m + 1 => by
    refine hS.of_surjective
      (fun p : Σ z : {z // ReachN A B src x m z}, Σ a : A z.1, B z.1 a =>
        ⟨src p.1.1 p.2.1 p.2.2, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩) ?_
      (hS.sigma (small_reachN hA hB x m) fun z => hS.sigma (hA _) fun a => hB _ _)
    rintro ⟨y, z, hz, a, b, rfl⟩
    exact ⟨⟨⟨z, hz⟩, a, b⟩, rfl⟩

theorem small_reach (hA : ∀ x, S (A x)) (hB : ∀ x a, S (B x a)) (x : X) :
    S (Reach A B src x) :=
  hS.of_surjective (fun p : Σ m : ULift Nat, {y // ReachN A B src x m.down y} =>
      (⟨p.2.1, p.1.down, p.2.2⟩ : Reach A B src x))
    (by rintro ⟨y, m, hm⟩; exact ⟨⟨⟨m⟩, ⟨y, hm⟩⟩, rfl⟩)
    (hS.sigma hS.nat fun m => small_reachN A B src hS hA hB x m.down)

end Reach

/-! ## Labellings of trees -/

section Label

variable {X : Type u} {A : X → Type u} {B : (x : X) → A x → Type u}
  {src : (x : X) → (a : A x) → B x a → X} (x : X)

/-- Shapes at reachable indices. -/
abbrev Sh := Σ y : Reach A B src x, A y.1

/-- Positions at reachable indices. -/
abbrev Pos := Σ s : Sh (A := A) (B := B) (src := src) x, B s.1.1 s.2

/-- Transport a position along an equality of shapes. -/
def castPos {s s' : Sh (A := A) (B := B) (src := src) x} (h : s = s') (b : B s.1.1 s.2) :
    B s'.1.1 s'.2 := h ▸ b

open Classical in
/-- The labelling of a tree rooted at a reachable index: the shape at the end of each path. -/
noncomputable def label : {y : X} → (hy : ∃ m, ReachN A B src x m y) → IW A B src y →
    List (Pos (A := A) (B := B) (src := src) x) → Option (Sh (A := A) (B := B) (src := src) x)
  | y, hy, .sup _ a _, [] => some ⟨⟨y, hy⟩, a⟩
  | y, hy, .sup _ a f, p :: ps =>
    if h : p.1 = ⟨⟨y, hy⟩, a⟩ then
      label (reach_src A B src hy a (castPos x h p.2)) (f (castPos x h p.2)) ps
    else none

theorem label_injective {y : X} (hy : ∃ m, ReachN A B src x m y) :
    Function.Injective (label x hy) := by
  intro t t' h
  induction t with
  | sup y a f ih =>
    cases t' with
    | sup _ a' f' =>
      have h0 := congrFun h []
      simp only [label, Option.some.injEq] at h0
      have h1 := eq_of_heq (Sigma.mk.inj_iff.mp h0).2
      subst h1
      congr 1
      funext b
      refine ih b (reach_src A B src hy a b) ?_
      funext ps
      have := congrFun h (⟨⟨⟨y, hy⟩, a⟩, b⟩ :: ps)
      simpa [label, castPos] using this

end Label

/-- **Closure under indexed W-types**, at an index type of any size. -/
theorem Closure.iw {S : Type u → Prop} (hS : Closure S) {X : Type u} {A : X → Type u}
    {B : (x : X) → A x → Type u} {src : (x : X) → (a : A x) → B x a → X}
    (hA : ∀ x, S (A x)) (hB : ∀ x a, S (B x a)) (x : X) : S (IW A B src x) := by
  have hR := small_reach A B src hS hA hB x
  have hSh : S (Sh (A := A) (B := B) (src := src) x) := hS.sigma hR fun y => hA _
  have hPos : S (Pos (A := A) (B := B) (src := src) x) := hS.sigma hSh fun s => hB _ _
  exact hS.ofInjective _ (label_injective x ⟨0, rfl⟩) (hS.arrow (hS.list hPos) (hS.option hSh))

end LM.CL
