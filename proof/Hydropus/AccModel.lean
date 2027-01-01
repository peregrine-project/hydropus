import Init.WF

/-!
# `Acc` as a definition

The typed environment of the class has no block for `Acc` (`EraseProof.no_indBlock_of_ih`): its recursor has a motive in every sort, and
its constructor has a recursive field. These definitions have the types of `Acc`, `Acc.intro` and `Acc.rec`, and use neither `Acc` nor
another inductive type with this property:

* `AccM r x`: `x` is in every predicate that is closed under `r`;
* `AccM.recM`: the recursor for every sort, by `Classical.choice`.

`accM_iff`: `AccM` is `Acc`. The reduction rule of the recursor does not hold by definition; Lean's own `Acc.rec'` has the same limit.
`WellFounded.fix` of Lean 4.37 does not use the rule.
-/

set_option autoImplicit false

namespace Hydropus

universe u

/-- Accessibility without an inductive type. -/
def AccM {α : Sort u} (r : α → α → Prop) (x : α) : Prop :=
  ∀ P : α → Prop, (∀ x, (∀ y, r y x → P y) → P x) → P x

namespace AccM

variable {α : Sort u} {r : α → α → Prop}

/-- The constructor. -/
theorem introM (x : α) (h : ∀ y, r y x → AccM r y) : AccM r x := fun P s => s x fun y hy => h y hy P s

/-- The recursor, with the type and the order of the level parameters of `Acc.rec`. -/
noncomputable def recM.{v', u'} {α : Sort u'} {r : α → α → Prop} {motive : (a : α) → AccM r a → Sort v'}
    (intro : (x : α) → (h : ∀ y, r y x → AccM r y) → ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (introM x h))
    {a : α} (t : AccM r a) : motive a t :=
  Classical.choice (t (fun x => ∀ h : AccM r x, Nonempty (motive x h))
    (fun x ih h =>
      have inv : ∀ y, r y x → AccM r y := h (fun x => ∀ y, r y x → AccM r y) fun _ ih y hy => introM y (ih y hy)
      ⟨intro x inv fun y hy => Classical.choice (ih y hy (inv y hy))⟩) t)

end AccM

/-- **`funext` with a proof that is typed in the model.** There a quotient of a type in `Sort l` is in `Sort (max 1 l)`, so the proof of
Lean, which uses a quotient of `(x : α) → β x`, is not typed. This one uses a quotient in `Type`: the functions are below `PLift`. -/
theorem funextM.{u', v'} {α : Sort u'} {β : α → Sort v'} {f g : (x : α) → β x} (h : ∀ x, f x = g x) : f = g :=
  @Eq.rec (Quot fun p q : PLift ((x : α) → β x) => ∀ x, p.down x = q.down x) (Quot.mk _ (PLift.up f))
    (fun q _ => f = fun x => @Quot.lift (PLift ((x : α) → β x)) (fun p q => ∀ x, p.down x = q.down x) (β x)
      (fun p => p.down x) (fun _ _ h => h x) q)
    (@Eq.refl ((x : α) → β x) f) (Quot.mk _ (PLift.up g)) (Quot.sound h)

/-- **The definition is Lean's `Acc`.** -/
theorem accM_iff {α : Sort u} {r : α → α → Prop} {x : α} : AccM r x ↔ Acc r x :=
  ⟨fun h => h (Acc r) fun x ih => Acc.intro x ih, fun h => h.rec fun x _ ih => AccM.introM x ih⟩

end Hydropus
