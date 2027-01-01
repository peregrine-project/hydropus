/-!
# A second test program, as Lean source

Lists: a polymorphic inductive type with a parameter, and two polymorphic recursive definitions by pattern
matching. `progL` has the value `3`.
-/

set_option autoImplicit false

universe u

namespace NaturalModel.E4.Gen.ExL

def appL {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appL xs ys)

def lenL {α : Type u} : List α → Nat
  | .nil => .zero
  | .cons _ xs => .succ (lenL xs)

def progL : Nat := lenL (appL (.cons Nat.zero .nil) (.cons Nat.zero (.cons (Nat.succ Nat.zero) .nil)))

/-! The unfolding equations. They are definitions, so that their values can be read. -/

set_option linter.defProp false in
def appEqn : ∀ {α : Type u} (xs ys : List α),
    appL xs ys = (match xs, ys with | .nil, ys => ys | .cons x xs, ys => .cons x (appL xs ys)) :=
  fun {α} xs ys => List.rec (motive := fun xs =>
    appL xs ys = (match xs, ys with | .nil, ys => ys | .cons x xs, ys => .cons x (appL xs ys)))
    rfl (fun _ _ _ => rfl) xs

set_option linter.defProp false in
def lenEqn : ∀ {α : Type u} (xs : List α),
    lenL xs = (match xs with | .nil => .zero | .cons _ xs => .succ (lenL xs)) :=
  fun {α} xs => List.rec (motive := fun xs =>
    lenL xs = (match xs with | .nil => .zero | .cons _ xs => .succ (lenL xs)))
    rfl (fun _ _ _ => rfl) xs

end NaturalModel.E4.Gen.ExL
