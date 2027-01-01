import Mathlib.Data.List.Forall2

/-! # Two lemmas on lists, for the simulation (`Sim.lean`) -/

namespace Middle.NestFront

/-- A list chosen index by index. -/
theorem exists_list_pointwise {α β : Type} {P : Nat → α → β → Prop} :
    ∀ {xs : List α}, (∀ i x, xs[i]? = some x → ∃ y, P i x y) →
      ∃ ys : List β, ys.length = xs.length ∧ ∀ i x y, xs[i]? = some x → ys[i]? = some y → P i x y
  | [], _ => ⟨[], rfl, fun i x y hx _ => by simp at hx⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h 0 x rfl
    obtain ⟨ys, hl, hys⟩ := exists_list_pointwise (P := fun i => P (i + 1)) (xs := xs)
      (fun i x hx => h (i + 1) x (by simpa using hx))
    refine ⟨y :: ys, by simp [hl], fun i x' y' hx hy' => ?_⟩
    cases i with
    | zero => simp at hx hy'; subst hx hy'; exact hy
    | succ i => simp at hx hy'; exact hys i x' y' hx hy'

/-- A list related to an append is an append of related lists. -/
theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {A B : List α} {L : List β}, List.Forall₂ R (A ++ B) L →
      ∃ A' B', L = A' ++ B' ∧ List.Forall₂ R A A' ∧ List.Forall₂ R B B'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hab h => by
    obtain ⟨A', B', rfl, hA, hB⟩ := forall₂_append_split h
    exact ⟨_ :: A', B', rfl, .cons hab hA, hB⟩

end Middle.NestFront
