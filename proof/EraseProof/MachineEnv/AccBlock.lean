import EraseProof.Spec

/-!
# Why the block of `Acc` is not in the typed environment

`Acc : (α → α → Prop) → α → Prop` has one constructor, with the ordinary field `x : α` and the recursive field
`h : ∀ y, r y x → Acc r y`. Lean 4.37 gives `Acc.rec` a motive in every sort: its level parameters are `[u_1, u]`, those of the
block are `[u]`. (Its kernel asks that each field is a proof or occurs among the indices of the result.) Metalean's rule
(`Inductive.RecAllowed`) allows a motive outside `Prop` for a block in `Prop` only if the block is a `Subsingleton`, and a
`Subsingleton` has no recursive field.

`recursor_levels_of_ih`: in every `IndBlock` whose Metalean block is in `Prop`, if some minor premise has an induction
hypothesis, then every recursor has the level parameters of the block, that is, it eliminates into `Prop` only. So no
`IndBlock`, and no `ProgEnv` by it, has a block in `Prop` with the recursor that Lean gives to `Acc`: `no_indBlock_of_ih`. No
generator and no fuel can change this.

Counterpart: none.
-/

namespace EraseProof

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
  {lps : List Lean.Name} {Is : Fin ι.nsorts → Lean.InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Lean.ConstructorVal}
  {Rs : Fin ι.nsorts → Lean.RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}

/-- A block in `Prop` with a recursive field does not eliminate into every sort. -/
theorem not_leanLargeElim_of_rec {I : Metalean.Inductive ζ ι} (hl : I.level = .zero) {t : Fin ι.nsorts}
    {c : Fin (ι.nctors t)} (hr : (ι.ctors t c).nrecFields ≠ 0) : ¬ LeanLargeElim I := by
  rintro (h | h)
  · rw [hl] at h
    have := h (fun _ => 0)
    exact absurd (show (1 : Nat) ≤ 0 from this) (by decide)
  · exact hr (h.no_recursive t c)

/-- **A block in `Prop` with an induction hypothesis eliminates into `Prop` only**: the minor premise of the constructor `c` has
more binders than the constructor has fields. -/
theorem recursor_levels_of_ih (h : IndBlock E B η lps Is Cs Rs orders) (hl : (E.get η).block.level = .zero)
    (s t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (hih : (Cs t c).numFields < Erasure.minorArity (Rs s).type
      (ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val)) :
    (Rs s).levelParams = lps := by
  have hf := (h.ctor t c).2.2.2.2.2.1
  rw [h.minors s t c] at hih
  exact (h.recr s).2.2.2.1 (not_leanLargeElim_of_rec hl (t := t) (c := c) (by omega))

/-- **The obstacle at `Acc`**: no `IndBlock` in `Prop` has a recursor with one more level parameter and an induction
hypothesis. -/
theorem no_indBlock_of_ih (hl : (E.get η).block.level = .zero) (s t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (hih : (Cs t c).numFields < Erasure.minorArity (Rs s).type
      (ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val))
    {u : Lean.Name} (hu : (Rs s).levelParams = u :: lps) : ¬ IndBlock E B η lps Is Cs Rs orders := by
  intro h
  have := congrArg List.length (hu.symm.trans (recursor_levels_of_ih h hl s t c hih))
  simp at this

/-- Lean's data of `Acc` meets the premises of `no_indBlock_of_ih`: one more level parameter, two fields, a minor premise with
three binders. -/
def accData : Lean.MetaM Bool := do
  let env ← Lean.getEnv
  match env.find? ``Acc, env.find? ``Acc.intro, env.find? ``Acc.rec with
  | some (.inductInfo i), some (.ctorInfo c), some (.recInfo r) =>
    return r.levelParams.length == i.levelParams.length + 1 && r.levelParams.tail == i.levelParams && c.numFields == 2 &&
      Erasure.minorArity r.type (i.numParams + 1) == 3
  | _, _, _ => return false

/-- info: true -/
#guard_msgs in
#eval accData

end EraseProof
