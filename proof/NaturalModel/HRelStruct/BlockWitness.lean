import NaturalModel.HRelStruct.BoolBlock

/-!
# Satisfiability of the per-model block hypotheses

Head semantics on any `StructModel` that satisfy the hypotheses on one model of the block rules:
`selHeadSem` satisfies `EqRecValid` and `BoolValid` (and gives the first constructor of every block
the value `none`), `iffHeadSem` satisfies `IffRecValid` (with the same constructor values). These
witness that each hypothesis can hold; they are not claimed to satisfy Metalean's `HeadSound`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs}

/-- A non-proof object: the value of `Sort 1`. -/
noncomputable def objOne (N : StructModel.{w}) : N.Obj := N.tyVal ⟨1, N.univ 0⟩

theorem objOne_ne_none (N : StructModel.{w}) : objOne N ≠ none := by
  unfold objOne
  rw [N.tyVal_eq]
  exact Option.some_ne_none _

/-- The constructor values: `none` for the first constructor, `objOne` for the others. -/
noncomputable def selCtor (N : StructModel.{w}) {k : Nat} (c : Fin k) : N.Obj :=
  if c.val = 0 then none else objOne N

open Classical in
/-- A head semantics whose recursor selects the minor premise of the first or second constructor by
the major premise's value. -/
noncomputable def selHeadSem (ζ : Sigs) (N : StructModel.{w}) : HeadSem ζ N where
  const _ _ := none
  ind _ _ _ _ _ := none
  ctor _ _ c _ _ _ _ := selCtor N c
  recr := fun {ι} _ s _ _ _ _ mins _ maj =>
    if h : 1 < ι.nctors s ∧ maj = objOne N then mins s ⟨1, h.1⟩
    else if h0 : 0 < ι.nctors s then mins s ⟨0, h0⟩ else none
  quot _ _ _ _ := none
  quotMk _ _ _ _ _ := none
  quotLift _ _ _ _ _ _ _ _ _ := none
  quotInd _ _ _ _ _ _ _ := none

open Classical in
/-- A head semantics whose recursor applies the minor premise of the first constructor to two
proofs. -/
noncomputable def iffHeadSem (ζ : Sigs) (N : StructModel.{w}) : HeadSem ζ N where
  const _ _ := none
  ind _ _ _ _ _ := none
  ctor _ _ c _ _ _ _ := selCtor N c
  recr := fun {ι} _ s _ _ _ _ mins _ _ =>
    if h0 : 0 < ι.nctors s then N.app (N.app (mins s ⟨0, h0⟩) none) none else none
  quot _ _ _ _ := none
  quotMk _ _ _ _ _ := none
  quotLift _ _ _ _ _ _ _ _ _ := none
  quotInd _ _ _ _ _ _ _ := none

theorem selHeadSem_eqRecValid (N : StructModel.{w}) (η : Head ζ (.inductive Eq.sig)) :
    EqRecValid (selHeadSem ζ N) η := by
  classical
  intro us l ps ms mins is maj _ _ _
  show (if h : 1 < Eq.sig.nctors 0 ∧ maj = objOne N then mins 0 ⟨1, h.1⟩
    else if h0 : 0 < Eq.sig.nctors 0 then mins 0 ⟨0, h0⟩ else none) = mins 0 0
  have hn : ¬ (1 < Eq.sig.nctors 0 ∧ maj = objOne N) := fun h => absurd h.1 (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_left_of_eq_true (eq_true (by decide))]
  rfl

theorem selHeadSem_ctor_eq (N : StructModel.{w}) (η : Head ζ (.inductive Eq.sig)) :
    ∀ us ps fds recFds, (selHeadSem ζ N).ctor η 0 0 us ps fds recFds = none :=
  fun _ _ _ _ => rfl

theorem iffHeadSem_iffRecValid (N : StructModel.{w}) (η : Head ζ (.inductive Iff.sig)) :
    IffRecValid (iffHeadSem ζ N) η := by
  intro us l ps ms mins is maj _ _ _
  show (if h0 : 0 < Iff.sig.nctors 0 then N.app (N.app (mins 0 ⟨0, h0⟩) none) none else none) = _
  rw [dite_eq_left_of_eq_true (eq_true (by decide))]
  rfl

theorem iffHeadSem_ctor_eq (N : StructModel.{w}) (η : Head ζ (.inductive Iff.sig)) :
    ∀ us ps fds recFds, (iffHeadSem ζ N).ctor η 0 0 us ps fds recFds = none :=
  fun _ _ _ _ => rfl

theorem selHeadSem_boolValid (N : StructModel.{w}) (η : Head ζ (.inductive Bool.sig)) :
    BoolValid (selHeadSem ζ N) η where
  inj us := by
    show selCtor N (0 : Fin 2) ≠ selCtor N (1 : Fin 2)
    unfold selCtor
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    exact (objOne_ne_none N).symm
  recr us l ps ms mins is c := by
    classical
    show (if h : 1 < Bool.sig.nctors 0 ∧ selCtor N c = objOne N then mins 0 ⟨1, h.1⟩
      else if h0 : 0 < Bool.sig.nctors 0 then mins 0 ⟨0, h0⟩ else none) = mins 0 c
    fin_cases c
    · have hn : ¬ (1 < Bool.sig.nctors 0 ∧ selCtor N (⟨0, by decide⟩ : Fin 2) = objOne N) :=
        fun h => objOne_ne_none N (h.2.symm.trans (by simp [selCtor]))
      rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_left_of_eq_true (eq_true (by decide))]
    · have hy : 1 < Bool.sig.nctors 0 ∧ selCtor N (⟨1, by decide⟩ : Fin 2) = objOne N :=
        ⟨by decide, by simp [selCtor]⟩
      rw [dite_eq_left_of_eq_true (eq_true hy)]

end NaturalModel.HRelStruct
