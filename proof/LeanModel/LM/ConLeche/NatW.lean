import LM.Interface

/-!
# The natural numbers of a `LeanModel`

In every `LM.LeanModel` the W-type of the polynomial `1 + X` (one index, two shapes, `0` and `1`
recursive positions, all codes finite enumerations) is a natural-number object: the numerals
`numW n` are injective and exhaust it (`numW_bijective`), from the good-algebra property
`sup_good` alone. `natWEquiv : ℕ ≃ El natW` is the first-order reading of the interface's natural
numbers; `natW_unique`: a map out of `ℕ` that sends `0` and the successor to `zeroW` and `succW`
is `numW`.
-/

namespace LM

universe w

namespace LeanModel

variable (M : LeanModel.{w})

/-- The polynomial `1 + X` at level `0`: index `Fin 1`, shapes `Fin 2`, positions `Fin 0` and
`Fin 1`. -/
noncomputable def natPoly : M.Poly 0 where
  lI := 1
  lA := 1
  lB := 1
  hI := le_rfl
  hA := le_rfl
  hB := le_rfl
  I := M.fin 1
  A _ := M.fin 2
  B _ a := M.fin (if M.finEquiv 2 a = 0 then 0 else 1)
  src i _ _ := i

/-- The index. -/
noncomputable def natStar : M.El (M.natPoly).I := (M.finEquiv 1).symm 0

/-- The shapes `zero` and `succ`. -/
noncomputable def zeroA : M.El ((M.natPoly).A M.natStar) := (M.finEquiv 2).symm 0
noncomputable def succA : M.El ((M.natPoly).A M.natStar) := (M.finEquiv 2).symm 1

/-- The interface's natural numbers. -/
noncomputable abbrev natW : M.U 1 := M.W M.natPoly M.natStar

theorem natStar_eq (i : M.El (M.natPoly).I) : i = M.natStar :=
  (M.finEquiv 1).injective (Subsingleton.elim _ _)

/-- No position at `zero`. -/
theorem isEmpty_zero : IsEmpty (M.El ((M.natPoly).B M.natStar M.zeroA)) :=
  ⟨fun b => Fin.elim0 (Fin.cast (by simp [zeroA]) (M.finEquiv _ b))⟩

/-- One position at `succ`. -/
noncomputable def succPos : M.El ((M.natPoly).B M.natStar M.succA) :=
  (M.finEquiv _).symm (Fin.cast (by simp [succA]) (0 : Fin 1))

theorem succPos_eq (b : M.El ((M.natPoly).B M.natStar M.succA)) : b = M.succPos :=
  (M.finEquiv _).injective (by
    have : Subsingleton (Fin (if M.finEquiv 2 M.succA = 0 then 0 else 1)) := by
      simp [succA]; infer_instance
    exact Subsingleton.elim _ _)

/-- Zero. -/
noncomputable def zeroW : M.El M.natW :=
  M.sup M.natPoly M.zeroA fun b => (M.isEmpty_zero.false b).elim

/-- The successor. -/
noncomputable def succW (x : M.El M.natW) : M.El M.natW :=
  M.sup M.natPoly M.succA fun _ => x

/-- The numerals. -/
noncomputable def numW : Nat → M.El M.natW
  | 0 => M.zeroW
  | k + 1 => M.succW (numW k)

theorem zeroA_ne_succA : M.zeroA ≠ M.succA := fun h => by
  have := congrArg (M.finEquiv 2) h
  simp [zeroA, succA] at this

theorem numW_injective : Function.Injective M.numW := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact absurd ((M.sup_good M.natPoly).inj h).1 M.zeroA_ne_succA
  | succ m ih =>
    cases n with
    | zero => exact absurd ((M.sup_good M.natPoly).inj h).1.symm M.zeroA_ne_succA
    | succ n =>
      have h2 := eq_of_heq ((M.sup_good M.natPoly).inj h).2
      exact congrArg Nat.succ (ih (congrFun h2 M.succPos))

theorem numW_surjective : Function.Surjective M.numW := by
  suffices key : ∀ i (x : M.El (M.W M.natPoly i)), i = M.natStar → ∃ n, HEq (M.numW n) x by
    intro x
    obtain ⟨n, hn⟩ := key M.natStar x rfl
    exact ⟨n, eq_of_heq hn⟩
  refine (M.sup_good M.natPoly).ind (fun i x => i = M.natStar → ∃ n, HEq (M.numW n) x) ?_
  intro i a f ih h
  subst h
  have ha : a = M.zeroA ∨ a = M.succA := by
    have : M.finEquiv 2 a = 0 ∨ M.finEquiv 2 a = 1 := by omega
    rcases this with h0 | h1
    · left; rw [zeroA, ← h0]; exact ((M.finEquiv 2).symm_apply_apply a).symm
    · right; rw [succA, ← h1]; exact ((M.finEquiv 2).symm_apply_apply a).symm
  rcases ha with rfl | rfl
  · refine ⟨0, heq_of_eq ?_⟩
    show M.sup M.natPoly M.zeroA _ = M.sup M.natPoly M.zeroA f
    congr 1
    funext b
    exact (M.isEmpty_zero.false b).elim
  · obtain ⟨n, hn⟩ := ih M.succPos rfl
    refine ⟨n + 1, heq_of_eq ?_⟩
    show M.sup M.natPoly M.succA _ = M.sup M.natPoly M.succA f
    congr 1
    funext b
    rw [M.succPos_eq b]
    exact eq_of_heq hn

theorem numW_bijective : Function.Bijective M.numW := ⟨M.numW_injective, M.numW_surjective⟩

/-- **The first-order reading of the interface's natural numbers.** -/
noncomputable def natWEquiv : Nat ≃ M.El M.natW := Equiv.ofBijective _ M.numW_bijective

theorem natWEquiv_apply (n : Nat) : M.natWEquiv n = M.numW n := rfl

/-- The numerals are the unique map out of `ℕ` respecting zero and successor. -/
theorem natW_unique (g : Nat → M.El M.natW) (h0 : g 0 = M.zeroW)
    (hs : ∀ n, g (n + 1) = M.succW (g n)) (n : Nat) : g n = M.numW n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih]; rfl

end LeanModel

end LM
