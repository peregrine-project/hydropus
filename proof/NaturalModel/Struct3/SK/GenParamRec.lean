import NaturalModel.Struct3.SK.GenParam
import NaturalModel.Struct3.SK.IndIota

/-!
# The value of the recursor of the generic class at a tree

For a block of `genSig` (no recursive fields), the recursor at the tree with constructor `c` and
fields `fv` is the minor premise of `c` applied to `fv` (`recVal_supG`), and at a member of the
inductive type of the block it is so for a tree whose code is that member (`recr_valG`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics

universe w

variable {nl np N : Nat} {k : Fin N → Nat}
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSig nl np N k)} {us : Fin nl → Nat} {pv : Fin np → M.Obj} {S : SmallModelK M}

theorem append_zeroG {α : Type*} {n : Nat} (γ : Fin n → α) (x : Fin 0 → α) :
    Fin.append γ x = γ := funext fun i => Fin.append_left γ x i

/-- The recursor at a tree with constructor `a.1` and fields `a.2.1`. -/
theorem recVal_supG (u : Nat) (mins : (s : Fin 1) → Fin N → M.Obj)
    (x : IdxSet M (genSig nl np N k)) (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv x a) →
      Metalean.StructSemantics.Block.Tree E M H I us pv
        (Metalean.StructSemantics.Block.src E M H I us pv x a b)) :
    Block.recVal E M H I us pv S u mins x (.sup x a ch) = appChain (mins x.1 a.1) a.2.1 := by
  rw [Block.recVal_sup]
  simp only [append_zeroG]

section member

variable {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

/-- A member of the type of the block is the value of a tree. -/
theorem mem_treeValG (iv : Fin 0 → M.Obj) {o : M.Obj}
    (hmem : M.Mem o (M.decode (Block.indVal E M H I us pv S 0 iv))) :
    ∃ t, o = Block.treeVal E M H I us pv S ⟨0, iv⟩ t := by
  have hD : Block.indVal E M H I us pv S 0 iv = M.tyVal ⟨lev + 1, S.codeK (hs ⟨0, iv⟩)⟩ := by
    unfold Block.indVal
    rw [hL]
    dsimp only
    rw [dite_eq_left (hs _)]
  rw [hD, M.decode_tyVal] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨(S.codeKEquiv (hs ⟨0, iv⟩)) y, ?_⟩
  unfold Block.treeVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs, Equiv.symm_apply_apply, hy]

/-- **The recursor at a member of the type of the block**: the minor premise of the constructor
of a tree whose value is the member, applied to its fields. -/
theorem recr_valG (u : Nat) (mv : Fin 1 → M.Obj) (mins : (s : Fin 1) → Fin N → M.Obj)
    (iv : Fin 0 → M.Obj) {o : M.Obj}
    (hmem : M.Mem o (M.decode (Block.indVal E M H I us pv S 0 iv))) :
    ∃ (a : Metalean.StructSemantics.Block.Shape E M H I us pv ⟨0, iv⟩) (ch : _),
      o = Block.treeVal E M H I us pv S ⟨0, iv⟩ (.sup _ a ch) ∧
      recrVal S ζ E H _ I 0 us u pv mv mins iv o = appChain (mins 0 a.1) a.2.1 := by
  obtain ⟨t, rfl⟩ := mem_treeValG hL hs iv hmem
  rw [Block.recrVal_treeVal hL hs u mv mins 0 iv t]
  cases t with
  | sup x a ch => exact ⟨a, ch, rfl, recVal_supG u mins _ a ch⟩

end member

end NaturalModel.Struct3.SK.GP
