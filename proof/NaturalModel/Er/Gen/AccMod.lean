import NaturalModel.Er.Gen.AccClose
import NaturalModel.Er.Gen.SrcModel

/-!
# The output of the traversal and the model

Lemmas for the comparison of the closed output of a node, without names of binders, with `srcM`: positions in the scope
(`posZ`), numerals, and the steps of the model.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.Anon (an anL anB anD anL_eq)

/-! ## Positions -/

theorem posZ_cons_self {y : FVarId} {zs : List (Option FVarId)} : Mod.posZ (some y :: zs) y = 0 := by
  unfold Mod.posZ
  rw [(fvarId_beq_iff _ _).2 rfl]; rfl

theorem posZ_cons_ne {y z : FVarId} {zs : List (Option FVarId)} (h : z ≠ y) :
    Mod.posZ (some z :: zs) y = Mod.posZ zs y + 1 := by
  rw [Mod.posZ]
  split
  · rename_i h'; exact absurd ((fvarId_beq_iff _ _).1 h') h
  · rfl

/-- A variable of the scope becomes the index of its first entry. -/
theorem closeAt_pos {y : FVarId} : ∀ {zs : List (Option FVarId)} (d : Nat), some y ∈ zs →
    closeAt d zs (.fvar y) = .bvar (d + Mod.posZ zs y)
  | .nil, _, h => nomatch h
  | none :: zs, d, h => by
    have h' := (List.mem_cons.1 h).resolve_left (by simp)
    rw [closeAt, closeAt_pos (d + 1) h', Mod.posZ]
    congr 1; omega
  | some z :: zs, d, h => by
    by_cases hz : z = y
    · subst hz
      rw [closeAt, posZ_cons_self, show toBvar z d (.fvar z) = .bvar d by
        unfold toBvar; rw [ite_eq_left ((fvarId_beq_iff _ _).2 rfl)], closeAt_bvar]
      rfl
    · have h' := (List.mem_cons.1 h).resolve_left (by simpa using fun e => hz e.symm)
      rw [closeAt, posZ_cons_ne hz, show toBvar z d (.fvar y) = .fvar y by
        unfold toBvar; rw [ite_eq_right fun e => hz ((fvarId_beq_iff _ _).1 e).symm], closeAt_pos (d + 1) h']
      congr 1; omega

theorem posZ_map {π : FVarId → FVarId} {x : FVarId} : ∀ {zs : List (Option FVarId)}, some x ∈ zs →
    (∀ y, some y ∈ zs → π y = π x → y = x) → Mod.posZ (zs.map (Option.map π)) (π x) = Mod.posZ zs x
  | .nil, h, _ => nomatch h
  | none :: zs, h, hi => by
    simp only [List.map_cons, Option.map_none, Mod.posZ]
    rw [posZ_map ((List.mem_cons.1 h).resolve_left (by simp)) fun y hy => hi y (.tail _ hy)]
  | some z :: zs, h, hi => by
    simp only [List.map_cons, Option.map_some]
    by_cases hz : z = x
    · subst hz; rw [posZ_cons_self, posZ_cons_self]
    · rw [posZ_cons_ne hz, posZ_cons_ne fun e => hz (hi z (.head _) e),
        posZ_map ((List.mem_cons.1 h).resolve_left (by simpa using fun e => hz e.symm)) fun y hy => hi y (.tail _ hy)]

theorem posZ_left {x : FVarId} {zs' : List (Option FVarId)} : ∀ {zs : List (Option FVarId)}, some x ∈ zs →
    Mod.posZ (zs ++ zs') x = Mod.posZ zs x
  | .nil, h => nomatch h
  | none :: zs, h => by
    simp only [List.cons_append, Mod.posZ]
    rw [posZ_left ((List.mem_cons.1 h).resolve_left (by simp))]
  | some z :: zs, h => by
    by_cases hz : z = x
    · subst hz; rw [List.cons_append, posZ_cons_self, posZ_cons_self]
    · rw [List.cons_append, posZ_cons_ne hz, posZ_cons_ne hz,
        posZ_left ((List.mem_cons.1 h).resolve_left (by simpa using fun e => hz e.symm))]

theorem posZ_right {x : FVarId} {zs' : List (Option FVarId)} : ∀ {zs : List (Option FVarId)}, some x ∉ zs →
    Mod.posZ (zs ++ zs') x = zs.length + Mod.posZ zs' x
  | .nil, _ => by simp
  | none :: zs, h => by
    simp only [List.cons_append, Mod.posZ, List.length_cons]
    rw [posZ_right fun h' => h (.tail _ h')]; omega
  | some z :: zs, h => by
    have hz : z ≠ x := by rintro rfl; exact h (.head _)
    rw [List.cons_append, posZ_cons_ne hz, posZ_right fun h' => h (.tail _ h'), List.length_cons]; omega

/-- The variables of the members of a block, in the scope of the output. -/
def selfZ (self : List (Name × FVarId)) : List (Option FVarId) := self.map fun q => some q.2

theorem posZ_self {m : Name} {x : FVarId} : ∀ {self : List (Name × FVarId)}, (m, x) ∈ self → (self.map (·.1)).Nodup →
    (self.map (·.2)).Nodup → Mod.posZ (selfZ self) x = (self.map (·.1)).idxOf m
  | .nil, h, _, _ => nomatch h
  | (n, y) :: self, h, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    simp only [selfZ, List.map_cons]
    rcases List.mem_cons.1 h with h | h
    · cases h; rw [posZ_cons_self, List.idxOf_cons_self]
    · have hn : n ≠ m := by rintro rfl; exact h1.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      have hy : y ≠ x := by rintro rfl; exact h2.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [posZ_cons_ne hy, List.idxOf_cons_ne _ hn]
      exact congrArg (· + 1) (posZ_self h h1.2 h2.2)

theorem closeAt_append : ∀ (zs zs' : List (Option FVarId)) (d : Nat) (t : LBTerm),
    closeAt d (zs ++ zs') t = closeAt (d + zs.length) zs' (closeAt d zs t)
  | .nil, _, _, _ => rfl
  | none :: zs, zs', d, t => by
    rw [List.cons_append, closeAt, closeAt, closeAt_append zs zs', List.length_cons, Nat.add_right_comm, Nat.add_assoc]
  | some z :: zs, zs', d, t => by
    rw [List.cons_append, closeAt, closeAt, closeAt_append zs zs', List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-! ## Numerals -/

theorem isNum_num {i : InductiveId} : ∀ {n : Nat} {t : LBTerm}, isNum i n t = true → an t = Mod.num i n
  | 0, t, h => by
    unfold isNum at h
    split at h
    · rw [iidB_eq h]; rfl
    · rename_i e; cases e
    · cases h
  | n + 1, t, h => by
    unfold isNum at h
    split at h
    · rename_i e; cases e
    · rename_i e
      cases e
      rw [Bool.and_eq_true] at h
      rw [iidB_eq h.1]
      show LBTerm.app (.construct i 1 .nil) (an _) = .app _ _
      rw [isNum_num h.2]
    · cases h

/-! ## The steps of the model -/

variable {decls : List ConstantInfo} {mem : List Name} {f : Nat} {zs : List (Option FVarId)} {ls : List Local} {k : Nat} {e : Expr}

theorem srcM_box (h : Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok true) : srcM decls mem (f + 1) true zs ls k e = .box := by
  show Mod.step decls mem _ true zs ls k e = _
  unfold Mod.step
  rw [h]

theorem srcM_false : srcM decls mem (f + 1) false zs ls k e = Mod.node decls mem (srcM decls mem f) zs ls k e := by
  show Mod.step decls mem _ false zs ls k e = _
  unfold Mod.step
  cases Pure.isErasable ⟨decls⟩ oracleFuel ls e <;> rfl

theorem srcM_chk (h : Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false) :
    srcM decls mem f true zs ls k e = srcM decls mem f false zs ls k e := by
  cases f with
  | zero => rfl
  | succ f =>
    rw [srcM_false]
    show Mod.step decls mem _ true zs ls k e = _
    unfold Mod.step
    rw [h]

theorem an_mkApps' (t : LBTerm) (as : List LBTerm) : an (mkApps t as) = mkApps (an t) (as.map an) :=
  NaturalModel.Struct3.Anon.an_mkApps as t

end NaturalModel.E4.Gen
