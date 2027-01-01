import NaturalModel.Er.Gen.StdOf

/-!
# The declarations of a block in the order of `ProgEnv`

`ProgEnv.induct` adds the declarations of a block as `IndBlock.decls` has them, newest first: the recursors, the constructors and the
types, each in the order of the block (`Nat.rec, Nat.zero, Nat.succ, Nat`). An export read backwards has `Nat.succ` before `Nat.zero`.
`normal` puts the declarations of every block in the order of `ProgEnv`, at the place of the first type of the block. It is a
computation on the declarations. If it gives the same declarations (`(normal P).Perm P`, decidable, true if every block of `P` is
complete), then no name changes its declaration (`findDecl_normal`), and the constants keep their order (`young_normal`), so what the
eraser and the class read of the program is the same.
-/

set_option autoImplicit false

namespace TypingLink

open Lean (ConstantInfo InductiveVal Name mkRecName)
open EraseProof (findDecl)
open NaturalModel.E4.Gen.Mach (posP isConstD SameOrd)

/-- The declarations of the block of the type `v`, in the order of `IndBlock.decls`, looked up in `D`. -/
def blockOf (D : List ConstantInfo) (v : InductiveVal) : List ConstantInfo :=
  (v.all.filterMap fun t => match findDecl D (mkRecName t) with | some (.recInfo r) => some (.recInfo r) | _ => none) ++
    (v.all.flatMap fun t => match findDecl D t with
      | some (.inductInfo i) => i.ctors.filterMap fun c => match findDecl D c with | some (.ctorInfo k) => some (.ctorInfo k) | _ => none
      | _ => List.nil) ++
    v.all.filterMap fun t => match findDecl D t with | some (.inductInfo i) => some (.inductInfo i) | _ => none

/-- Every block stands at its first type; its other declarations are left out. -/
def normalIn (D : List ConstantInfo) : List ConstantInfo → List ConstantInfo
  | [] => List.nil
  | .inductInfo v :: P => (if v.all.head? = some v.name then blockOf D v else List.nil) ++ normalIn D P
  | .ctorInfo _ :: P => normalIn D P
  | .recInfo _ :: P => normalIn D P
  | .axiomInfo v :: P => .axiomInfo v :: normalIn D P
  | .defnInfo v :: P => .defnInfo v :: normalIn D P
  | .thmInfo v :: P => .thmInfo v :: normalIn D P
  | .opaqueInfo v :: P => .opaqueInfo v :: normalIn D P
  | .quotInfo v :: P => .quotInfo v :: normalIn D P

/-- **The declarations with every block in the order of `ProgEnv`.** -/
def normal (P : List ConstantInfo) : List ConstantInfo := normalIn P P

/-! ## Lookup -/

theorem findDecl_iff {P : List ConstantInfo} (hn : (P.map (·.name)).Nodup) {c : Name} {ci : ConstantInfo} :
    findDecl P c = some ci ↔ ci ∈ P ∧ ci.name = c := by
  refine ⟨fun h => EraseProof.findDecl_eq_some h, fun ⟨h, hc⟩ => ?_⟩
  induction P with
  | nil => cases h
  | cons d P ih =>
    rw [EraseProof.findDecl_cons]
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · rw [ite_eq_left hc]
    · have : d.name ≠ c := fun e => hn.1 (List.mem_map.mpr ⟨ci, h, hc.trans e.symm⟩)
      rw [ite_eq_right this]
      exact ih hn.2 ⟨h, hc⟩ h

/-- Lists with the same declarations have the same lookup. -/
theorem findDecl_perm {P Q : List ConstantInfo} (h : Q.Perm P) (hn : (P.map (·.name)).Nodup) : findDecl Q = findDecl P := by
  have hn' : (Q.map (·.name)).Nodup := (h.map _).nodup_iff.mpr hn
  funext c
  apply Option.ext
  intro ci
  rw [findDecl_iff hn, findDecl_iff hn', h.mem_iff]

theorem findDecl_normal {P : List ConstantInfo} (h : (normal P).Perm P) (hn : ((normal P).map (·.name)).Nodup) :
    findDecl (normal P) = findDecl P :=
  findDecl_perm h ((h.map _).nodup_iff.mp hn)

/-- A new constant stays in front. -/
theorem blockOf_defn {P : List ConstantInfo} {d : Lean.DefinitionVal} (h : findDecl P d.name = none) (v : InductiveVal) :
    blockOf (.defnInfo d :: P) v = blockOf P v := by
  have key : ∀ c, findDecl (.defnInfo d :: P) c = if d.name = c then some (.defnInfo d) else findDecl P c :=
    EraseProof.findDecl_cons _ _
  unfold blockOf
  congr 1
  · congr 1
    · congr 1; funext t; rw [key]
      by_cases ht : d.name = mkRecName t
      · rw [ite_eq_left ht]; rw [ht] at h; rw [h]
      · rw [ite_eq_right ht]
    · congr 1; funext t; rw [key]
      by_cases ht : d.name = t
      · rw [ite_eq_left ht]; rw [ht] at h; rw [h]
      · rw [ite_eq_right ht]
        split
        · congr 1; funext c; rw [key]
          by_cases hc : d.name = c
          · rw [ite_eq_left hc]; rw [hc] at h; rw [h]
          · rw [ite_eq_right hc]
        · rfl
  · congr 1; funext t; rw [key]
    by_cases ht : d.name = t
    · rw [ite_eq_left ht]; rw [ht] at h; rw [h]
    · rw [ite_eq_right ht]

theorem normalIn_defn {P : List ConstantInfo} {d : Lean.DefinitionVal} (h : findDecl P d.name = none) :
    ∀ L, normalIn (.defnInfo d :: P) L = normalIn P L
  | [] => rfl
  | .inductInfo v :: L => by simp only [normalIn, blockOf_defn h v, normalIn_defn h L]
  | .ctorInfo _ :: L => normalIn_defn h L
  | .recInfo _ :: L => normalIn_defn h L
  | .axiomInfo v :: L => congrArg (List.cons _) (normalIn_defn h L)
  | .defnInfo v :: L => congrArg (List.cons _) (normalIn_defn h L)
  | .thmInfo v :: L => congrArg (List.cons _) (normalIn_defn h L)
  | .opaqueInfo v :: L => congrArg (List.cons _) (normalIn_defn h L)
  | .quotInfo v :: L => congrArg (List.cons _) (normalIn_defn h L)

theorem normal_defn {P : List ConstantInfo} {d : Lean.DefinitionVal} (h : findDecl P d.name = none) :
    normal (.defnInfo d :: P) = .defnInfo d :: normal P :=
  congrArg (List.cons _) (normalIn_defn h P)

/-! ## The order of the constants -/

theorem blockOf_filter (D : List ConstantInfo) (v : InductiveVal) : (blockOf D v).filter isConstD = List.nil := by
  rw [List.filter_eq_nil_iff]
  intro ci h
  simp only [blockOf, List.mem_append, List.mem_filterMap, List.mem_flatMap] at h
  rcases h with (⟨t, -, h⟩ | ⟨t, -, h⟩) | ⟨t, -, h⟩
  · split at h <;> cases h; simp [isConstD]
  · split at h
    · obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
      split at h <;> cases h; simp [isConstD]
    · cases h
  · split at h <;> cases h; simp [isConstD]

theorem normalIn_filter (D : List ConstantInfo) : ∀ P, (normalIn D P).filter isConstD = P.filter isConstD
  | [] => rfl
  | .inductInfo v :: P => by
    rw [normalIn, List.filter_append, normalIn_filter D P]
    split
    · rw [blockOf_filter]; rfl
    · rfl
  | .ctorInfo _ :: P => normalIn_filter D P
  | .recInfo _ :: P => normalIn_filter D P
  | .quotInfo _ :: P => normalIn_filter D P
  | .axiomInfo v :: P => congrArg (List.cons (ConstantInfo.axiomInfo v)) (normalIn_filter D P)
  | .defnInfo v :: P => congrArg (List.cons (ConstantInfo.defnInfo v)) (normalIn_filter D P)
  | .thmInfo v :: P => congrArg (List.cons (ConstantInfo.thmInfo v)) (normalIn_filter D P)
  | .opaqueInfo v :: P => congrArg (List.cons (ConstantInfo.opaqueInfo v)) (normalIn_filter D P)

theorem SameOrd.symm' {f g : Name → Option ℕ} (h : SameOrd f g) : SameOrd g f :=
  ⟨fun c => (h.1 c).symm, fun c d a b a' b' h1 h2 h3 h4 => (h.2 c d a' b' a b h3 h4 h1 h2).symm⟩

theorem SameOrd.trans' {f g k : Name → Option ℕ} (h : SameOrd f g) (h' : SameOrd g k) : SameOrd f k := by
  refine ⟨fun c => (h.1 c).trans (h'.1 c), fun c d a b a' b' h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((h.1 c).symm.trans (by rw [h1]; rfl))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((h.1 d).symm.trans (by rw [h2]; rfl))
  exact (h.2 c d a b x y h1 h2 hx hy).trans (h'.2 c d x y a' b' hx hy h3 h4)

theorem posP_none : ∀ {P : List ConstantInfo} {c : Name}, c ∉ P.map (·.name) → posP P c = none
  | [], _, _ => rfl
  | ci :: P, c, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    show (if ci.name = c then _ else (posP P c).map (· + 1)) = none
    rw [ite_eq_right (Ne.symm h.1), posP_none h.2]; rfl

/-- The order of the constants is that of the list of the constants. -/
theorem sameOrd_filter : ∀ {P : List ConstantInfo}, (P.map (·.name)).Nodup → SameOrd (posP P) (posP (P.filter isConstD))
  | [], _ => ⟨fun _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | ci :: P, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := sameOrd_filter h.2
    have h1 : ∀ c, c ≠ ci.name → posP (ci :: P) c = (posP P c).map (· + 1) := fun c hc => by
      show (if ci.name = c then _ else _) = _; rw [ite_eq_right (Ne.symm hc)]
    cases hk : isConstD ci with
    | true =>
      rw [List.filter_cons_of_pos hk]
      refine ih.one ci.name ?_ ?_ h1 fun c hc => ?_
      · show (if ci.name = ci.name then _ else _) = _; rw [ite_eq_left rfl, ite_eq_left hk]
      · show (if ci.name = ci.name then _ else _) = _; rw [ite_eq_left rfl, ite_eq_left hk]
      · show (if ci.name = c then _ else _) = _; rw [ite_eq_right (Ne.symm hc)]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk])]
      refine ih.block (List.cons ci.name List.nil) 0 (fun c hc => ?_) (fun c hc => ?_) (fun c hc => h1 c (by simpa using hc))
        fun c _ => by simp
      · obtain rfl := List.mem_singleton.mp hc
        show (if ci.name = ci.name then _ else _) = _; rw [ite_eq_left rfl, ite_eq_right (by simp [hk])]
      · obtain rfl := List.mem_singleton.mp hc
        refine posP_none fun hm => h.1 ?_
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨d, (List.mem_filter.mp hd).1, he⟩

/-- **The constants keep their order.** -/
theorem sameOrd_normal {P : List ConstantInfo} (h : (normal P).Perm P) (hn : ((normal P).map (·.name)).Nodup) :
    SameOrd (posP (normal P)) (posP P) := by
  have h1 := sameOrd_filter hn
  rw [normal, normalIn_filter] at h1
  exact SameOrd.trans' h1 (SameOrd.symm' (sameOrd_filter ((h.map _).nodup_iff.mp hn)))

end TypingLink
