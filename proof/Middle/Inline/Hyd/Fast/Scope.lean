import LcnfProof.Sim.Subst
import Middle.Inline.KcDefs
import Std.Data.TreeMap.Lemmas

/-!
# The reducers of λpure in the depth of a term

Three passes on λpure walk over the rest of the code, or over all that is known, at each `let`. That is quadratic in the length of a body.

* `deadC` searches the rest for each variable: `deadCF` returns the set of the variables that the result mentions (`Uses`).
* `kcC` and `knownC` filter the list of the known values at each binder: `kcCF` and `knownCF` keep them in a persistent map with an index of
  the variables that a value mentions (`KF`).

Each has its equation, and `@[csimp]` lets the compiler use it in the modules that import this one.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast

/-! ## A persistent map

A `Std.HashMap` that is still in use elsewhere is copied when it changes, so it is no good for a scope that several branches extend. -/

/-- A map with the keys sorted by their hash. -/
structure PM (α β : Type) where
  T : Std.TreeMap UInt64 (List (α × β)) := {}

namespace PM
variable {α β : Type} [BEq α] [Hashable α]

def empty : PM α β := ⟨{}⟩

def bucket (m : PM α β) (x : α) : List (α × β) := match m.T[hash x]? with
  | some l => l
  | none => .nil

def get (m : PM α β) (x : α) : Option β := (m.bucket x).lookup x

def insert (m : PM α β) (x : α) (v : β) : PM α β := ⟨m.T.insert (hash x) ((x, v) :: (m.bucket x).filter (!·.1 == x))⟩

def erase (m : PM α β) (x : α) : PM α β := match m.T[hash x]? with
  | some l => ⟨m.T.insert (hash x) (l.filter (!·.1 == x))⟩
  | none => m

theorem lookup_filter [LawfulBEq α] [DecidableEq α] (x y : α) : ∀ l : List (α × β),
    (l.filter (!·.1 == x)).lookup y = if x = y then none else l.lookup y
  | [] => by simp
  | (z, v) :: l => by
    have ih := lookup_filter x y l
    rw [List.filter_cons]
    by_cases hz : z = x
    · subst hz
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih, List.lookup_cons]
      by_cases hy : z = y
      · simp [hy]
      · simp [hy, beq_eq_false_iff_ne.2 (Ne.symm hy)]
    · simp only [beq_eq_false_iff_ne.2 hz, Bool.not_false, ↓reduceIte, List.lookup_cons, ih]
      by_cases hy : y = z
      · subst hy; simp [Ne.symm hz]
      · simp [beq_eq_false_iff_ne.2 hy]

@[simp] theorem get_empty (x : α) : (empty : PM α β).get x = none := by
  simp [get, bucket, empty]

theorem get_of_bucket [LawfulBEq α] [DecidableEq α] (m : PM α β) (x y : α) (l : List (α × β))
    (h : hash x = hash y → l.lookup y = if x = y then none else (m.bucket y).lookup y) :
    (PM.mk (m.T.insert (hash x) l)).get y = if x = y then none else m.get y := by
  unfold get
  rw [bucket]
  simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  by_cases hh : hash x = hash y
  · simp only [hh, ↓reduceIte]; exact h hh
  · have hne : x ≠ y := fun e => hh (by rw [e])
    simp only [hh, hne, ↓reduceIte]; rfl

theorem get_insert [LawfulBEq α] [DecidableEq α] (m : PM α β) (x y : α) (v : β) : (m.insert x v).get y = if x = y then some v else m.get y := by
  by_cases hxy : x = y
  · subst hxy
    simp [insert, get, bucket, Std.TreeMap.getElem?_insert]
  · rw [insert, get_of_bucket m x y]
    · simp [hxy]
    · intro hh
      have hb : m.bucket x = m.bucket y := by simp only [bucket, hh]
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hxy)]
      simp only [lookup_filter, hxy, ↓reduceIte, hb]

theorem get_erase [LawfulBEq α] [DecidableEq α] (m : PM α β) (x y : α) : (m.erase x).get y = if x = y then none else m.get y := by
  unfold erase
  split
  · rename_i l hl
    apply get_of_bucket
    intro hh
    have hb : l = m.bucket y := by simp only [bucket, ← hh, hl]
    rw [lookup_filter, hb]
  · rename_i hl
    by_cases hxy : x = y
    · subst hxy; simp [get, bucket, hl]
    · simp [hxy]

end PM

/-! ## The variables that code mentions -/

/-- A set of variables, or all of them (`mentionsC` counts a construct outside the fragment as a use of every variable). -/
structure Uses where
  all : Bool := false
  s : Std.HashSet FVarId := {}

namespace Uses

def has (u : Uses) (x : FVarId) : Bool := u.all || u.s.contains x

def add (u : Uses) (y : FVarId) : Uses := ⟨u.all, u.s.insert y⟩

def args (u : Uses) (as : Array (Arg .impure)) : Uses := as.toList.foldl (fun u a => match a with
  | .fvar y => u.add y
  | _ => u) u

def join (u v : Uses) : Uses := ⟨u.all || v.all, u.s ∪ v.s⟩

def val (u : Uses) : LetValue .impure → Uses
  | .lit _ => u
  | .erased => u
  | .ctor _ as _ => u.args as
  | .oproj _ y _ => u.add y
  | .uproj _ y _ => u.add y
  | .sproj _ _ y _ => u.add y
  | .fap _ as _ => u.args as
  | .pap _ as _ => u.args as
  | .fvar y as => (u.args as).add y
  | _ => { u with all := true }

@[simp] theorem has_empty (x : FVarId) : ({} : Uses).has x = false := by simp [has]

@[simp] theorem has_add (u : Uses) (y x : FVarId) : (u.add y).has x = (y == x || u.has x) := by
  simp only [has, add, Std.HashSet.contains_insert]
  cases u.all <;> cases y == x <;> simp

@[simp] theorem has_join (u v : Uses) (x : FVarId) : (u.join v).has x = (u.has x || v.has x) := by
  simp only [has, join, Std.HashSet.contains_union]
  cases u.all <;> cases v.all <;> simp

@[simp] theorem has_args (as : Array (Arg .impure)) (u : Uses) (x : FVarId) :
    (u.args as).has x = (Middle.Known.argsMention x as || u.has x) := by
  unfold args Middle.Known.argsMention
  generalize as.toList = l
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases a <;> simp [Bool.or_left_comm, Bool.or_assoc]

@[simp] theorem has_val (v : LetValue .impure) (u : Uses) (x : FVarId) :
    (u.val v).has x = (Middle.Dead.mentionsV x v || u.has x) := by
  cases v <;> simp [val, Middle.Dead.mentionsV, Bool.or_assoc]
  all_goals simp [has]

end Uses

open Middle.Dead

mutual
/-- `deadC` with the variables that the result mentions. -/
def deadCF (dr : LetValue .impure → Bool) : Code .impure → Code .impure × Uses
  | .let d k =>
    let (k', u) := deadCF dr k
    if u.has d.fvarId || !dr d.value then (.let d k', u.val d.value) else (k', u)
  | .jp (.mk x n ps t v) k =>
    let (v', uv) := deadCF dr v
    let (k', uk) := deadCF dr k
    (.jp (.mk x n ps t v') k', uv.join uk)
  | .cases (.mk tn rt d alts) =>
    let (alts', u) := deadAsF dr alts
    (.cases (.mk tn rt d alts'), u.add d)
  | .uset x i y k h =>
    let (k', u) := deadCF dr k
    (.uset x i y k' h, (u.add y).add x)
  | .sset x i off y ty k h =>
    let (k', u) := deadCF dr k
    (.sset x i off y ty k' h, (u.add y).add x)
  | .jmp j as => (.jmp j as, ((({} : Uses)).args as).add j)
  | .return y => (.return y, ({} : Uses).add y)
  | .unreach t => (.unreach t, {})
  | c => (c, { all := true })

def deadAsF (dr : LetValue .impure → Bool) : Array (Alt .impure) → Array (Alt .impure) × Uses
  | ⟨l⟩ => let (l', u) := deadAlF dr l; (⟨l'⟩, u)

def deadAlF (dr : LetValue .impure → Bool) : List (Alt .impure) → List (Alt .impure) × Uses
  | [] => (.nil, {})
  | a :: l =>
    let (a', u) := deadAF dr a
    let (l', v) := deadAlF dr l
    (a' :: l', u.join v)

def deadAF (dr : LetValue .impure → Bool) : Alt .impure → Alt .impure × Uses
  | .alt n ps c h => let (c', u) := deadCF dr c; (.alt n ps c' h, u)
  | .ctorAlt i c h => let (c', u) := deadCF dr c; (.ctorAlt i c' h, u)
  | .default c => let (c', u) := deadCF dr c; (.default c', u)
end

mutual
theorem deadCF_eq (dr : LetValue .impure → Bool) : ∀ c : Code .impure,
    (deadCF dr c).1 = deadC dr c ∧ ∀ x, (deadCF dr c).2.has x = mentionsC x (deadC dr c)
  | .let d k => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr k
    rw [deadCF, deadC]
    simp only [h1, h2]
    split
    · exact ⟨rfl, fun x => by simp only [Uses.has_val, h2, mentionsC]⟩
    · exact ⟨rfl, h2⟩
  | .jp (.mk x n ps t v) k => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr v
    obtain ⟨h3, h4⟩ := deadCF_eq dr k
    rw [deadCF, deadC]
    exact ⟨by simp only [h1, h3], fun x => by simp only [Uses.has_join, h2, h4, mentionsC]⟩
  | .cases (.mk tn rt d alts) => by
    obtain ⟨h1, h2⟩ := deadAsF_eq dr alts
    rw [deadCF, deadC]
    exact ⟨by simp only [h1], fun x => by simp only [Uses.has_add, h2, mentionsC]⟩
  | .uset x i y k h => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr k
    rw [deadCF, deadC]
    exact ⟨by simp only [h1], fun x => by simp only [Uses.has_add, h2, mentionsC, Bool.or_assoc]⟩
  | .sset x i off y ty k h => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr k
    rw [deadCF, deadC]
    exact ⟨by simp only [h1], fun x => by simp only [Uses.has_add, h2, mentionsC, Bool.or_assoc]⟩
  | .jmp j as => by
    rw [deadCF, deadC] <;> simp [mentionsC]
  | .return y => by
    rw [deadCF, deadC] <;> simp [mentionsC]
  | .unreach t => by
    rw [deadCF, deadC] <;> simp [mentionsC]
  | .oset .. => by simp [deadCF, deadC, mentionsC, Uses.has]
  | .setTag .. => by simp [deadCF, deadC, mentionsC, Uses.has]
  | .inc .. => by simp [deadCF, deadC, mentionsC, Uses.has]
  | .dec .. => by simp [deadCF, deadC, mentionsC, Uses.has]
  | .del .. => by simp [deadCF, deadC, mentionsC, Uses.has]

theorem deadAsF_eq (dr : LetValue .impure → Bool) : ∀ a : Array (Alt .impure),
    (deadAsF dr a).1 = deadAs dr a ∧ ∀ x, (deadAsF dr a).2.has x = mentionsAs x (deadAs dr a)
  | ⟨l⟩ => by
    obtain ⟨h1, h2⟩ := deadAlF_eq dr l
    rw [deadAsF, deadAs]
    exact ⟨by simp only [h1], fun x => by simp only [h2, mentionsAs]⟩

theorem deadAlF_eq (dr : LetValue .impure → Bool) : ∀ l : List (Alt .impure),
    (deadAlF dr l).1 = deadAl dr l ∧ ∀ x, (deadAlF dr l).2.has x = mentionsAl x (deadAl dr l)
  | [] => by rw [deadAlF, deadAl]; exact ⟨rfl, fun x => by simp [mentionsAl]⟩
  | a :: l => by
    obtain ⟨h1, h2⟩ := deadAF_eq dr a
    obtain ⟨h3, h4⟩ := deadAlF_eq dr l
    rw [deadAlF, deadAl]
    exact ⟨by simp only [h1, h3], fun x => by simp only [Uses.has_join, h2, h4, mentionsAl]⟩

theorem deadAF_eq (dr : LetValue .impure → Bool) : ∀ a : Alt .impure,
    (deadAF dr a).1 = deadA dr a ∧ ∀ x, (deadAF dr a).2.has x = mentionsA x (deadA dr a)
  | .alt _ _ _ h => by cases h
  | .ctorAlt i c h => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr c
    rw [deadAF, deadA]
    exact ⟨by simp only [h1], fun x => by simp only [h2, mentionsA]⟩
  | .default c => by
    obtain ⟨h1, h2⟩ := deadCF_eq dr c
    rw [deadAF, deadA]
    exact ⟨by simp only [h1], fun x => by simp only [h2, mentionsA]⟩
end

/-- `deadC` in almost linear time. -/
def deadC' (dr : LetValue .impure → Bool) (c : Code .impure) : Code .impure := (deadCF dr c).1

@[csimp] theorem deadC_csimp : @deadC = @deadC' := by
  funext dr c; exact ((deadCF_eq dr c).1).symm

def deadDecl' (dr : LetValue .impure → Bool) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (deadC' dr b)
    | e => e }

@[csimp] theorem deadDecl_csimp : @deadDecl = @deadDecl' := by
  funext dr d; unfold deadDecl deadDecl'; rw [← deadC_csimp]; rfl

/-! ## Known values -/

/-- What a known value mentions. -/
class Ment (V : Type) where
  ment : FVarId → V → Bool
  vars : V → List FVarId
  ok : ∀ x v, ment x v = true → x ∈ vars v

/-- The variables among arguments. -/
def argVs (as : Array (Arg .impure)) : List FVarId := as.toList.filterMap fun
  | .fvar y => some y
  | _ => none

theorem argVs_ok {x : FVarId} {as : Array (Arg .impure)} (h : Middle.Known.argsMention x as = true) : x ∈ argVs as := by
  unfold Middle.Known.argsMention at h
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  refine List.mem_filterMap.2 ⟨a, ha, ?_⟩
  cases a <;> simp_all

instance : Ment KV where
  ment := kvMention
  vars
    | .ctor _ as => argVs as
    | .tag _ => .nil
  ok x v h := by
    cases v with
    | ctor _ as => exact argVs_ok h
    | tag _ => cases h

instance : Ment (Name × Array (Arg .impure)) where
  ment x v := Middle.Known.argsMention x v.2
  vars v := argVs v.2
  ok _ _ h := argVs_ok h

section
variable {V : Type} [Ment V]

/-- The known values: the map, and for each variable the keys whose values mention it (also some that no longer do). -/
structure KF (V : Type) where
  T : PM FVarId V := .empty
  M : PM FVarId (List FVarId) := .empty

/-- The list without the entries of `x` and those that mention it. -/
def killL (x : FVarId) (K : List (FVarId × V)) : List (FVarId × V) := K.filter fun e => e.1 != x && !Ment.ment x e.2

def KF.kill (x : FVarId) (F : KF V) : KF V :=
  let T := (F.T.erase x)
  match F.M.get x with
  | none => ⟨T, F.M⟩
  | some zs => ⟨zs.foldl (fun T z => match T.get z with
      | some v => if Ment.ment x v then T.erase z else T
      | none => T) T, F.M⟩

def KF.add (x : FVarId) (v : V) (F : KF V) : KF V :=
  ⟨F.T.insert x v, (Ment.vars v).foldl (fun M y => M.insert y (x :: (M.get y).getD .nil)) F.M⟩

/-- `F` has the entries of `K`. -/
structure KRel (K : List (FVarId × V)) (F : KF V) : Prop where
  nodup : (K.map (·.1)).Nodup
  get : ∀ y, F.T.get y = K.lookup y
  idx : ∀ x z v, F.T.get z = some v → Ment.ment x v = true → ∃ zs, F.M.get x = some zs ∧ z ∈ zs

theorem KRel.empty : KRel (V := V) .nil {} := ⟨.nil, fun y => by simp, fun x z v h => by simp at h⟩

theorem lookup_none_of_not_mem {y : FVarId} : ∀ {K : List (FVarId × V)}, y ∉ K.map (·.1) → K.lookup y = none
  | [], _ => rfl
  | (z, w) :: K, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 h.1]
    exact lookup_none_of_not_mem h.2

theorem lookup_killL (x y : FVarId) : ∀ {K : List (FVarId × V)}, (K.map (·.1)).Nodup →
    (killL x K).lookup y = if x = y then none else (K.lookup y).filter (fun v => !Ment.ment x v)
  | [], _ => by simp [killL]
  | (z, w) :: K, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    have ih := lookup_killL x y (K := K) h.2
    unfold killL at ih ⊢
    rw [List.filter_cons, List.lookup_cons]
    by_cases hz : y = z
    · subst hz
      have hn := lookup_none_of_not_mem h.1
      rw [hn] at ih
      by_cases hx : x = y
      · subst hx; simpa using ih
      · cases hm : Ment.ment x w
        · simp [hx, Ne.symm hx, hm, Option.filter]
        · simpa [hx, hm, Option.filter] using ih
    · have hz' : (y == z) = false := beq_eq_false_iff_ne.2 hz
      split
      · rw [List.lookup_cons, hz']; exact ih
      · rw [ih, hz']

theorem killL_nodup {x : FVarId} {K : List (FVarId × V)} (h : (K.map (·.1)).Nodup) : ((killL x K).map (·.1)).Nodup :=
  h.sublist (List.filter_sublist.map _)

theorem foldl_kill (x : FVarId) (y : FVarId) : ∀ (zs : List FVarId) (T : PM FVarId V),
    (zs.foldl (fun T z => match T.get z with
      | some v => if Ment.ment x v then T.erase z else T
      | none => T) T).get y = if y ∈ zs then (T.get y).filter (fun v => !Ment.ment x v) else T.get y
  | [], T => by simp
  | z :: zs, T => by
    rw [List.foldl_cons, foldl_kill x y zs]
    have key : (match T.get z with
        | some v => if Ment.ment x v then T.erase z else T
        | none => T).get y = if y = z then (T.get y).filter (fun v => !Ment.ment x v) else T.get y := by
      by_cases hy : y = z
      · subst hy
        cases hT : T.get y with
        | none => simp [hT]
        | some v => cases hm : Ment.ment x v <;> simp [hm, hT, PM.get_erase, Option.filter]
      · cases hT : T.get z with
        | none => simp [hy]
        | some v => cases hm : Ment.ment x v <;> simp [hm, hy, PM.get_erase, Ne.symm hy]
    rw [key]
    by_cases h1 : y = z <;> by_cases h2 : y ∈ zs <;> simp [h1, h2]
    all_goals subst h1; cases T.get y <;> simp [h2, Option.filter]
    all_goals split <;> simp_all

theorem KRel.kill {K : List (FVarId × V)} {F : KF V} (h : KRel K F) (x : FVarId) : KRel (killL x K) (F.kill x) := by
  have hget : ∀ y, (F.kill x).T.get y = if x = y then none else (F.T.get y).filter (fun v => !Ment.ment x v) := by
    intro y
    unfold KF.kill
    dsimp only
    split
    · rename_i hM
      rw [PM.get_erase]
      split
      · rfl
      · cases hT : F.T.get y with
        | none => rfl
        | some v =>
          cases hm : Ment.ment x v
          · simp [hm, Option.filter]
          · obtain ⟨zs, h1, _⟩ := h.idx x y v hT hm
            rw [hM] at h1; cases h1
    · rename_i zs hM
      dsimp only
      rw [foldl_kill, PM.get_erase]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        split
        · rfl
        · rename_i hz
          cases hT : F.T.get y with
          | none => rfl
          | some v =>
            cases hm : Ment.ment x v
            · simp [hm, Option.filter]
            · obtain ⟨zs', h1, h2⟩ := h.idx x y v hT hm
              rw [hM] at h1; cases h1; exact absurd h2 hz
  have hM : (F.kill x).M = F.M := by unfold KF.kill; dsimp only; split <;> rfl
  refine ⟨killL_nodup h.nodup, fun y => by rw [hget, lookup_killL x y h.nodup, h.get], fun a z v hz hm => ?_⟩
  rw [hget] at hz
  rw [hM]
  split at hz
  · cases hz
  · cases hT : F.T.get z with
    | none => rw [hT] at hz; cases hz
    | some w =>
      rw [hT] at hz
      have : w = v := by
        simp only [Option.filter] at hz
        split at hz
        · exact Option.some.inj hz
        · cases hz
      subst this
      exact h.idx a z w hT hm

theorem foldl_idx (x a : FVarId) : ∀ (ys : List FVarId) (M : PM FVarId (List FVarId)),
    (∀ z zs, M.get a = some zs → z ∈ zs →
      ∃ zs', (ys.foldl (fun M y => M.insert y (x :: (M.get y).getD .nil)) M).get a = some zs' ∧ z ∈ zs') ∧
    (a ∈ ys → ∃ zs', (ys.foldl (fun M y => M.insert y (x :: (M.get y).getD .nil)) M).get a = some zs' ∧ x ∈ zs')
  | [], M => ⟨fun z zs h1 h2 => ⟨zs, h1, h2⟩, fun h => by cases h⟩
  | y :: ys, M => by
    obtain ⟨i1, i2⟩ := foldl_idx x a ys (M.insert y (x :: (M.get y).getD .nil))
    rw [List.foldl_cons]
    refine ⟨fun z zs h1 h2 => ?_, fun h => ?_⟩
    · by_cases hy : y = a
      · subst hy
        exact i1 z (x :: zs) (by rw [PM.get_insert]; simp [h1]) (List.mem_cons_of_mem _ h2)
      · exact i1 z zs (by rw [PM.get_insert]; simp [hy, h1]) h2
    · by_cases hy : y = a
      · subst hy
        exact i1 x (x :: (M.get y).getD .nil) (by rw [PM.get_insert]; simp) (List.mem_cons_self ..)
      · exact i2 ((List.mem_cons.1 h).resolve_left (Ne.symm hy))

theorem KRel.add {K : List (FVarId × V)} {F : KF V} (h : KRel K F) {x : FVarId} (hx : x ∉ K.map (·.1)) (v : V) :
    KRel ((x, v) :: K) (F.add x v) := by
  refine ⟨List.nodup_cons.2 ⟨hx, h.nodup⟩, fun y => ?_, fun a z w hz hm => ?_⟩
  · simp only [KF.add, PM.get_insert, h.get, List.lookup_cons]
    by_cases hy : x = y
    · subst hy; simp
    · simp [hy, beq_eq_false_iff_ne.2 (Ne.symm hy)]
  · simp only [KF.add, PM.get_insert] at hz ⊢
    split at hz
    · rename_i e
      cases hz; subst e
      exact (foldl_idx x a _ _).2 (Ment.ok a v hm)
    · obtain ⟨zs, h1, h2⟩ := h.idx a z w hz hm
      exact (foldl_idx x a _ _).1 z zs h1 h2

theorem not_mem_killL (x : FVarId) (K : List (FVarId × V)) : x ∉ (killL x K).map (·.1) := by
  intro h
  obtain ⟨e, he, h⟩ := List.mem_map.1 h
  have := (List.mem_filter.1 he).2
  simp [h] at this

def KF.killAll : List FVarId → KF V → KF V
  | [], F => F
  | p :: ps, F => KF.killAll ps (F.kill p)

omit [Ment V] in
theorem find?_lookup' (y : FVarId) : ∀ K : List (FVarId × V), (K.find? (·.1 == y)).map (·.2) = K.lookup y
  | [] => rfl
  | (z, v) :: K => by
    rw [List.find?_cons, List.lookup_cons]
    by_cases h : z = y
    · subst h; simp
    · simp only [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (Ne.symm h)]
      exact find?_lookup' y K

end

/-! ## Projections and cases of known constructors -/

abbrev KcF := KF KV

theorem kill_eq (x : FVarId) (K : KEnv) : Middle.Inline.kill x K = killL x K := rfl

def extendF (F : KcF) (x : FVarId) : LetValue .impure → KcF
  | .ctor i args _ => if Middle.Known.argsMention x args then F.kill x else (F.kill x).add x (.ctor i args)
  | .lit l => match litTag l with
    | some t => (F.kill x).add x (.tag t)
    | none => F.kill x
  | _ => F.kill x

theorem extendF_rel {K : KEnv} {F : KcF} (h : KRel K F) (x : FVarId) (v : LetValue .impure) :
    KRel (extendK K x v) (extendF F x v) := by
  have hk := h.kill x
  have ha := fun w => hk.add (not_mem_killL x K) w
  cases v <;> simp only [extendK, extendF, kill_eq] <;> first | exact hk | skip
  · rename_i l
    cases litTag l
    · exact hk
    · exact ha _
  · split
    · exact hk
    · exact ha _

theorem killAll_rel : ∀ (ps : List FVarId) {K : KEnv} {F : KcF}, KRel K F → KRel (Middle.Inline.killAll ps K) (F.killAll ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => killAll_rel ps (h.kill p)

theorem lookupK_rel {K : KEnv} {F : KcF} (h : KRel K F) (y : FVarId) : lookupK K y = F.T.get y := by
  rw [h.get, lookupK, find?_lookup']

def kcLVF (F : KcF) : LetValue .impure → LetValue .impure
  | .oproj i y h =>
    match F.T.get y with
    | some (.ctor _ args) =>
      match args[i]? with
      | some (.fvar a) => .fvar a #[]
      | some _ => .erased
      | none => .oproj i y h
    | _ => .oproj i y h
  | v => v

theorem kcLVF_eq {K : KEnv} {F : KcF} (h : KRel K F) (v : LetValue .impure) : kcLVF F v = kcLV K v := by
  cases v <;> simp only [kcLVF, kcLV]
  rw [lookupK_rel h]; rfl

mutual
/-- `kcC` with a persistent map. -/
def kcCF (F : KcF) : Code .impure → Code .impure
  | .let d k => .let { d with value := kcLVF F d.value } (kcCF (extendF F d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (kcCF (F.killAll (ps.toList.map (·.fvarId))) v)) (kcCF (F.kill x) k)
  | .cases (.mk tn rt d alts) =>
    match F.T.get d with
    | some kv =>
      match LcnfProof.Impure.altForTag (kcAlF F alts.toList) kv.tagOf with
      | some c => c
      | none => .cases (.mk tn rt d (kcAsF F alts))
    | none => .cases (.mk tn rt d (kcAsF F alts))
  | .uset x i y k h => .uset x i y (kcCF (F.kill x) k) h
  | .sset x i off y ty k h => .sset x i off y ty (kcCF (F.kill x) k) h
  | c => c

def kcAsF (F : KcF) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨kcAlF F l⟩

def kcAlF (F : KcF) : List (Alt .impure) → List (Alt .impure)
  | [] => .nil
  | a :: l => kcAF F a :: kcAlF F l

def kcAF (F : KcF) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (kcCF F c) h
  | .ctorAlt i c h => .ctorAlt i (kcCF F c) h
  | .default c => .default (kcCF F c)
end

mutual
theorem kcCF_eq : ∀ (c : Code .impure) {K : KEnv} {F : KcF}, KRel K F → kcCF F c = kcC K c
  | .let d k, _, _, h => by rw [kcCF, kcC, kcLVF_eq h, kcCF_eq k (extendF_rel h _ _)]
  | .jp (.mk x n ps t v) k, _, _, h => by rw [kcCF, kcC, kcCF_eq v (killAll_rel _ h), kcCF_eq k (h.kill x)]; rfl
  | .cases (.mk tn rt d ⟨l⟩), _, _, h => by
    rw [kcCF, kcC, lookupK_rel h, kcAsF_eq ⟨l⟩ h, kcAlF_eq l h]
    rfl
  | .uset x i y k _, _, _, h => by rw [kcCF, kcC, kcCF_eq k (h.kill x)]; rfl
  | .sset x i off y ty k _, _, _, h => by rw [kcCF, kcC, kcCF_eq k (h.kill x)]; rfl
  | .jmp .., _, _, _ => by simp [kcCF, kcC]
  | .return .., _, _, _ => by simp [kcCF, kcC]
  | .unreach .., _, _, _ => by simp [kcCF, kcC]
  | .oset .., _, _, _ => by simp [kcCF, kcC]
  | .setTag .., _, _, _ => by simp [kcCF, kcC]
  | .inc .., _, _, _ => by simp [kcCF, kcC]
  | .dec .., _, _, _ => by simp [kcCF, kcC]
  | .del .., _, _, _ => by simp [kcCF, kcC]

theorem kcAsF_eq : ∀ (a : Array (Alt .impure)) {K : KEnv} {F : KcF}, KRel K F → kcAsF F a = kcAs K a
  | ⟨l⟩, _, _, h => by rw [kcAsF, kcAs, kcAlF_eq l h]

theorem kcAlF_eq : ∀ (l : List (Alt .impure)) {K : KEnv} {F : KcF}, KRel K F → kcAlF F l = kcAl K l
  | [], _, _, _ => by rw [kcAlF, kcAl]
  | a :: l, _, _, h => by rw [kcAlF, kcAl, kcAF_eq a h, kcAlF_eq l h]

theorem kcAF_eq : ∀ (a : Alt .impure) {K : KEnv} {F : KcF}, KRel K F → kcAF F a = kcA K a
  | .alt _ _ _ e, _, _, _ => by cases e
  | .ctorAlt i c _, _, _, h => by rw [kcAF, kcA, kcCF_eq c h]
  | .default c, _, _, h => by rw [kcAF, kcA, kcCF_eq c h]
end

/-- `kcDecl` in almost linear time. -/
def kcDecl' (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (kcCF {} b)
    | e => e }

@[csimp] theorem kcDecl_csimp : @kcDecl = @kcDecl' := by
  funext d; unfold kcDecl kcDecl'
  simp only [kcCF_eq _ KRel.empty]
  rfl

def kcDs' (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map kcDecl'
@[csimp] theorem kcDs_csimp : @kcDs = @kcDs' := by
  funext ds; unfold kcDs kcDs'; rw [kcDecl_csimp]

/-! ## Known partial applications -/

abbrev PapF := KF (Name × Array (Arg .impure))

theorem killP_eq (x : FVarId) (K : Middle.Known.KEnv) : Middle.Known.kill x K = killL x K := rfl

def extendP (F : PapF) (x : FVarId) : LetValue .impure → PapF
  | .pap f zs _ => if Middle.Known.argsMention x zs then F.kill x else (F.kill x).add x (f, zs)
  | _ => F.kill x

theorem extendP_rel {K : Middle.Known.KEnv} {F : PapF} (h : KRel K F) (x : FVarId) (v : LetValue .impure) :
    KRel (Middle.Known.extendK K x v) (extendP F x v) := by
  have hk := h.kill x
  cases v <;> simp only [Middle.Known.extendK, extendP, killP_eq] <;> first | exact hk | skip
  split
  · exact hk
  · exact hk.add (not_mem_killL x K) _

theorem killAllP_rel : ∀ (ps : List FVarId) {K : Middle.Known.KEnv} {F : PapF}, KRel K F →
    KRel (Middle.Known.killAll ps K) (F.killAll ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => killAllP_rel ps (h.kill p)

def knownLVF (ar : Name → Option Nat) (F : PapF) : LetValue .impure → LetValue .impure
  | .fvar y args =>
    match F.T.get y with
    | some (f, zs) =>
      if 0 < args.size && ar f == some (zs.size + args.size) then .fap f (zs ++ args)
      else .fvar y args
    | none => .fvar y args
  | v => v

theorem knownLVF_eq (ar : Name → Option Nat) {K : Middle.Known.KEnv} {F : PapF} (h : KRel K F) (v : LetValue .impure) :
    knownLVF ar F v = Middle.Known.knownLV ar K v := by
  cases v <;> simp only [knownLVF, Middle.Known.knownLV]
  rw [h.get, Middle.Known.lookupK, find?_lookup']; rfl

mutual
/-- `knownC` with a persistent map. -/
def knownCF (ar : Name → Option Nat) (F : PapF) : Code .impure → Code .impure
  | .let d k => .let { d with value := knownLVF ar F d.value } (knownCF ar (extendP F d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (knownCF ar (F.killAll (ps.toList.map (·.fvarId))) v)) (knownCF ar (F.kill x) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (knownAsF ar F alts))
  | .uset x i y k h => .uset x i y (knownCF ar (F.kill x) k) h
  | .sset x i off y ty k h => .sset x i off y ty (knownCF ar (F.kill x) k) h
  | c => c

def knownAsF (ar : Name → Option Nat) (F : PapF) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨knownAlF ar F l⟩

def knownAlF (ar : Name → Option Nat) (F : PapF) : List (Alt .impure) → List (Alt .impure)
  | [] => .nil
  | a :: l => knownAF ar F a :: knownAlF ar F l

def knownAF (ar : Name → Option Nat) (F : PapF) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (knownCF ar F c) h
  | .ctorAlt i c h => .ctorAlt i (knownCF ar F c) h
  | .default c => .default (knownCF ar F c)
end

open Middle.Known in
mutual
theorem knownCF_eq (ar : Name → Option Nat) : ∀ (c : Code .impure) {K : Middle.Known.KEnv} {F : PapF}, KRel K F →
    knownCF ar F c = knownC ar K c
  | .let d k, _, _, h => by rw [knownCF, knownC, knownLVF_eq ar h, knownCF_eq ar k (extendP_rel h _ _)]
  | .jp (.mk x n ps t v) k, _, _, h => by
    rw [knownCF, knownC, knownCF_eq ar v (killAllP_rel _ h), knownCF_eq ar k (h.kill x)]; rfl
  | .cases (.mk tn rt d alts), _, _, h => by rw [knownCF, knownC, knownAsF_eq ar alts h]
  | .uset x i y k _, _, _, h => by rw [knownCF, knownC, knownCF_eq ar k (h.kill x)]; rfl
  | .sset x i off y ty k _, _, _, h => by rw [knownCF, knownC, knownCF_eq ar k (h.kill x)]; rfl
  | .jmp .., _, _, _ => by simp [knownCF, knownC]
  | .return .., _, _, _ => by simp [knownCF, knownC]
  | .unreach .., _, _, _ => by simp [knownCF, knownC]
  | .oset .., _, _, _ => by simp [knownCF, knownC]
  | .setTag .., _, _, _ => by simp [knownCF, knownC]
  | .inc .., _, _, _ => by simp [knownCF, knownC]
  | .dec .., _, _, _ => by simp [knownCF, knownC]
  | .del .., _, _, _ => by simp [knownCF, knownC]

theorem knownAsF_eq (ar : Name → Option Nat) : ∀ (a : Array (Alt .impure)) {K : Middle.Known.KEnv} {F : PapF}, KRel K F →
    knownAsF ar F a = knownAs ar K a
  | ⟨l⟩, _, _, h => by rw [knownAsF, knownAs, knownAlF_eq ar l h]

theorem knownAlF_eq (ar : Name → Option Nat) : ∀ (l : List (Alt .impure)) {K : Middle.Known.KEnv} {F : PapF}, KRel K F →
    knownAlF ar F l = knownAl ar K l
  | [], _, _, _ => by rw [knownAlF, knownAl]
  | a :: l, _, _, h => by rw [knownAlF, knownAl, knownAF_eq ar a h, knownAlF_eq ar l h]

theorem knownAF_eq (ar : Name → Option Nat) : ∀ (a : Alt .impure) {K : Middle.Known.KEnv} {F : PapF}, KRel K F →
    knownAF ar F a = knownA ar K a
  | .alt _ _ _ e, _, _, _ => by cases e
  | .ctorAlt i c _, _, _, h => by rw [knownAF, knownA, knownCF_eq ar c h]
  | .default c, _, _, h => by rw [knownAF, knownA, knownCF_eq ar c h]
end

/-- `knownDecl` in almost linear time. -/
def knownDecl' (ar : Name → Option Nat) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (knownCF ar {} b)
    | e => e }

@[csimp] theorem knownDecl_csimp : @Middle.Known.knownDecl = @knownDecl' := by
  funext ar d; unfold Middle.Known.knownDecl knownDecl'
  simp only [knownCF_eq ar _ KRel.empty]
  rfl

end Middle.Inline.Hyd.Fast
