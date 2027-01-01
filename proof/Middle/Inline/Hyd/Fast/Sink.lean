import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Hyd.SinkDefs

/-!
# The pass `sink` in the depth of a term

`gain` and `now` (`Hyd/SinkDefs.lean`) walk over the rest of the code for each binding that could move: quadratic in the length of a body. Here the
code gets a tree of notes (`An`), made once from the end. At each place it has the variables that the code reads (`rd`), those that the straight code up to the
next branch reads (`pre`), and the notes of that branch (`tl`). So `everyT` goes from branch to branch, and only where the variable is read at all.

`everyT_ann`: it is `every`. `sinkDs_csimp`: the pass with it is the pass. `costs` is the function of `SinkDefs.lean`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Sink

open LcnfProof.Impure
open Middle.Inline.Hyd.Fast (PM)

/-! ## Sets of variables that several places share -/

/-- A set of variables, with its members; `n` bounds their number. -/
structure RS where
  n : Nat := 0
  xs : List FVarId := []
  m : PM FVarId Unit := .empty
  mem : ∀ x, (m.get x).isSome = xs.contains x := by simp

namespace RS

def has (s : RS) (x : FVarId) : Bool := (s.m.get x).isSome

def add (s : RS) (y : FVarId) : RS := if s.has y then s else
  { n := s.n + 1, xs := y :: s.xs, m := s.m.insert y (), mem := by
      intro x
      rw [PM.get_insert, List.contains_cons, ← s.mem x]
      by_cases h : y = x
      · simp [h]
      · simp [h, beq_eq_false_iff_ne.2 (Ne.symm h)] }

def adds (s : RS) (ys : List FVarId) : RS := ys.foldl add s

/-- The union: the members of the smaller set go into the larger one. -/
def join (s t : RS) : RS := if s.n ≤ t.n then t.adds s.xs else s.adds t.xs

@[simp] theorem has_empty (x : FVarId) : ({} : RS).has x = false := by simp [has]

theorem has_add (s : RS) (y x : FVarId) : (s.add y).has x = (y == x || s.has x) := by
  unfold add
  split
  · rename_i h
    by_cases e : y = x
    · subst e; simp [h]
    · simp [beq_eq_false_iff_ne.2 e]
  · simp only [has, PM.get_insert]
    by_cases e : y = x
    · simp [e]
    · simp [e, beq_eq_false_iff_ne.2 e]

theorem has_adds (ys : List FVarId) (s : RS) (x : FVarId) : (s.adds ys).has x = (ys.contains x || s.has x) := by
  unfold adds
  induction ys generalizing s with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, has_add, List.contains_cons, BEq.comm (a := x)]
    cases ys.contains x <;> cases y == x <;> simp

theorem has_join (s t : RS) (x : FVarId) : (s.join t).has x = (s.has x || t.has x) := by
  unfold join
  split
  · rw [has_adds, ← s.mem x]; rfl
  · rw [has_adds, ← t.mem x, Bool.or_comm]; rfl

end RS

/-! ## The notes -/

/-- The notes of a piece of code: what it reads (`rd`), and whether `every` can hold without a read (`un`). -/
inductive An
  /-- the end of the code -/
  | leaf (rd : RS) (un : Bool) (c : C)
  /-- a step of straight code: `pre` is read before the next branch, whose notes are `tl`; `k` is after the step -/
  | step (pre rd : RS) (un : Bool) (tl k : An)
  | jp (rd : RS) (un : Bool) (j : FVarId) (v k : An)
  | cases (rd : RS) (un : Bool) (z : FVarId) (as : List An)

namespace An

def rd : An → RS
  | .leaf r _ _ => r
  | .step _ r _ _ _ => r
  | .jp r _ _ _ _ => r
  | .cases r _ _ _ => r

def un : An → Bool
  | .leaf _ u _ => u
  | .step _ _ u _ _ => u
  | .jp _ u _ _ _ => u
  | .cases _ u _ _ => u

/-- The notes after the first step. -/
def next : An → An
  | .step _ _ _ _ k => k
  | .jp _ _ _ _ k => k
  | a => a

/-- The notes of the body of a join point. -/
def body : An → An
  | .jp _ _ _ v _ => v
  | a => a

/-- The notes of the alternatives. -/
def alts : An → List An
  | .cases _ _ _ as => as
  | _ => []

/-- What one of the alternatives reads. -/
def joins (as : List An) : RS := as.foldr (fun (a : An) (r : RS) => a.rd.join r) {}

/-- A step that reads `vs`, before code with the notes `a`. -/
def push (vs : List FVarId) (a : An) : An := match a with
  | .step pre r u tl _ => .step (pre.adds vs) (r.adds vs) u tl a
  | _ => .step (({} : RS).adds vs) (a.rd.adds vs) a.un a a

end An

/-- `every` cannot hold: nothing reads `x`, no path ends without a read, and there is no join point to jump to. -/
def no (x : FVarId) (J : List FVarId) (a : An) : Bool := J.isEmpty && !a.un && !a.rd.has x

mutual
/-- `every` from the notes. -/
def everyT (x : FVarId) (J : List FVarId) : An → Bool
  | .leaf r u c => !no x J (.leaf r u c) && every x J c
  | .step pre r u tl k => !no x J (.step pre r u tl k) && (pre.has x || everyT x J tl)
  | .jp r u j v k => !no x J (.jp r u j v k) && ((v.rd.has x && k.rd.has x) || everyT x (if everyT x J v then j :: J else J) k)
  | .cases r u z as => !no x J (.cases r u z as) && (z == x || everyTl x J as)

def everyTl (x : FVarId) (J : List FVarId) : List An → Bool
  | [] => true
  | a :: as => everyT x J a && everyTl x J as
end

mutual
/-- The notes of code. -/
def ann : C → An
  | .let e k => (ann k).push (lvVars e.value)
  | .jp (.mk j _ _ _ v) k => let a := ann v; let b := ann k; .jp (a.rd.join b.rd) (a.un || b.un) j a b
  | .jmp j as => .leaf (({} : RS).adds (argVars as)) false (.jmp j as)
  | .cases (.mk _ _ z l) => let as := annAs l; .cases ((An.joins as).add z) (as.all An.un) z as
  | .return y => .leaf (({} : RS).add y) false (.return y)
  | .uset z _ y k _ => (ann k).push [z, y]
  | .sset z _ _ y _ k _ => (ann k).push [z, y]
  | .unreach t => .leaf {} true (.unreach t)
  | c => .leaf {} false c

def annAs : Array (Alt .impure) → List An
  | ⟨l⟩ => annAl l

def annAl : List (Alt .impure) → List An
  | [] => []
  | a :: l => annA a :: annAl l

def annA : Alt .impure → An
  | .alt _ _ c _ => ann c
  | .ctorAlt _ c _ => ann c
  | .default c => ann c
end

/-! ### The notes are right -/

theorem rd_push (vs : List FVarId) (a : An) : (a.push vs).rd = a.rd.adds vs := by cases a <;> rfl
theorem un_push (vs : List FVarId) (a : An) : (a.push vs).un = a.un := by cases a <;> rfl
theorem next_push (vs : List FVarId) (a : An) : (a.push vs).next = a := by cases a <;> rfl

theorem has_joins (x : FVarId) (as : List An) : (An.joins as).has x = as.any fun a => a.rd.has x := by
  unfold An.joins
  induction as with
  | nil => simp
  | cons a as ih => rw [List.foldr_cons, RS.has_join, ih, List.any_cons]

theorem rd_leaf (r : RS) (u : Bool) (c : C) : (An.leaf r u c).rd = r := rfl
theorem rd_jp (r : RS) (u : Bool) (j : FVarId) (v k : An) : (An.jp r u j v k).rd = r := rfl
theorem rd_cases (r : RS) (u : Bool) (z : FVarId) (as : List An) : (An.cases r u z as).rd = r := rfl

theorem everyT_step (x : FVarId) (J : List FVarId) (pre r : RS) (u : Bool) (tl k : An) :
    everyT x J (.step pre r u tl k) = (!no x J (.step pre r u tl k) && (pre.has x || everyT x J tl)) := by rw [everyT]

mutual
theorem rd_ann (x : FVarId) : ∀ c : C, (ann c).rd.has x = reads x c
  | .let e k => by simp only [ann, reads, rd_push, RS.has_adds, rd_ann x k]
  | .jp (.mk j _ _ _ v) k => by simp only [ann, reads, rd_jp, RS.has_join, rd_ann x k, rd_ann x v]
  | .jmp j as => by simp [ann, reads, An.rd, RS.has_adds]
  | .cases (.mk _ _ z l) => by simp only [ann, reads, rd_cases, RS.has_add, has_joins, rd_annAs x l]
  | .return y => by simp [ann, reads, An.rd, RS.has_add]
  | .uset z _ y k _ => by
    simp only [ann, reads, rd_push, RS.has_adds, rd_ann x k, List.contains_cons, List.contains_nil, BEq.comm (a := x), Bool.or_false]
  | .sset z _ _ y _ k _ => by
    simp only [ann, reads, rd_push, RS.has_adds, rd_ann x k, List.contains_cons, List.contains_nil, BEq.comm (a := x), Bool.or_false]
  | .unreach t => by simp [ann, reads, An.rd]
  | .oset .. => by simp [ann, reads, An.rd]
  | .inc .. => by simp [ann, reads, An.rd]
  | .dec .. => by simp [ann, reads, An.rd]
  | .del .. => by simp [ann, reads, An.rd]
  | .setTag .. => by simp [ann, reads, An.rd]

theorem rd_annAs (x : FVarId) : ∀ l : Array (Alt .impure), ((annAs l).any fun a => a.rd.has x) = readsAs x l
  | ⟨l⟩ => by simp only [annAs, readsAs]; exact rd_annAl x l

theorem rd_annAl (x : FVarId) : ∀ l : List (Alt .impure), ((annAl l).any fun a => a.rd.has x) = readsAl x l
  | [] => rfl
  | a :: l => by simp only [annAl, readsAl, List.any_cons, rd_annAl x l, rd_annA x a]

theorem rd_annA (x : FVarId) : ∀ a : Alt .impure, (annA a).rd.has x = readsA x a
  | .alt _ _ c _ => rd_ann x c
  | .ctorAlt _ c _ => rd_ann x c
  | .default c => rd_ann x c
end

/-- Where `no` holds, `everyT` is false. -/
theorem everyT_no {x : FVarId} {J : List FVarId} {a : An} (h : no x J a = true) : everyT x J a = false := by
  cases a <;> simp [everyT, h]

theorem no_push (x : FVarId) (J : List FVarId) (vs : List FVarId) (a : An) : no x J (a.push vs) = (!vs.contains x && no x J a) := by
  simp only [no, un_push, rd_push, RS.has_adds]
  cases vs.contains x <;> simp

theorem everyT_push (x : FVarId) (J : List FVarId) (vs : List FVarId) (a : An) :
    everyT x J (a.push vs) = (vs.contains x || everyT x J a) := by
  have hn := no_push x J vs a
  cases hv : vs.contains x with
  | true =>
    simp only [hv, Bool.not_true, Bool.false_and] at hn
    cases a <;> simp only [An.push] at hn ⊢ <;> rw [everyT_step, hn, RS.has_adds, hv] <;> rfl
  | false =>
    simp only [hv, Bool.not_false, Bool.true_and] at hn
    cases hna : no x J a with
    | true => rw [everyT_no (hn.trans hna), everyT_no hna]; rfl
    | false =>
      rw [hna] at hn
      cases a with
      | step pre r u tl k => 
        simp only [An.push] at hn ⊢
        simp only [everyT, hn, hna, RS.has_adds, hv, Bool.false_or]
      | _ => simp only [An.push] at hn ⊢; rw [everyT_step, hn, RS.has_adds, hv, RS.has_empty]; rfl

mutual
/-- `every` without a read. -/
theorem every_un (x : FVarId) : ∀ (c : C) (J : List FVarId), every x J c = true → reads x c = false → J = [] → (ann c).un = true
  | .let e k, J, h, r, hJ => by
    simp only [every, reads, Bool.or_eq_true, Bool.or_eq_false_iff] at h r
    rw [ann, un_push]
    exact every_un x k J (h.resolve_left (by rw [r.1]; exact Bool.false_ne_true)) r.2 hJ
  | .jp (.mk j _ _ _ v) k, J, h, r, hJ => by
    simp only [every, reads, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_true] at h r
    simp only [ann, An.un, Bool.or_eq_true]
    have h := h.resolve_left (by simp [r.1])
    by_cases hv : every x J v = true
    · exact .inl (every_un x v J hv r.1 hJ)
    · rw [ite_eq_right hv] at h
      exact .inr (every_un x k J h r.2 hJ)
  | .jmp j as, J, h, r, hJ => by
    subst hJ
    simp only [every, reads] at h r
    rw [r] at h; simp at h
  | .cases (.mk _ _ z l), J, h, r, hJ => by
    simp only [every, reads, Bool.or_eq_true, Bool.or_eq_false_iff] at h r
    exact every_unAs x l J (h.resolve_left (by simp [r.1])) r.2 hJ
  | .return y, J, h, r, hJ => by simp only [every, reads] at h r; rw [r] at h; cases h
  | .uset z _ y k _, J, h, r, hJ => by
    simp only [every, reads, Bool.or_eq_true, Bool.or_eq_false_iff] at h r
    rw [ann, un_push]
    exact every_un x k J (h.resolve_left (by simp [r.1])) r.2 hJ
  | .sset z _ _ y _ k _, J, h, r, hJ => by
    simp only [every, reads, Bool.or_eq_true, Bool.or_eq_false_iff] at h r
    rw [ann, un_push]
    exact every_un x k J (h.resolve_left (by simp [r.1])) r.2 hJ
  | .unreach t, _, _, _, _ => rfl
  | .oset .., _, h, _, _ => by simp [every] at h
  | .inc .., _, h, _, _ => by simp [every] at h
  | .dec .., _, h, _, _ => by simp [every] at h
  | .del .., _, h, _, _ => by simp [every] at h
  | .setTag .., _, h, _, _ => by simp [every] at h

theorem every_unAs (x : FVarId) : ∀ (l : Array (Alt .impure)) (J : List FVarId), everyAs x J l = true → readsAs x l = false → J = [] →
    (annAs l).all An.un = true
  | ⟨l⟩, J, h, r, hJ => by
    simp only [everyAs, readsAs] at h r
    simp only [annAs]
    exact every_unAl x l J h r hJ

theorem every_unAl (x : FVarId) : ∀ (l : List (Alt .impure)) (J : List FVarId), everyAl x J l = true → readsAl x l = false → J = [] →
    (annAl l).all An.un = true
  | [], _, _, _, _ => rfl
  | a :: l, J, h, r, hJ => by
    simp only [everyAl, readsAl, Bool.and_eq_true, Bool.or_eq_false_iff] at h r
    simp only [annAl, List.all_cons, Bool.and_eq_true]
    exact ⟨every_unA x a J h.1 r.1 hJ, every_unAl x l J h.2 r.2 hJ⟩

theorem every_unA (x : FVarId) : ∀ (a : Alt .impure) (J : List FVarId), everyA x J a = true → readsA x a = false → J = [] → (annA a).un = true
  | .alt _ _ c _, J, h, r, hJ => every_un x c J h r hJ
  | .ctorAlt _ c _, J, h, r, hJ => every_un x c J h r hJ
  | .default c, J, h, r, hJ => every_un x c J h r hJ
end

/-- Where `no` holds, `every` is false. -/
theorem no_every {x : FVarId} {J : List FVarId} {c : C} (h : no x J (ann c) = true) : every x J c = false := by
  simp only [no, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, rd_ann] at h
  cases he : every x J c with
  | false => rfl
  | true => rw [every_un x c J he h.2 h.1.1] at h; exact absurd h.1.2 (by simp)

/-- A step from the notes to the code: `no` can be left out. -/
theorem drop_no {x : FVarId} {J : List FVarId} {c : C} {b : Bool} (h : b = every x J c) : (!no x J (ann c) && b) = every x J c := by
  cases hn : no x J (ann c) with
  | true => rw [no_every hn]; rfl
  | false => rw [h]; rfl

mutual
/-- **`everyT` is `every`.** -/
theorem everyT_ann (x : FVarId) : ∀ (c : C) (J : List FVarId), everyT x J (ann c) = every x J c
  | .let e k, J => by rw [ann, everyT_push, everyT_ann x k J, every]
  | .jp (.mk j n ps t v) k, J => by
    refine Eq.trans ?_ (drop_no (c := .jp (.mk j n ps t v) k) (every.eq_2 ..).symm)
    simp only [ann, everyT, rd_ann, everyT_ann x v J]
    rw [everyT_ann x k]
  | .jmp j as, J => by
    refine Eq.trans ?_ (drop_no (c := .jmp j as) rfl)
    simp only [ann, everyT]
  | .cases (.mk n t z l), J => by
    refine Eq.trans ?_ (drop_no (c := .cases (.mk n t z l)) (by rw [every]))
    simp only [ann, everyT, everyT_annAs x l J]
  | .return y, J => by
    refine Eq.trans ?_ (drop_no (c := .return y) rfl)
    simp only [ann, everyT]
  | .uset z i y k h, J => by
    rw [ann, everyT_push, everyT_ann x k J, every]
    simp only [List.contains_cons, List.contains_nil, BEq.comm (a := x), Bool.or_false]
  | .sset z i o y t k h, J => by
    rw [ann, everyT_push, everyT_ann x k J, every]
    simp only [List.contains_cons, List.contains_nil, BEq.comm (a := x), Bool.or_false]
  | .unreach t, J => by
    refine Eq.trans ?_ (drop_no (c := .unreach t) rfl)
    simp only [ann, everyT]
  | .oset .., _ => by simp [ann, everyT, every]
  | .inc .., _ => by simp [ann, everyT, every]
  | .dec .., _ => by simp [ann, everyT, every]
  | .del .., _ => by simp [ann, everyT, every]
  | .setTag .., _ => by simp [ann, everyT, every]

theorem everyT_annAs (x : FVarId) : ∀ (l : Array (Alt .impure)) (J : List FVarId), everyTl x J (annAs l) = everyAs x J l
  | ⟨l⟩, J => by simp only [annAs, everyAs]; exact everyT_annAl x l J

theorem everyT_annAl (x : FVarId) : ∀ (l : List (Alt .impure)) (J : List FVarId), everyTl x J (annAl l) = everyAl x J l
  | [], _ => by simp only [annAl, everyAl, everyTl]
  | a :: l, J => by simp only [annAl, everyAl, everyTl, everyT_annAl x l J, everyT_annA x a J]

theorem everyT_annA (x : FVarId) : ∀ (a : Alt .impure) (J : List FVarId), everyT x J (annA a) = everyA x J a
  | .alt _ _ c _, J => everyT_ann x c J
  | .ctorAlt _ c _, J => everyT_ann x c J
  | .default c, J => everyT_ann x c J
end

/-! ## The pass with the notes -/

/-- `gain` with the notes `a` of the rest. -/
def gainT (d : Ld) (k : C) (a : An) : Bool := movable d.value && !everyT d.fvarId [] a && !costs d k

theorem gainT_eq (d : Ld) (k : C) : gainT d k (ann k) = gain d k := by rw [gainT, gain, everyT_ann]

/-- `now` with the notes `a` of the code. -/
def nowT (c : C) (a : An) (d : Ld) : Bool := clash d c || everyT d.fvarId [] a

theorem nowT_eq (c : C) : nowT c (ann c) = now c := by funext d; rw [nowT, now, everyT_ann]

mutual
/-- `moves`, with the notes. -/
def movesT : C → Bool × An
  | .let d k => let (m, a) := movesT k; (m || gainT d k a, a.push (lvVars d.value))
  | .jp (.mk j _ _ _ v) k =>
    let (m, a) := movesT v
    let (n, b) := movesT k
    (m || n, .jp (a.rd.join b.rd) (a.un || b.un) j a b)
  | .cases (.mk _ _ z l) =>
    let (m, as) := movesTs l
    (m, .cases ((An.joins as).add z) (as.all An.un) z as)
  | .uset z _ y k _ => let (m, a) := movesT k; (m, a.push [z, y])
  | .sset z _ _ y _ k _ => let (m, a) := movesT k; (m, a.push [z, y])
  | c => (false, ann c)

def movesTs : Array (Alt .impure) → Bool × List An
  | ⟨l⟩ => movesTl l

def movesTl : List (Alt .impure) → Bool × List An
  | [] => (false, [])
  | a :: l => let (m, x) := movesTa a; let (n, xs) := movesTl l; (m || n, x :: xs)

def movesTa : Alt .impure → Bool × An
  | .alt _ _ c _ => movesT c
  | .ctorAlt _ c _ => movesT c
  | .default c => movesT c
end

mutual
theorem movesT_eq : ∀ c : C, movesT c = (moves c, ann c)
  | .let d k => by simp only [movesT, movesT_eq k, gainT_eq, moves, ann, Bool.or_comm]
  | .jp (.mk j _ _ _ v) k => by simp only [movesT, movesT_eq k, movesT_eq v, moves, ann]
  | .cases (.mk _ _ z l) => by simp only [movesT, movesTs_eq l, moves, ann]
  | .uset z _ y k _ => by simp only [movesT, movesT_eq k, moves, ann]
  | .sset z _ _ y _ k _ => by simp only [movesT, movesT_eq k, moves, ann]
  | .jmp .. => by simp only [movesT, moves]
  | .return _ => by simp only [movesT, moves]
  | .unreach _ => by simp only [movesT, moves]
  | .oset .. => by simp only [movesT, moves]
  | .inc .. => by simp only [movesT, moves]
  | .dec .. => by simp only [movesT, moves]
  | .del .. => by simp only [movesT, moves]
  | .setTag .. => by simp only [movesT, moves]

theorem movesTs_eq : ∀ l : Array (Alt .impure), movesTs l = (movesAs l, annAs l)
  | ⟨l⟩ => by simp only [movesTs, movesAs, annAs, movesTl_eq l]

theorem movesTl_eq : ∀ l : List (Alt .impure), movesTl l = (movesAl l, annAl l)
  | [] => by simp only [movesTl, movesAl, annAl]
  | a :: l => by simp only [movesTl, movesAl, annAl, movesTa_eq a, movesTl_eq l]

theorem movesTa_eq : ∀ a : Alt .impure, movesTa a = (movesA a, annA a)
  | .alt _ _ c _ => by simp only [movesTa, movesA, annA, movesT_eq c]
  | .ctorAlt _ c _ => by simp only [movesTa, movesA, annA, movesT_eq c]
  | .default c => by simp only [movesTa, movesA, annA, movesT_eq c]
end

/-- The first of a list of notes. -/
def An.first (dflt : An) : List An → An
  | [] => dflt
  | a :: _ => a

mutual
/-- `skC` with the notes of the code. -/
def skCT (D : List Ld) (a : An) : C → C
  | .let d k =>
    let (M, R) := D.partition (nowT (.let d k) a)
    wrap M (if gainT d k a.next then skCT (R ++ [d]) a.next k else .let d (skCT R a.next k))
  | .jp (.mk j n ps t v) k =>
    let (M, R) := D.partition (nowT (.jp (.mk j n ps t v) k) a)
    wrap M (.jp (.mk j n ps t (skCT R a.body v)) (skCT R a.next k))
  | .cases (.mk tn rt z l) =>
    let (M, R) := D.partition (nowT (.cases (.mk tn rt z l)) a)
    wrap M (.cases (.mk tn rt z (skAsT R a.alts l)))
  | .uset x i y k h =>
    let (M, R) := D.partition (nowT (.uset x i y k h) a)
    wrap M (.uset x i y (skCT R a.next k) h)
  | .sset x i o y ty k h =>
    let (M, R) := D.partition (nowT (.sset x i o y ty k h) a)
    wrap M (.sset x i o y ty (skCT R a.next k) h)
  | c => wrap (D.filter (nowT c a)) c

def skAsT (D : List Ld) (as : List An) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨skAlT D as l⟩

def skAlT (D : List Ld) (as : List An) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => skAT D (An.first (.leaf {} false (.return ⟨.anonymous⟩)) as) a :: skAlT D as.tail l

def skAT (D : List Ld) (n : An) : Alt .impure → Alt .impure
  | .alt x ps c h => .alt x ps (skCT D n c) h
  | .ctorAlt i c h => .ctorAlt i (skCT D n c) h
  | .default c => .default (skCT D n c)
end

theorem part_eq (D : List Ld) (c : C) : D.partition (nowT c (ann c)) = (D.filter (now c), rest D c) := by
  rw [List.partition_eq_filter_filter, nowT_eq]; rfl

mutual
/-- **`skCT` is `skC`**, where bindings may wait. -/
theorem skCT_eq : ∀ (c : C) (D : List Ld), skCT D (ann c) c = skC true D c
  | .let d k, D => by
    have hn : (ann (.let d k)).next = ann k := by rw [ann, next_push]
    simp only [skCT, skC, part_eq, hn, gainT_eq, skCT_eq k, Bool.true_and]
  | .jp (.mk j n ps t v) k, D => by
    have hn : (ann (.jp (.mk j n ps t v) k)).next = ann k := by rw [ann]; rfl
    have hb : (ann (.jp (.mk j n ps t v) k)).body = ann v := by rw [ann]; rfl
    simp only [skCT, skC, part_eq, hn, hb, skCT_eq k, skCT_eq v]
  | .cases (.mk tn rt z l), D => by
    have hn : (ann (.cases (.mk tn rt z l))).alts = annAs l := by rw [ann]; rfl
    simp only [skCT, skC, part_eq, hn, skAsT_eq l]
  | .uset x i y k h, D => by
    have hn : (ann (.uset x i y k h)).next = ann k := by rw [ann, next_push]
    simp only [skCT, skC, part_eq, hn, skCT_eq k]
  | .sset x i o y ty k h, D => by
    have hn : (ann (.sset x i o y ty k h)).next = ann k := by rw [ann, next_push]
    simp only [skCT, skC, part_eq, hn, skCT_eq k]
  | .jmp .., D => by simp only [skCT, skC, nowT_eq]
  | .return _, D => by simp only [skCT, skC, nowT_eq]
  | .unreach _, D => by simp only [skCT, skC, nowT_eq]
  | .oset .., D => by simp only [skCT, skC, nowT_eq]
  | .inc .., D => by simp only [skCT, skC, nowT_eq]
  | .dec .., D => by simp only [skCT, skC, nowT_eq]
  | .del .., D => by simp only [skCT, skC, nowT_eq]
  | .setTag .., D => by simp only [skCT, skC, nowT_eq]

theorem skAsT_eq : ∀ (l : Array (Alt .impure)) (D : List Ld), skAsT D (annAs l) l = skAs true D l
  | ⟨l⟩, D => by simp only [skAsT, skAs, annAs, skAlT_eq l]

theorem skAlT_eq : ∀ (l : List (Alt .impure)) (D : List Ld), skAlT D (annAl l) l = skAl true D l
  | [], _ => by simp only [skAlT, skAl]
  | a :: l, D => by simp only [skAlT, skAl, annAl, An.first, List.tail_cons, skAlT_eq l, skAT_eq a]

theorem skAT_eq : ∀ (a : Alt .impure) (D : List Ld), skAT D (annA a) a = skA true D a
  | .alt _ _ c _, D => by simp only [skAT, skA, annA, skCT_eq c]
  | .ctorAlt _ c _, D => by simp only [skAT, skA, annA, skCT_eq c]
  | .default c, D => by simp only [skAT, skA, annA, skCT_eq c]
end

/-- `skDecl` with the notes. A function of `K` is not walked over. -/
def skDeclT (K : Std.HashSet Name) (d : Decl .impure) : Decl .impure :=
  if K.contains d.name then d else
  { d with value := match d.value with
    | .code b => .code (skCT [] (ann b) b)
    | e => e }

theorem skDeclT_eq : skDeclT = skDecl := by
  funext K d
  unfold skDeclT
  split
  · rename_i h; exact (skDecl_keep h).symm
  · rename_i h
    unfold skDecl
    cases d.value <;> simp only [skCT_eq, Bool.eq_false_iff.2 h, Bool.not_false]

@[csimp] theorem skDecl_csimp : @skDecl = @skDeclT := skDeclT_eq.symm

/-- `sinkDs` with the notes. -/
def sinkDsT (K : Std.HashSet Name) : Nat → Array (Decl .impure) → Array (Decl .impure)
  | 0, ds => ds
  | n + 1, ds => if ds.any fun d => !K.contains d.name && match d.value with
      | .code b => (movesT b).1
      | _ => false
    then sinkDsT K n (ds.map (skDeclT K)) else ds

/-- **The pass `sink`** with the notes is the pass. -/
@[csimp] theorem sinkDs_csimp : @sinkDs = @sinkDsT := by
  funext K n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ds
    simp only [sinkDs, sinkDsT, sink1, skDeclT_eq, movesT_eq, ih]
    rfl

end Middle.Inline.Hyd.Sink
