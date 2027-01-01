import Middle.Inline.Hyd.Fast.Count
import Middle.Inline.Hyd.Fast.Scope

/-!
# The insertion of the reference counts in the number of join points

`goF` (`Count.lean`) makes the notes of a run of `let`s, and makes them again at each join point and at each alternative: quadratic in the number of
matches after one another. Here the code gets one tree of notes (`annL`), made from the end, with the live variables at each place in sets that share their
parts (`LS`). The pass `goL` goes down the code and the tree together.

At a join point the notes have all variables that its body reads, and the pass takes only the owned ones of these (`own`). The two agree on the owned variables
and on each variable that no body reads (`GoodT.same`). So a new variable must not be one of these (`B`); otherwise the pass goes on with `rcCodeBF`.

`goL_eq`: the pass is `rcCodeB`. `rcDeclBQ_csimp`: the pass of a declaration.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB
open PureVeir.Compiler.RC (fv letVars argsVars live count consumed ownedArgs decs incs mkDec mkInc initAfter objParams funWith altWith)

namespace Middle.Inline.Hyd.Fast

/-! ## Sets of live variables -/

/-- A set of variables. `xs` has all members and perhaps variables that were removed; `n` is its length and `c` the number of members. -/
structure LS where
  n : Nat := 0
  c : Nat := 0
  xs : List FVarId := []
  m : PM FVarId Unit := .empty
  sub : ∀ x, (m.get x).isSome = true → x ∈ xs := by simp

namespace LS

def has (s : LS) (x : FVarId) : Bool := (s.m.get x).isSome

/-- The members. -/
def l (s : LS) : List FVarId := s.xs.filter s.has

theorem mem_l {s : LS} {x : FVarId} : x ∈ s.l ↔ s.has x = true := by
  rw [l, List.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨s.sub x h, h⟩⟩

def add (s : LS) (y : FVarId) : LS := if s.has y then s else
  { n := s.n + 1, c := s.c + 1, xs := y :: s.xs, m := s.m.insert y (), sub := by
      intro x hx
      rw [PM.get_insert] at hx
      by_cases h : y = x
      · exact List.mem_cons.2 (.inl h.symm)
      · rw [ite_eq_right h] at hx; exact List.mem_cons_of_mem _ (s.sub x hx) }

def adds (s : LS) (ys : List FVarId) : LS := ys.foldl add s

/-- The same set; `xs` without the removed variables if these are more than half of it. -/
def tidy (s : LS) : LS := if 2 * s.c + 8 < s.n then ({} : LS).adds s.l else s

/-- The set without `y`, not tidied. -/
def del0 (s : LS) (y : FVarId) : LS := if s.has y then
  { n := s.n, c := s.c - 1, xs := s.xs, m := s.m.erase y, sub := by
      intro x hx
      rw [PM.get_erase] at hx
      by_cases h : y = x
      · rw [ite_eq_left h] at hx; cases hx
      · rw [ite_eq_right h] at hx; exact s.sub x hx } else s

def del (s : LS) (y : FVarId) : LS := (s.del0 y).tidy
def dels(s : LS) (ys : List FVarId) : LS := ys.foldl del s

/-- The union: the members of the smaller set go into the larger one. -/
def join (s t : LS) : LS := if s.n ≤ t.n then t.adds s.l else s.adds t.l

@[simp] theorem has_empty (x : FVarId) : ({} : LS).has x = false := by simp [has]

theorem has_add {s : LS} {y x : FVarId} : (s.add y).has x = true ↔ x = y ∨ s.has x = true := by
  unfold add
  split
  · rename_i h
    exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
  · simp only [has, PM.get_insert]
    by_cases e : y = x
    · simp [e]
    · simp [e, Ne.symm e]

theorem has_adds {x : FVarId} : ∀ {ys : List FVarId} {s : LS}, (s.adds ys).has x = true ↔ x ∈ ys ∨ s.has x = true
  | [], s => by simp [adds]
  | y :: ys, s => by
    show ((s.add y).adds ys).has x = true ↔ _
    rw [has_adds, has_add, List.mem_cons]
    grind

theorem has_tidy {s : LS} {x : FVarId} : s.tidy.has x = true ↔ s.has x = true := by
  unfold tidy
  split
  · rw [has_adds, mem_l, has_empty]; simp
  · exact Iff.rfl

theorem has_del {s : LS} {y x : FVarId} : (s.del y).has x = true ↔ x ≠ y ∧ s.has x = true := by
  rw [del, has_tidy]
  unfold del0
  split
  · simp only [has, PM.get_erase]
    by_cases e : y = x
    · simp [e]
    · simp [e, Ne.symm e]
  · rename_i h
    exact ⟨fun h' => ⟨fun e => h (e ▸ h'), h'⟩, fun h' => h'.2⟩

theorem has_dels {x : FVarId} : ∀ {ys : List FVarId} {s : LS}, (s.dels ys).has x = true ↔ x ∉ ys ∧ s.has x = true
  | [], s => by simp [dels]
  | y :: ys, s => by
    show ((s.del y).dels ys).has x = true ↔ _
    rw [has_dels, has_del, List.mem_cons]
    grind

theorem has_join {s t : LS} {x : FVarId} : (s.join t).has x = true ↔ s.has x = true ∨ t.has x = true := by
  unfold join
  split
  · rw [has_adds, mem_l]
  · rw [has_adds, mem_l]; exact Or.comm

end LS

/-! ## The notes -/

/-- The live variables of a piece of code (`s`) and of its parts. At a join point `b` are those of its body without the parameters. -/
inductive Lv
  | leaf (s : LS)
  | step (s : LS) (k : Lv)
  | jp (s b : LS) (v k : Lv)
  | cases (s : LS) (as : Array Lv)

namespace Lv

def s : Lv → LS
  | .leaf s => s
  | .step s _ => s
  | .jp s _ _ _ => s
  | .cases s _ => s

def next : Lv → Lv
  | .step _ k => k
  | .jp _ _ _ k => k
  | a => a

def body : Lv → Lv
  | .jp _ _ v _ => v
  | a => a

def read : Lv → LS
  | .jp _ b _ _ => b
  | _ => {}

def alts : Lv → Array Lv
  | .cases _ as => as
  | _ => #[]

end Lv

/-- The variables that the bodies of the join points read. -/
def Jl (J : PM FVarId LS) (j : FVarId) : List FVarId := match J.get j with
  | some s => s.l
  | none => []

/-- What one of the alternatives reads. -/
def joinsL (as : List Lv) : LS := as.foldr (fun a r => a.s.join r) {}

theorem has_joinsL {x : FVarId} : ∀ {as : List Lv}, (joinsL as).has x = true ↔ ∃ a ∈ as, a.s.has x = true
  | [] => by simp [joinsL]
  | a :: as => by
    show (a.s.join (joinsL as)).has x = true ↔ _
    rw [LS.has_join, has_joinsL]
    simp

/-- The notes of code, for the variables `J` of the join points. -/
def annL (J : PM FVarId LS) : Code .impure → Lv
  | .let d k => let a := annL J k; .step ((a.s.del d.fvarId).adds (letVars d.value)) a
  | .jp d k =>
    let v := annL J d.value
    let b := v.s.dels (d.params.toList.map (·.fvarId))
    let a := annL (J.insert d.fvarId b) k
    .jp a.s b v a
  | .cases cs =>
    let as := cs.alts.attach.map fun ⟨a, _⟩ => annL J a.getCode
    .cases ((joinsL as.toList).add cs.discr) as
  | .jmp j args => .leaf ((match J.get j with | some s => s | none => {}).adds (argsVars args))
  | .uset x _ y k _ => let a := annL J k; .step (a.s.adds [x, y]) a
  | .sset x _ _ y _ k _ => let a := annL J k; .step (a.s.adds [x, y]) a
  | c => .leaf (({} : LS).adds (RC.fvD (Jl J) c))
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

theorem s_leaf (s : LS) : (Lv.leaf s).s = s := rfl
theorem s_step (s : LS) (k : Lv) : (Lv.step s k).s = s := rfl
theorem s_jp (s b : LS) (v k : Lv) : (Lv.jp s b v k).s = s := rfl
theorem s_cases (s : LS) (as : Array Lv) : (Lv.cases s as).s = s := rfl

/-- `x` is not a parameter. -/
theorem par_iff {x : FVarId} {ps : Array (Param .impure)} : (!(ps.toList.any (·.fvarId == x))) = true ↔ x ∉ ps.toList.map (·.fvarId) := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, List.mem_map]
  simp only [beq_iff_eq]

/-- Whether `x` is free depends only on whether the join points have `x`. -/
theorem fv_at {x : FVarId} (c : Code .impure) : ∀ {J J' : FVarId → List FVarId}, (∀ j, x ∈ J j ↔ x ∈ J' j) → (x ∈ fv J c ↔ x ∈ fv J' c) := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro J J' h
  cases c with
  | jp d k =>
    rw [fv, fv]
    refine ih _ (by simp <;> omega) k rfl fun j => ?_
    split
    · rw [List.mem_filter, List.mem_filter, ih _ (by have := sizeOf_value d; simp; omega) d.value rfl h]
    · exact h j
  | cases cs =>
    rw [fv, fv]
    simp only [List.mem_cons, List.mem_flatMap]
    refine or_congr Iff.rfl (exists_congr fun a => and_congr Iff.rfl ?_)
    exact ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl h
  | jmp j args => rw [fv, fv, List.mem_append, List.mem_append, h j]
  | «return» y => rw [fv, fv]
  | unreach t => rw [fv, fv]
  | «let» d k => rw [fv, fv, List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, ih _ (by simp <;> omega) k rfl h]
  | «fun» d k _ => rw [fv.eq_def J, fv.eq_def J']; exact ih _ (by simp <;> omega) k rfl h
  | _ =>
    rw [fv, fv]
    simp only [List.mem_cons, List.mem_append, List.cons_append]
    rw [ih _ (by simp <;> omega) _ rfl h]

/-- **The notes have the live variables.** -/
theorem has_annL {x : FVarId} (c : Code .impure) : ∀ {J : PM FVarId LS}, (annL J c).s.has x = true ↔ x ∈ fv (Jl J) c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c x with
  | ind n ih =>
  subst hn
  intro J
  cases c with
  | «let» d k =>
    rw [annL, fv, List.mem_append, List.mem_filter, bne_iff_ne]
    simp only [s_step, s_jp, s_cases, s_leaf]
    rw [LS.has_adds, LS.has_del, ih _ (by simp <;> omega) k rfl]
    grind
  | jp d k =>
    rw [annL, fv]
    simp only [s_step, s_jp, s_cases, s_leaf]
    refine (ih _ (by simp <;> omega) k rfl).trans (fv_at k fun j => ?_)
    unfold Jl
    rw [PM.get_insert]
    by_cases e : d.fvarId = j
    · rw [ite_eq_left e, ite_eq_left (by simp [e])]
      dsimp only
      rw [LS.mem_l, LS.has_dels, ih _ (by have := sizeOf_value d; simp; omega) d.value rfl, List.mem_filter, par_iff, and_comm]
      rfl
    · rw [ite_eq_right e, ite_eq_right (by simpa using Ne.symm e)]
  | cases cs =>
    rw [annL, fv]
    simp only [s_step, s_jp, s_cases, s_leaf]
    rw [LS.has_add, has_joinsL, List.mem_cons, List.mem_flatMap, Array.toList_map]
    refine or_congr Iff.rfl ?_
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun a => and_congr Iff.rfl ?_
    exact ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl
  | jmp j args =>
    rw [annL, fv]
    simp only [s_step, s_jp, s_cases, s_leaf]
    rw [LS.has_adds, List.mem_append]
    refine or_congr Iff.rfl ?_
    unfold Jl
    cases J.get j with
    | some s => exact LS.mem_l.symm
    | none => simp
  | uset x' i y k _ =>
    rw [annL, fv]
    simp only [s_step]
    rw [LS.has_adds, ih _ (by simp <;> omega) k rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  | sset x' i o y t k _ =>
    rw [annL, fv]
    simp only [s_step]
    rw [LS.has_adds, ih _ (by simp <;> omega) k rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  | _ => rw [annL, s_leaf, LS.has_adds, RC.mem_fvD _ fun _ _ => Iff.rfl] <;> simp

/-! ## The pass -/

/-- `rcCodeB` for the owned variables `Δr` (the last one first), their set `D` and the notes `a` of the code. `B` has what the join points in scope read. -/
def goL (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (B : LS) (a : Lv) : Code .impure → Code .impure
  | .let d k =>
    let y := d.fvarId
    if D.contains y || (C.isObj y && B.has y) then rcCodeBF C Δr.reverse (.let d k) else
    let S := a.next.s
    let ly := S.has y
    let gone := (letVars d.value).filter fun x => !S.has x
    let cons := consumed C.toCtx d.value
    let consD := cons.eraseDups
    let bu := borUses C d.value
    let pre := consD.filterMap fun x =>
      if D.contains x then some (x, count cons x + (if !gone.contains x || bu.contains x then 1 else 0) - 1)
      else if C.bor.contains x then some (x, count cons x) else none
    let own := gone.eraseDups.filter fun x => D.contains x
    let r := cut (own.contains ·) own.length Δr List.nil
    let dead := r.1.filter fun x => !(consD.contains x) || bu.contains x
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yBor := C.projB && C.isObj y && match d.value with
      | .oproj _ x _ => C.bor.contains x
      | _ => false
    let yOwned := C.isObj y && ly && !yBor
    let Δ' := if yOwned then y :: r.2 else r.2
    let D1 := delL D own
    let D' := if yOwned then D1.insert y else D1
    let C' : CtxB := if yBor then { C with bor := y :: C.bor } else C
    let post : Code .impure → Code .impure := fun k => initAfter C.toCtx y d.value (
      let k := decs dead k
      if C.isObj y && !ly && !isProj then mkDec y k
      else if isProj && yOwned then mkInc y 1 k else k)
    incs pre (.let d (post (goL C' Δ' D' B a.next k)))
  | .jp d k =>
    let Δ := Δr.reverse
    let lb := a.body.s
    let own := Δ.filter fun x => lb.has x && !(d.params.toList.any (·.fvarId == x))
    let ps := objParams C.toCtx d.params
    if ps.all (fun x => !D.contains x && !B.has x) && decide ps.Nodup then
      let C' : CtxB := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
      let Δb := own ++ ps.filter fun x => lb.has x
      let body := decs (ps.filter fun x => !(lb.has x)) (goL C Δb.reverse (insL {} Δb) B a.body d.value)
      .jp (funWith d body) (goL C' Δr D (a.read.join B) a.next k)
    else rcCodeBF C Δ (.jp d k)
  | .cases cs =>
    let Δ := Δr.reverse
    .cases (cs.updateAlts (Array.zipWith (fun ⟨c, _⟩ n =>
      let la := n.s
      let Δa := Δ.filter fun x => la.has x
      altWith c (decs (Δ.filter fun x => !(la.has x)) (goL C Δa.reverse (insL {} Δa) B n c.getCode))) cs.alts.attach a.alts))
  | c => rcCodeBF C Δr.reverse c
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

/-- What the pass knows about its state. -/
structure GoodT (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (B : LS) (J : PM FVarId LS) (c : Code .impure) : Prop where
  less : ∀ j x, x ∈ C.jpFV j → x ∈ Jl J j
  read : ∀ j x, x ∈ Jl J j → B.has x = true
  own : ∀ j x, x ∈ Δr → x ∈ Jl J j → x ∈ C.jpFV j
  set : ∀ x, x ∈ D ↔ x ∈ Δr
  live : ∀ x ∈ Δr, x ∈ fv C.jpFV c
  nodup : Δr.Nodup

/-- The notes agree with the pass on the owned variables and on those that no join point reads. -/
theorem GoodT.same {C : CtxB} {Δr : List FVarId} {D : Std.HashSet FVarId} {B : LS} {J : PM FVarId LS} {c : Code .impure} (h : GoodT C Δr D B J c)
    {x : FVarId} (hx : x ∈ Δr ∨ B.has x = false) (c' : Code .impure) : (annL J c').s.has x = (RC.live C.toCtx c').contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, has_annL]
  refine fv_at c' fun j => ⟨fun hj => ?_, h.less j x⟩
  rcases hx with hx | hx
  · exact h.own j x hx hj
  · rw [h.read j x hj] at hx; cases hx

theorem jpFV_cons (C : CtxB) (j : FVarId) (fl : List Bool) (l : List FVarId) (i : FVarId) :
    ({ C with jps := (j, fl, l) :: C.jps } : CtxB).jpFV i = if j = i then l else C.jpFV i := by
  unfold RC.Ctx.jpFV
  dsimp only
  rw [List.find?_cons]
  by_cases h : j = i
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.2 h]

/-- **The pass with the notes is `rcCodeB`.** -/
theorem goL_eq (c : Code .impure) : ∀ (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (B : LS) (J : PM FVarId LS), GoodT C Δr D B J c →
    goL C Δr D B (annL J c) c = rcCodeB C Δr.reverse c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro C Δr D B J h
  have hc : ∀ x, D.contains x = Δr.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem, h.set]
  cases c with
  | «let» d k =>
    have hnx : (annL J (.let d k)).next = annL J k := by rw [annL]; rfl
    rw [goL, hnx]
    dsimp only
    by_cases hy : (D.contains d.fvarId || (C.isObj d.fvarId && B.has d.fvarId)) = true
    · rw [ite_eq_left hy]; exact rcCodeBF_eq _ _ _
    rw [ite_eq_right hy, rcCodeB]
    dsimp only
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, Bool.not_eq_true] at hy
    have hLy : C.isObj d.fvarId = true → (annL J k).s.has d.fvarId = (live C.toCtx k).contains d.fvarId := fun ho => h.same (.inr (hy.2 ho)) k
    have hLx : ∀ x ∈ Δr, (annL J k).s.has x = (live C.toCtx k).contains x := fun x hx => h.same (.inl hx) k
    generalize (annL J k).s.has = L at hLy hLx ⊢
    -- the variables that die at the `let` are among its operands
    have hdie : ∀ x ∈ Δr, (live C.toCtx k).contains x = false → x ∈ letVars d.value := by
      intro x hx hk
      have h1 := h.live x hx
      rw [fv, List.mem_append, List.mem_filter] at h1
      refine h1.resolve_right fun h2 => ?_
      rw [show (live C.toCtx k).contains x = true from List.contains_iff_mem.2 h2.1] at hk; cases hk
    have hown : ∀ x ∈ Δr, (((letVars d.value).filter fun x => !L x).eraseDups.filter fun x => D.contains x).contains x =
        !(live C.toCtx k).contains x := by
      intro x hx
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_eraseDups, List.mem_filter, hc, hLx x hx]
      simp only [Bool.not_eq_true', List.contains_iff_mem]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hdie x hx h, h⟩, hx⟩⟩
    have hsub : ∀ x ∈ (((letVars d.value).filter fun x => !L x).eraseDups.filter fun x => D.contains x), x ∈ Δr := by
      intro x hx
      have := (List.mem_filter.1 hx).2
      rwa [hc, List.contains_iff_mem] at this
    have hcut := cut_eq _ _ Δr List.nil (countP_contains h.nodup ((List.nodup_eraseDups).filter _) hsub)
    set own := ((letVars d.value).filter fun x => !L x).eraseDups.filter fun x => D.contains x
    clear_value own
    have h1 : (Δr.filter (own.contains ·)).reverse = Δr.reverse.filter fun x => !(live C.toCtx k).contains x := by
      rw [← List.filter_reverse]
      exact List.filter_congr fun x hx => hown x (List.mem_reverse.1 hx)
    have h2 : (Δr.filter fun x => !own.contains x).reverse = Δr.reverse.filter fun x => (live C.toCtx k).contains x := by
      rw [← List.filter_reverse]
      exact List.filter_congr fun x hx => by rw [hown x (List.mem_reverse.1 hx), Bool.not_not]
    have hpre : ((consumed C.toCtx d.value).eraseDups.filterMap fun x =>
        if D.contains x then some (x, count (consumed C.toCtx d.value) x +
          (if !((letVars d.value).filter fun x => !L x).contains x || (borUses C d.value).contains x then 1 else 0) - 1)
        else if C.bor.contains x then some (x, count (consumed C.toCtx d.value) x) else none) =
      ((consumed C.toCtx d.value).eraseDups.filterMap fun x =>
        if Δr.reverse.contains x then some (x, count (consumed C.toCtx d.value) x +
          (if (live C.toCtx k).contains x || (borUses C d.value).contains x then 1 else 0) - 1)
        else if C.bor.contains x then some (x, count (consumed C.toCtx d.value) x) else none) := by
      refine filterMap_congr_mem fun x hx => ?_
      have hv := mem_consumed (List.mem_eraseDups.1 hx)
      have h4 : Δr.reverse.contains x = D.contains x := by rw [hc, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_reverse]
      rw [h4]
      by_cases hD : D.contains x = true
      · have hx' : x ∈ Δr := by rwa [hc, List.contains_iff_mem] at hD
        have h3 : (!((letVars d.value).filter fun x => !L x).contains x) = (live C.toCtx k).contains x := by
          rw [← hLx x hx', Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_filter]
          simp [hv]
        rw [h3]
      · rw [ite_eq_right hD, ite_eq_right hD]
    have hrec : ∀ (b o : Bool), (o = true → C.isObj d.fvarId = true ∧ (live C.toCtx k).contains d.fvarId = true) →
        goL (if b then { C with bor := d.fvarId :: C.bor } else C)
          (if o then d.fvarId :: Δr.filter (fun x => !own.contains x) else Δr.filter fun x => !own.contains x)
          (if o then (delL D own).insert d.fvarId else delL D own) B (annL J k) k =
        rcCodeB (if b then { C with bor := d.fvarId :: C.bor } else C)
          (Δr.reverse.filter (fun x => (live C.toCtx k).contains x) ++ if o then [d.fvarId] else []) k := by
      intro b o ho
      have hj : (if b then { C with bor := d.fvarId :: C.bor } else C).toCtx.jpFV = C.toCtx.jpFV := by split <;> rfl
      have hm : ∀ x ∈ Δr.filter (fun x => !own.contains x), x ∈ Δr := fun x hx => (List.mem_filter.1 hx).1
      rw [ih _ (by simp <;> omega) k rfl _ _ _ _ J ⟨by rw [hj]; exact h.less, h.read, ?_, ?_, ?_, ?_⟩]
      · congr 1
        rw [← h2]
        cases o <;> simp
      · intro j x hx hjx
        rw [hj]
        cases o
        · exact h.own j x (hm x hx) hjx
        · rcases List.mem_cons.1 hx with rfl | hx
          · have := h.read j _ hjx
            rw [hy.2 (ho rfl).1] at this; cases this
          · exact h.own j x (hm x hx) hjx
      · intro x
        have h3 : x ∈ delL D own ↔ x ∈ Δr.filter fun x => !own.contains x := by
          rw [mem_delL, h.set, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
        cases o
        · exact h3
        · simp only [ite_true, Std.HashSet.mem_insert, h3, List.mem_cons, beq_iff_eq]
          exact or_congr eq_comm Iff.rfl
      · intro x hx
        rw [hj]
        have h3 : ∀ x ∈ Δr.filter (fun x => !own.contains x), x ∈ fv C.jpFV k := by
          intro x hx
          rw [← List.mem_reverse, h2, List.mem_filter, List.contains_iff_mem] at hx
          exact hx.2
        cases o
        · exact h3 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.contains_iff_mem.1 (ho rfl).2
          · exact h3 x hx
      · cases o
        · exact h.nodup.filter _
        · refine List.nodup_cons.2 ⟨fun hx => ?_, h.nodup.filter _⟩
          have := hy.1
          rw [hc, List.contains_iff_mem.2 (hm _ hx)] at this; cases this
    have hdead : ((Δr.filter (own.contains ·)).reverse ++ List.nil).filter
          (fun x => !((consumed C.toCtx d.value).eraseDups.contains x) || (borUses C d.value).contains x) =
        Δr.reverse.filter fun x => !(live C.toCtx k).contains x &&
          (!((consumed C.toCtx d.value).eraseDups.contains x) || (borUses C d.value).contains x) := by
      rw [List.append_nil, h1, List.filter_filter]
      exact List.filter_congr fun x _ => Bool.and_comm _ _
    rw [hpre, hcut]
    dsimp only
    have hly : (C.isObj d.fvarId && L d.fvarId) = (C.isObj d.fvarId && (live C.toCtx k).contains d.fvarId) := by
      cases ho : C.isObj d.fvarId with
      | true => rw [hLy ho]
      | false => rfl
    have hln : (C.isObj d.fvarId && !L d.fvarId) = (C.isObj d.fvarId && !(live C.toCtx k).contains d.fvarId) := by
      cases ho : C.isObj d.fvarId with
      | true => rw [hLy ho]
      | false => rfl
    rw [hdead, hly, hln, hrec _ _ (by intro h; simp only [Bool.and_eq_true] at h; exact h.1)]
    rfl
  | jp d k =>
    have hnx : (annL J (.jp d k)).next = annL (J.insert d.fvarId ((annL J d.value).s.dels (d.params.toList.map (·.fvarId)))) k := by rw [annL]; rfl
    have hbd : (annL J (.jp d k)).body = annL J d.value := by rw [annL]; rfl
    have hrd : (annL J (.jp d k)).read = (annL J d.value).s.dels (d.params.toList.map (·.fvarId)) := by rw [annL]; rfl
    rw [goL, hnx, hbd, hrd]
    dsimp only
    split
    swap
    · exact rcCodeBF_eq _ _ _
    rename_i hps
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hps
    rw [rcCodeB]
    dsimp only
    have hb : ∀ x, ((live C.toCtx d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains x =
        ((live C.toCtx d.value).contains x && !(d.params.toList.any (·.fvarId == x))) := by
      intro x
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    have hLx : ∀ x ∈ Δr, (annL J d.value).s.has x = (live C.toCtx d.value).contains x := fun x hx => h.same (.inl hx) _
    have hLp : ∀ x ∈ objParams C.toCtx d.params, (annL J d.value).s.has x = (live C.toCtx d.value).contains x :=
      fun x hx => h.same (.inr (hps.1 x hx).2) _
    have e1 : (Δr.reverse.filter fun x => (annL J d.value).s.has x && !(d.params.toList.any (·.fvarId == x))) =
        Δr.reverse.filter fun x => ((live C.toCtx d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains x :=
      List.filter_congr fun x hx => by rw [hb, hLx x (List.mem_reverse.1 hx)]
    have e2 : ((objParams C.toCtx d.params).filter fun x => (annL J d.value).s.has x) =
        (objParams C.toCtx d.params).filter fun x => (live C.toCtx d.value).contains x := List.filter_congr hLp
    have e3 : ((objParams C.toCtx d.params).filter fun x => !(annL J d.value).s.has x) =
        (objParams C.toCtx d.params).filter fun x => !(live C.toCtx d.value).contains x := List.filter_congr fun x hx => by rw [hLp x hx]
    have hbx : ∀ x, x ∈ ((annL J d.value).s.dels (d.params.toList.map (·.fvarId))).l ↔
        ((annL J d.value).s.has x && !(d.params.toList.any (·.fvarId == x))) = true := by
      intro x
      rw [LS.mem_l, LS.has_dels, Bool.and_eq_true, par_iff, and_comm]
    rw [e2, e3]
    rw [ih _ (by have := sizeOf_value d; simp; omega) d.value rfl C _ _ B J ⟨h.less, h.read, ?own, ?set, ?live, ?nodup⟩, List.reverse_reverse]
    case own =>
      intro j x hx hj
      rw [List.mem_reverse, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h.own j x (List.mem_reverse.1 (List.mem_filter.1 hx).1) hj
      · have := (hps.1 x (List.mem_filter.1 hx).1).2
        rw [h.read j x hj] at this; cases this
    case set => intro x; simp only [mem_insL, List.mem_reverse, Std.HashSet.not_mem_empty, or_false]
    case live =>
      intro x hx
      rw [List.mem_reverse, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [e1, List.mem_filter, hb, Bool.and_eq_true, List.contains_iff_mem] at hx
        exact hx.2.1
      · exact List.contains_iff_mem.1 (List.mem_filter.1 hx).2
    case nodup =>
      rw [List.nodup_reverse, List.nodup_append]
      refine ⟨(List.nodup_reverse.2 h.nodup).filter _, hps.2.filter _, fun x hx y hy e => ?_⟩
      subst e
      have := (hps.1 x (List.mem_filter.1 hy).1).1
      rw [hc, List.contains_iff_mem.2 (List.mem_reverse.1 (List.mem_filter.1 hx).1)] at this; cases this
    rw [ih _ (by simp <;> omega) k rfl _ Δr D _ (J.insert d.fvarId ((annL J d.value).s.dels (d.params.toList.map (·.fvarId))))
      ⟨?less, ?read, ?own', h.set, ?live', h.nodup⟩, e1]
    case less =>
      intro j x hx
      rw [jpFV_cons] at hx
      unfold Jl
      rw [PM.get_insert]
      split at hx
      · rename_i e
        rw [ite_eq_left e]
        exact (hbx x).2 (List.mem_filter.1 hx).2
      · rename_i e
        rw [ite_eq_right e]
        exact h.less j x hx
    case read =>
      intro j x hx
      unfold Jl at hx
      rw [PM.get_insert] at hx
      rw [LS.has_join]
      by_cases e : d.fvarId = j
      · rw [ite_eq_left e] at hx; exact .inl (LS.mem_l.1 hx)
      · rw [ite_eq_right e] at hx; exact .inr (h.read j x hx)
    case own' =>
      intro j x hx hj
      rw [jpFV_cons]
      unfold Jl at hj
      rw [PM.get_insert] at hj
      by_cases e : d.fvarId = j
      · rw [ite_eq_left e] at hj ⊢
        exact List.mem_filter.2 ⟨List.mem_reverse.2 hx, (hbx x).1 hj⟩
      · rw [ite_eq_right e] at hj ⊢; exact h.own j x hx hj
    case live' =>
      intro x hx
      have h1 := h.live x hx
      rw [fv] at h1
      refine (fv_at k fun j => ?_).1 h1
      rw [jpFV_cons]
      by_cases e : d.fvarId = j
      · rw [ite_eq_left e, ite_eq_left (by simp [e]), e1]
        exact ⟨fun h => List.mem_filter.2 ⟨List.mem_reverse.2 hx, List.contains_iff_mem.2 h⟩, fun h => List.contains_iff_mem.1 (List.mem_filter.1 h).2⟩
      · rw [ite_eq_right e, ite_eq_right (by simpa using Ne.symm e)]
  | cases cs =>
    have hal : (annL J (.cases cs)).alts = cs.alts.attach.map fun a => annL J a.1.getCode := by rw [annL]; rfl
    rw [goL, hal, rcCodeB]
    dsimp only
    congr 2
    rw [Array.zipWith_map_right, Array.zipWith_self]
    refine Array.map_congr_left fun a _ => ?_
    have hLx : ∀ x ∈ Δr.reverse, (annL J a.1.getCode).s.has x = (live C.toCtx a.1.getCode).contains x :=
      fun x hx => h.same (.inl (List.mem_reverse.1 hx)) _
    have e1 : (Δr.reverse.filter fun x => (annL J a.1.getCode).s.has x) = Δr.reverse.filter fun x => (live C.toCtx a.1.getCode).contains x :=
      List.filter_congr hLx
    have e2 : (Δr.reverse.filter fun x => !(annL J a.1.getCode).s.has x) = Δr.reverse.filter fun x => !(live C.toCtx a.1.getCode).contains x :=
      List.filter_congr fun x hx => by rw [hLx x hx]
    rw [e1, e2, ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl C _ _ B J ⟨h.less, h.read, ?_, ?_, ?_, ?_⟩, List.reverse_reverse]
    · intro j x hx hj
      exact h.own j x (List.mem_reverse.1 (List.mem_filter.1 (List.mem_reverse.1 hx)).1) hj
    · intro x; simp [mem_insL]
    · intro x hx
      exact List.contains_iff_mem.1 (List.mem_filter.1 (List.mem_reverse.1 hx)).2
    · exact List.nodup_reverse.2 ((List.nodup_reverse.2 h.nodup).filter _)
  | _ => rw [goL, rcCodeBF_eq] <;> simp

/-! ## Declarations -/

/-- The pass from the start of a body with the notes `a`, where no join point is in scope. -/
def startT (C : CtxB) (Δ : List FVarId) (a : Lv) (c : Code .impure) : Code .impure :=
  if (Δ.all fun x => a.s.has x) && decide (Δ.Nodup) then goL C Δ.reverse (insL {} Δ) {} a c else rcCodeBF C Δ c

theorem Jl_empty (j : FVarId) : Jl .empty j = [] := by unfold Jl; rw [PM.get_empty]

theorem has_start {C : RC.Ctx} (hC : C.jps = []) (c : Code .impure) (x : FVarId) : (annL .empty c).s.has x = (live C c).contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, has_annL]
  refine fv_at c fun j => ?_
  rw [Jl_empty, RC.Ctx.jpFV, hC]; rfl

theorem startT_eq {C : CtxB} (hC : C.jps = []) (Δ : List FVarId) (c : Code .impure) : startT C Δ (annL .empty c) c = rcCodeB C Δ c := by
  unfold startT
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hj : ∀ j, C.jpFV j = [] := fun j => by rw [RC.Ctx.jpFV, hC]; rfl
    rw [goL_eq c C _ _ _ .empty ⟨?_, ?_, ?_, ?_, ?_, List.nodup_reverse.2 h.2⟩, List.reverse_reverse]
    · intro j x hx; rw [hj] at hx; cases hx
    · intro j x hx; rw [Jl_empty] at hx; cases hx
    · intro j x _ hx; rw [Jl_empty] at hx; cases hx
    · intro x; simp [mem_insL]
    · intro x hx
      have := h.1 x (List.mem_reverse.1 hx)
      rw [has_start hC] at this
      exact List.contains_iff_mem.1 this
  · exact rcCodeBF_eq _ _ _

/-- What `rcDeclBQ` knows at the start of the body `b`. -/
def startC (F G : Name → Option (List Bool)) (d : Decl .impure) (init projB : Bool) (b : Code .impure) : CtxB :=
  let H := insL {} ((d.params.toList.filterMap fun p => match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none) ++ RC.objVarsCode b)
  let g := G d.name
  { isObj := fun x => H.contains x
    params := F
    init
    bor := d.params.toList.zipIdx.filterMap fun (p, i) => if H.contains p.fvarId && !ownedF g i then some p.fvarId else none
    projB }

/-- The parameters that the body owns. -/
def startP (C : CtxB) (d : Decl .impure) : List FVarId := (objParams C.toCtx d.params).filter fun x => !C.bor.contains x

/-- `rcDeclBQ` with the notes. -/
def rcDeclBT (F G : Name → Option (List Bool)) (d : Decl .impure) (init projB : Bool) : Decl .impure :=
  match d.value with
  | .code b =>
    let C := startC F G d init projB b
    let ps := startP C d
    let a := annL .empty b
    { d with value := .code (decs (ps.filter fun x => !(a.s.has x)) (startT C (ps.filter fun x => a.s.has x) a b)) }
  | .extern _ => d

/-- **The pass of a declaration.** -/
@[csimp] theorem rcDeclBQ_csimp : @rcDeclBQ = @rcDeclBT := by
  funext F G d init projB
  unfold rcDeclBQ rcDeclBT
  split
  · rename_i b hb
    have key : ∀ (C : CtxB) (ps : List FVarId), C.jps = [] →
        decs (ps.filter fun x => !((fvS C.jpFV b).contains x)) (startF C (ps.filter fun x => (fvS C.jpFV b).contains x) b fun Δ D A => goF C Δ D A b) =
        decs (ps.filter fun x => !((annL .empty b).s.has x)) (startT C (ps.filter fun x => (annL .empty b).s.has x) (annL .empty b) b) := by
      intro C ps hC
      simp only [startF_goF, contains_fvS, startT_eq hC, has_start hC]
    rw [hb]
    exact congrArg (fun c => ({ d with value := .code c } : Decl .impure)) (key (startC F G d init projB b) (startP (startC F G d init projB b) d) rfl)
  · rename_i h; simp only [h]

end Middle.Inline.Hyd.Fast
