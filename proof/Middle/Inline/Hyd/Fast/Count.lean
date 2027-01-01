import Middle.Inline.Hyd.Fast.Box
import Middle.Inline.Hyd.Route
import PureVeir.Compiler.EmitFast

/-!
# The insertion of the reference counts in linear time for straight code

`rcCodeB` of pure-veir computes the live variables of the rest of the code at each `let` and then looks at each owned variable. For a function with
`n` instructions and `n` variables in scope this takes time `n³` (`rcCodeBF` of pure-veir too).

* `fvS`: the free variables as a set. `annS`: for each `let` of a run of `let`s, whether its variable is live after it, and which of its operands are not.
* `goF`: the pass, which gets these notes and holds the owned variables in a set and in a list, the last one first. At a `let` it removes only the
  variables that die there. `rcCodeQ_eq`: it is `rcCodeB`.
* `rcDeclBQ_eq`, `rcProgBQ_eq`: the pass of a declaration and of a program, with the signature in a table.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB
open PureVeir.Compiler.RC (fv letVars argsVars live count consumed ownedArgs decs incs mkDec mkInc initAfter objParams funWith altWith)

namespace Middle.Inline.Hyd.Fast

/-! ## The free variables as a set -/

/-- The set with the elements of a list. -/
def insL (S : Std.HashSet FVarId) (l : List FVarId) : Std.HashSet FVarId := l.foldl (fun S x => S.insert x) S

theorem mem_insL {x : FVarId} : ∀ {l : List FVarId} {S : Std.HashSet FVarId}, x ∈ insL S l ↔ x ∈ l ∨ x ∈ S
  | [], S => by simp [insL]
  | a :: l, S => by
    show x ∈ insL (S.insert a) l ↔ _
    rw [mem_insL, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    grind

theorem sizeOf_value (d : FunDecl .impure) : sizeOf d.value < sizeOf d := by
  cases d; simp [FunDecl.value]

theorem sizeOf_alt {cs : Cases .impure} {a : Alt .impure} (h : a ∈ cs.alts) : sizeOf a.getCode < sizeOf cs := by
  have h1 := Array.sizeOf_lt_of_mem h
  have h2 : sizeOf a.getCode < sizeOf a := by cases a <;> simp [Alt.getCode]
  cases cs; simp [Cases.alts] at h1 ⊢; omega

/-- The variables of `fv`, as a set. -/
def fvS (J : FVarId → List FVarId) : Code .impure → Std.HashSet FVarId
  | .let d k => insL ((fvS J k).erase d.fvarId) (letVars d.value)
  | .jp d k =>
    let b := (fvS J d.value).toList.filter fun x => !(d.params.toList.any (·.fvarId == x))
    fvS (fun j => if j == d.fvarId then b else J j) k
  | .cases cs => insL {} (cs.discr :: cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => (fvS J a.getCode).toList)
  | c => insL {} (RC.fvD J c)
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

/-- **`fvS` has the members of `fv`.** -/
theorem mem_fvS {x : FVarId} (c : Code .impure) : ∀ {J J' : FVarId → List FVarId}, (∀ j y, y ∈ J j ↔ y ∈ J' j) → (x ∈ fvS J c ↔ x ∈ fv J' c) := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c x with
  | ind n ih =>
  subst hn
  intro J J' h
  cases c with
  | «let» d k =>
    rw [fvS, fv, mem_insL, Std.HashSet.mem_erase, ih _ (by simp <;> omega) k rfl h, List.mem_append, List.mem_filter]
    simp only [beq_eq_false_iff_ne, bne_iff_ne]
    grind
  | jp d k =>
    rw [fvS, fv]
    refine ih _ (by simp <;> omega) k rfl fun j y => ?_
    split
    · rw [List.mem_filter, List.mem_filter, Std.HashSet.mem_toList, ih _ (by have := sizeOf_value d; simp; omega) d.value rfl h]
    · exact h j y
  | cases cs =>
    rw [fvS, fv, mem_insL]
    simp only [List.mem_cons, List.mem_flatMap, Std.HashSet.not_mem_empty, or_false]
    refine or_congr Iff.rfl (exists_congr fun a => and_congr Iff.rfl ?_)
    rw [Std.HashSet.mem_toList]
    exact ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl h
  | _ => rw [fvS, mem_insL, RC.mem_fvD _ h] <;> simp

/-! ## The notes of a run of `let`s -/

/-- What the pass needs to know at `let y := v; k`: whether `y` is live in `k`, and which variables of `v` are not. -/
abbrev Note := Bool × List FVarId

/-- The notes of the run of `let`s at the start of the code, and its free variables. -/
def annS (J : FVarId → List FVarId) : Code .impure → List Note × Std.HashSet FVarId
  | .let d k => match annS J k with
    | (A, S) =>
      let l := letVars d.value
      let q : Note := (S.contains d.fvarId, l.filter fun x => !S.contains x)
      (q :: A, insL (S.erase d.fvarId) l)
  | c => ([], fvS J c)

theorem annS_snd (J : FVarId → List FVarId) (c : Code .impure) : (annS J c).2 = fvS J c := by
  fun_induction annS J c with
  | case1 d k A S h l q ih => rw [h] at ih; rw [fvS, ← ih]
  | case2 => rfl

theorem annS_let (J : FVarId → List FVarId) (d : LetDecl .impure) (k : Code .impure) :
    (annS J (.let d k)).1 = ((fvS J k).contains d.fvarId, (letVars d.value).filter fun x => !(fvS J k).contains x) :: (annS J k).1 := by
  rw [annS, ← annS_snd]

/-- The set and the list of `live` have the same members. -/
theorem contains_fvS (C : RC.Ctx) (c : Code .impure) (x : FVarId) : (fvS C.jpFV c).contains x = (live C c).contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem]
  exact mem_fvS c fun _ _ => Iff.rfl

/-! ## The removal of the variables that die -/

/-- The first `n` elements of `l` with `p`, in the opposite order, and the list without them. -/
def cut (p : FVarId → Bool) : Nat → List FVarId → List FVarId → List FVarId × List FVarId
  | 0, l, acc => (acc, l)
  | _ + 1, [], acc => (acc, [])
  | n + 1, x :: l, acc => if p x then cut p n l (x :: acc) else
      let r := cut p (n + 1) l acc
      (r.1, x :: r.2)

theorem cut_eq (p : FVarId → Bool) : ∀ (n : Nat) (l acc : List FVarId), l.countP p = n →
    cut p n l acc = ((l.filter p).reverse ++ acc, l.filter fun x => !p x)
  | 0, l, acc, h => by
    have h : ∀ x ∈ l, ¬ p x = true := by simpa [List.countP_eq_zero] using h
    rw [cut, List.filter_eq_nil_iff.2 h, List.filter_eq_self.2 (by simpa using h)]; rfl
  | n + 1, [], acc, h => by simp at h
  | n + 1, x :: l, acc, h => by
    rw [cut]
    split
    · next hx => rw [cut_eq p n l _ (by simpa [List.countP_cons, hx] using h)]; simp [hx]
    · next hx => rw [cut_eq p (n + 1) l _ (by simpa [List.countP_cons, hx] using h)]; simp [hx]

/-- A list without repetitions inside another one is found that many times. -/
theorem countP_contains {l o : List FVarId} (hl : l.Nodup) (ho : o.Nodup) (h : ∀ x ∈ o, x ∈ l) : l.countP (o.contains ·) = o.length := by
  rw [List.countP_eq_length_filter]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hl.filter _) ho).2 fun x => ?_)
  rw [List.mem_filter, List.contains_iff_mem]
  exact ⟨fun h => h.2, fun hx => ⟨h x hx, hx⟩⟩

/-- The set without the elements of a list. -/
def delL (S : Std.HashSet FVarId) (l : List FVarId) : Std.HashSet FVarId := l.foldl (fun S x => S.erase x) S

theorem mem_delL {x : FVarId} : ∀ {l : List FVarId} {S : Std.HashSet FVarId}, x ∈ delL S l ↔ x ∈ S ∧ x ∉ l
  | [], S => by simp [delL]
  | a :: l, S => by
    show x ∈ delL (S.erase a) l ↔ _
    rw [mem_delL, Std.HashSet.mem_erase, List.mem_cons, beq_eq_false_iff_ne]
    grind

/-! ## The pass -/

/-- The start of the pass `go` at a code `c` with the owned variables `Δ`. It needs that these are live in `c` and different. -/
def startF (C : CtxB) (Δ : List FVarId) (c : Code .impure) (go : List FVarId → Std.HashSet FVarId → List Note → Code .impure) : Code .impure :=
  match annS C.jpFV c with
  | (A, S) => if (Δ.all fun x => S.contains x) && decide (Δ.Nodup) then go Δ.reverse (insL {} Δ) A else rcCodeBF C Δ c

/-- `rcCodeB` for the owned variables `Δr` (the last one first), their set `D` and the notes `A` of the code. -/
def goF (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (A : List Note) : Code .impure → Code .impure
  | .let d k => match A with
    | [] => rcCodeBF C Δr.reverse (.let d k)
    | (ly, gone) :: A =>
      let y := d.fvarId
      if D.contains y then rcCodeBF C Δr.reverse (.let d k) else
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
      incs pre (.let d (post (goF C' Δ' D' A k)))
  | .jp d k =>
    let Δ := Δr.reverse
    let lb := fvS C.jpFV d.value
    let own := Δ.filter fun x => lb.contains x && !(d.params.toList.any (·.fvarId == x))
    let ps := objParams C.toCtx d.params
    let C' : CtxB := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
    let body := decs (ps.filter fun x => !(lb.contains x))
      (startF C (own ++ ps.filter fun x => lb.contains x) d.value fun Δ D A => goF C Δ D A d.value)
    .jp (funWith d body) (startF C' Δ k fun Δ D A => goF C' Δ D A k)
  | .cases cs =>
    let Δ := Δr.reverse
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let la := fvS C.jpFV a.getCode
      altWith a (decs (Δ.filter fun x => !(la.contains x))
        (startF C (Δ.filter fun x => la.contains x) a.getCode fun Δ D A => goF C Δ D A a.getCode))))
  | c => rcCodeBF C Δr.reverse c
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self, filterMap_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- What the pass knows about its state. -/
structure Good (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (A : List Note) (c : Code .impure) : Prop where
  notes : A = (annS C.jpFV c).1
  set : ∀ x, x ∈ D ↔ x ∈ Δr
  live : ∀ x ∈ Δr, x ∈ fvS C.jpFV c
  nodup : Δr.Nodup

theorem startF_eq (C : CtxB) (Δ : List FVarId) (c : Code .impure) (go : List FVarId → Std.HashSet FVarId → List Note → Code .impure)
    (h : ∀ Δr D A, Good C Δr D A c → go Δr D A = rcCodeB C Δr.reverse c) : startF C Δ c go = rcCodeB C Δ c := by
  unfold startF
  split
  next A S hA =>
  have h1 := annS_snd C.jpFV c
  rw [hA] at h1
  split
  · next hc =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    rw [h _ _ _ ⟨by rw [hA], fun x => by simp [mem_insL], fun x hx => by rw [← h1]; exact hc.1 x (by simpa using hx), by simpa using hc.2⟩,
      List.reverse_reverse]
  · exact rcCodeBF_eq _ _ _

theorem mem_consumed {C : RC.Ctx} {v : LetValue .impure} {x : FVarId} (h : x ∈ consumed C v) : x ∈ letVars v := by
  have key : ∀ (fl : List Bool) (as : Array (Arg .impure)), x ∈ ownedArgs C fl as → x ∈ argsVars as := by
    intro fl as h
    simp only [ownedArgs, List.mem_filterMap, Prod.exists] at h
    obtain ⟨a, i, h1, h2⟩ := h
    have h1 := (List.mem_zipIdx h1).2.2
    split at h2
    · split at h2
      · cases h2
        exact List.mem_flatMap.2 ⟨.fvar x, by rw [h1]; exact List.getElem_mem _, by simp [RC.argVars]⟩
      · cases h2
    · cases h2
  unfold consumed at h
  split at h
  · exact key _ _ h
  · exact key _ _ h
  · rw [letVars]
    rcases List.mem_append.1 h with h | h
    · split at h
      · exact List.mem_cons.2 (.inl (List.mem_singleton.1 h))
      · cases h
    · exact List.mem_cons_of_mem _ (key _ _ h)
  · split at h
    · exact key _ _ h
    · cases h
  · cases h

/-- **The pass is `rcCodeB`.** -/
theorem goF_eq (c : Code .impure) : ∀ (C : CtxB) (Δr : List FVarId) (D : Std.HashSet FVarId) (A : List Note), Good C Δr D A c →
    goF C Δr D A c = rcCodeB C Δr.reverse c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro C Δr D A h
  have st : ∀ (c' : Code .impure), sizeOf c' < sizeOf c → ∀ (C : CtxB) (Δ : List FVarId),
      (startF C Δ c' fun Δ D A => goF C Δ D A c') = rcCodeB C Δ c' :=
    fun c' hc C Δ => startF_eq C Δ c' _ fun Δr D A h => ih _ hc c' rfl C Δr D A h
  cases c with
  | «let» d k =>
    obtain ⟨hA, hD, hL, hN⟩ := h
    rw [annS_let] at hA
    subst hA
    rw [goF]
    dsimp only
    by_cases hy : D.contains d.fvarId = true
    · rw [ite_eq_left hy]; exact rcCodeBF_eq _ _ _
    rw [ite_eq_right hy, rcCodeB]
    dsimp only
    -- the variables that die at the `let` are among its operands
    have hc : ∀ x, D.contains x = Δr.contains x := fun x => by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem, hD]
    have hdie : ∀ x ∈ Δr, x ∉ fvS C.jpFV k → x ∈ letVars d.value := by
      intro x hx hk
      have h1 := hL x hx
      rw [fvS, mem_insL, Std.HashSet.mem_erase] at h1
      exact h1.resolve_right fun h => hk h.2
    have hown : ∀ x ∈ Δr, (((letVars d.value).filter fun x => !(fvS C.jpFV k).contains x).eraseDups.filter fun x => D.contains x).contains x =
        !(live C.toCtx k).contains x := by
      intro x hx
      rw [← contains_fvS, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_eraseDups, List.mem_filter, hc]
      simp only [Bool.not_eq_true', List.contains_iff_mem]
      refine ⟨fun h => h.1.2, fun h => ⟨⟨hdie x hx fun hk => ?_, h⟩, hx⟩⟩
      rw [Std.HashSet.contains_iff_mem.2 hk] at h; cases h
    have hsub : ∀ x ∈ (((letVars d.value).filter fun x => !(fvS C.jpFV k).contains x).eraseDups.filter fun x => D.contains x), x ∈ Δr := by
      intro x hx
      have := (List.mem_filter.1 hx).2
      rwa [hc, List.contains_iff_mem] at this
    have hcut := cut_eq _ _ Δr List.nil (countP_contains hN ((List.nodup_eraseDups).filter _) hsub)
    set own := ((letVars d.value).filter fun x => !(fvS C.jpFV k).contains x).eraseDups.filter fun x => D.contains x
    clear_value own
    have h1 : (Δr.filter (own.contains ·)).reverse = Δr.reverse.filter fun x => !(live C.toCtx k).contains x := by
      rw [← List.filter_reverse]
      exact List.filter_congr fun x hx => hown x (List.mem_reverse.1 hx)
    have h2 : (Δr.filter fun x => !own.contains x).reverse = Δr.reverse.filter fun x => (live C.toCtx k).contains x := by
      rw [← List.filter_reverse]
      exact List.filter_congr fun x hx => by rw [hown x (List.mem_reverse.1 hx), Bool.not_not]
    have hpre : ((consumed C.toCtx d.value).eraseDups.filterMap fun x =>
        if D.contains x then some (x, count (consumed C.toCtx d.value) x +
          (if !((letVars d.value).filter fun x => !(fvS C.jpFV k).contains x).contains x || (borUses C d.value).contains x then 1 else 0) - 1)
        else if C.bor.contains x then some (x, count (consumed C.toCtx d.value) x) else none) =
      ((consumed C.toCtx d.value).eraseDups.filterMap fun x =>
        if Δr.reverse.contains x then some (x, count (consumed C.toCtx d.value) x +
          (if (live C.toCtx k).contains x || (borUses C d.value).contains x then 1 else 0) - 1)
        else if C.bor.contains x then some (x, count (consumed C.toCtx d.value) x) else none) := by
      refine filterMap_congr_mem fun x hx => ?_
      have hv := mem_consumed (List.mem_eraseDups.1 hx)
      have h3 : (!((letVars d.value).filter fun x => !(fvS C.jpFV k).contains x).contains x) = (live C.toCtx k).contains x := by
        rw [← contains_fvS, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_filter]
        simp [hv]
      have h4 : Δr.reverse.contains x = D.contains x := by rw [hc, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_reverse]
      rw [h3, h4]
    have hrec : ∀ (b o : Bool), (o = true → (fvS C.jpFV k).contains d.fvarId = true) →
        goF (if b then { C with bor := d.fvarId :: C.bor } else C)
          (if o then d.fvarId :: Δr.filter (fun x => !own.contains x) else Δr.filter fun x => !own.contains x)
          (if o then (delL D own).insert d.fvarId else delL D own) (annS C.jpFV k).1 k =
        rcCodeB (if b then { C with bor := d.fvarId :: C.bor } else C)
          (Δr.reverse.filter (fun x => (live C.toCtx k).contains x) ++ if o then [d.fvarId] else []) k := by
      intro b o ho
      have hj : (if b then { C with bor := d.fvarId :: C.bor } else C).toCtx.jpFV = C.toCtx.jpFV := by split <;> rfl
      rw [ih _ (by simp <;> omega) k rfl _ _ _ _ ⟨by rw [hj], ?_, ?_, ?_⟩]
      · congr 1
        rw [← h2]
        cases o <;> simp
      · intro x
        have h3 : x ∈ delL D own ↔ x ∈ Δr.filter fun x => !own.contains x := by
          rw [mem_delL, hD, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
        cases o
        · exact h3
        · simp only [ite_true, Std.HashSet.mem_insert, h3, List.mem_cons, beq_iff_eq]
          exact or_congr eq_comm Iff.rfl
      · intro x hx
        rw [hj]
        have h3 : ∀ x ∈ Δr.filter (fun x => !own.contains x), x ∈ fvS C.jpFV k := by
          intro x hx
          rw [← List.mem_reverse, h2, List.mem_filter, ← contains_fvS, Std.HashSet.contains_iff_mem] at hx
          exact hx.2
        cases o
        · exact h3 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Std.HashSet.contains_iff_mem.1 (ho rfl)
          · exact h3 x hx
      · cases o
        · exact hN.filter _
        · refine List.nodup_cons.2 ⟨fun hx => hy ?_, hN.filter _⟩
          rw [hc, List.contains_iff_mem]; exact (List.mem_filter.1 hx).1
    have hdead : ((Δr.filter (own.contains ·)).reverse ++ List.nil).filter
          (fun x => !((consumed C.toCtx d.value).eraseDups.contains x) || (borUses C d.value).contains x) =
        Δr.reverse.filter fun x => !(live C.toCtx k).contains x &&
          (!((consumed C.toCtx d.value).eraseDups.contains x) || (borUses C d.value).contains x) := by
      rw [List.append_nil, h1, List.filter_filter]
      exact List.filter_congr fun x _ => Bool.and_comm _ _
    rw [hpre, hcut]
    dsimp only
    rw [hdead, hrec _ _ (by intro h; simp only [Bool.and_eq_true] at h; exact h.1.2), contains_fvS]
    rfl
  | jp d k =>
    rw [goF, rcCodeB]
    have hb : ∀ x, ((live C.toCtx d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains x =
        ((live C.toCtx d.value).contains x && !(d.params.toList.any (·.fvarId == x))) := by
      intro x
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    simp only [hb, contains_fvS]
    rw [st d.value (by have := sizeOf_value d; simp; omega), st k (by simp <;> omega)]
  | cases cs =>
    rw [goF, rcCodeB]
    dsimp only
    congr 2
    refine Array.map_congr_left fun a _ => ?_
    simp only [contains_fvS]
    rw [st a.1.getCode (by have := sizeOf_alt a.2; simp; omega)]
  | _ => rw [goF, rcCodeBF_eq] <;> simp

theorem startF_goF (C : CtxB) (Δ : List FVarId) (c : Code .impure) :
    (startF C Δ c fun Δ D A => goF C Δ D A c) = rcCodeB C Δ c :=
  startF_eq C Δ c _ fun _ _ _ h => goF_eq c _ _ _ _ h

/-! ## Declarations and programs -/

/-- The flag of a parameter from the flags of its function. -/
def ownedF (fl : Option (List Bool)) (i : Nat) : Bool :=
  match fl with
  | some fl => fl.getD i true
  | none => true

/-- `rcDeclB` for the flags `F` of the calls and the flags `G` of the signature. -/
def rcDeclBQ (F G : Name → Option (List Bool)) (d : Decl .impure) (init projB : Bool) : Decl .impure :=
  match d.value with
  | .code b =>
    let H := insL {} ((d.params.toList.filterMap fun p => match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none) ++ RC.objVarsCode b)
    let g := G d.name
    let C : CtxB := {
      isObj := fun x => H.contains x
      params := F
      init
      bor := d.params.toList.zipIdx.filterMap fun (p, i) => if H.contains p.fvarId && !ownedF g i then some p.fvarId else none
      projB }
    let ps := (objParams C.toCtx d.params).filter fun x => !C.bor.contains x
    let lb := fvS C.jpFV b
    { d with value := .code (decs (ps.filter fun x => !(lb.contains x))
        (startF C (ps.filter fun x => lb.contains x) b fun Δ D A => goF C Δ D A b)) }
  | .extern _ => d

theorem insL_contains (l : List FVarId) : (fun x => (insL {} l).contains x) = fun x => l.contains x := by
  funext x
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem, mem_insL]
  simp

theorem rcDeclBQ_eq (P : IProg) (S : Sig) (d : Decl .impure) (init projB : Bool) :
    rcDeclBQ (paramFlagsB P S) S.flags d init projB = rcDeclB P S d init projB := by
  unfold rcDeclBQ rcDeclB
  split
  · rename_i b hb
    simp only [startF_goF, contains_fvS]
    simp only [insL_contains, congrFun (insL_contains _)]
    simp only [declCtxB, RC.declCtx, hb]
    rfl
  · rename_i h; simp only [h]

/-- `rcProgB` with the signature in a table. -/
def rcProgBQ (P : IProg) (S : Sig) (init : Bool := false) (projB : Bool := true) : IProg :=
  let T := assocTab S
  let F := fun f => match P.decl? f with
    | some d => let g := T[f]?; some (d.params.toList.zipIdx.map fun (p, i) => isObjParam p && ownedF g i)
    | none => none
  { P with decl? := fun f => (P.decl? f).map (rcDeclBQ F (fun f => T[f]?) · init projB) }

theorem flags_lookup (S : Sig) (f : Name) : S.flags f = S.lookup f := find?_map_lookup f S

theorem rcProgBQ_eq (P : IProg) (S : Sig) (init projB : Bool) : rcProgBQ P S init projB = rcProgB P S init projB := by
  unfold rcProgBQ rcProgB
  simp only [assocTab_get, ← flags_lookup]
  congr 1
  funext f
  congr 1
  funext d
  exact rcDeclBQ_eq P S d init projB

/-! ## No tail call of the function itself -/

/-- The removal of the counts keeps a tail call. -/
theorem tail_erase (f : Name) (c : Code .impure) (h : hasSelfTail f c = true) : hasSelfTail f (RC.eraseRC c) = true := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  cases c with
  | «let» d k =>
    have hk := ih (sizeOf k) (by simp <;> omega) k
    rw [RC.eraseRC, hasSelfTail.eq_def]
    rw [hasSelfTail.eq_def] at h
    dsimp only at h ⊢
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · refine .inl ?_
      split at h
      · rename_i hv
        rw [hv, RC.eraseRC]
        · exact h
        all_goals simp
      · cases h
    · exact .inr (hk h rfl)
  | jp d k =>
    rw [hasSelfTail, Bool.or_eq_true] at h
    rw [RC.eraseRC, hasSelfTail, Bool.or_eq_true, show (funWith d (RC.eraseRC d.value)).value = RC.eraseRC d.value from by cases d; rfl]
    exact h.imp (fun h => ih (sizeOf d.value) (by have := sizeOf_value d; simp; omega) _ h rfl) fun h => ih _ (by simp <;> omega) _ h rfl
  | cases cs =>
    rw [hasSelfTail, Array.any_eq_true'] at h
    obtain ⟨⟨a, ha⟩, -, h⟩ := h
    rw [RC.eraseRC, hasSelfTail, Array.any_eq_true']
    have hm : altWith a (RC.eraseRC a.getCode) ∈ (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => altWith a (RC.eraseRC a.getCode))).alts := by
      rw [show ∀ l, (cs.updateAlts l).alts = l from fun l => by cases cs; rfl]
      exact Array.mem_map.2 ⟨⟨a, ha⟩, Array.mem_attach _ _, rfl⟩
    refine ⟨⟨_, hm⟩, Array.mem_attach _ _, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    have h2 := ih _ (by have := sizeOf_alt ha; simp; omega) _ h.2 rfl
    cases a <;> first | exact ⟨h.1, h2⟩ | (cases h.1)
  | uset x i y k _ => rw [hasSelfTail] at h; rw [RC.eraseRC, hasSelfTail]; exact ih _ (by simp <;> omega) _ h rfl
  | sset x i o y t k _ => rw [hasSelfTail] at h; rw [RC.eraseRC, hasSelfTail]; exact ih _ (by simp <;> omega) _ h rfl
  | _ => rw [hasSelfTail] at h <;> first | (cases h; done) | simp

/-- **If the code without the counts has no tail call of `f`, the counted code has none**, so the pass need not run. -/
theorem altTail_noTail {f : Name} {c : Code .impure} (h : hasSelfTail f (RC.eraseRC c) = false) (C : RC.Ctx) (Δ : List FVarId) :
    hasSelfTail f (PureVeir.Proof.altTail C Δ c) = false := by
  rw [← Bool.not_eq_true] at h ⊢
  refine fun h1 => h ?_
  have := tail_erase f _ h1
  rwa [PureVeir.Proof.altTail, PureVeir.Proof.RCPass.eraseRC_decs, PureVeir.Proof.RCPass.eraseRC_rcCode] at this

end Middle.Inline.Hyd.Fast
