import Middle.Inline.Hyd.Fast.Live

/-!
# The borrow inference with tables

`inferBorrow` of pure-veir repeats a round over all functions until no flag changes. The flags are in a list, and each round walks through each body
again. In a chain of calls a round moves an owned parameter by one call, so the time is quadratic with a large factor.

* `reach_csimp`: the reached functions with a set.
* `Info`: what a round needs of a body, computed once. `stepG_eq`: the step of a round for one function, from this.
* `inferT`: the inference with a table of the flags. It keeps the set of the functions for which a step can change something, and visits only these.
  `inferT_get`: its flags are those of `inferBorrow`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB
open PureVeir.Compiler.RC (argsVars)

namespace Middle.Inline.Hyd.Fast

/-! ## The reached functions -/

/-- `reach.go` with a set of the names in `acc`. -/
def reachGF (P : IProg) : Nat → List Name → List Name → Std.HashSet Name → List Name
  | 0, _, acc, _ => acc.reverse
  | _ + 1, [], acc, _ => acc.reverse
  | n + 1, f :: todo, acc, s =>
    if s.contains f then reachGF P n todo acc s
    else match bodyOf P f with
      | some (_, b) => reachGF P n (todo ++ callees b) (f :: acc) (s.insert f)
      | none => reachGF P n todo acc s

theorem reachGF_eq (P : IProg) : ∀ (n : Nat) (l acc : List Name) (s : Std.HashSet Name),
    (∀ x, s.contains x = acc.contains x) → reachGF P n l acc s = reach.go P n l acc
  | 0, _, _, _, _ => by rw [reachGF, reach.go]
  | _ + 1, [], _, _, _ => by rw [reachGF, reach.go]; simp
  | n + 1, f :: l, acc, s, h => by
    rw [reachGF, reach.go, h]
    split
    · exact reachGF_eq P n l acc s h
    · cases bodyOf P f with
      | none => exact reachGF_eq P n l acc s h
      | some q =>
        exact reachGF_eq P n _ (f :: acc) (s.insert f) fun x => by
          rw [Std.HashSet.contains_insert, h, List.contains_cons, Bool.beq_comm]

def reachRF (P : IProg) (roots : List Name) : List Name := reachGF P maxNames roots List.nil {}

@[csimp] theorem reach_csimp : @reach = @reachRF := by
  funext P roots
  exact (reachGF_eq P _ _ _ _ (by simp)).symm

/-! ## The uses of a body -/

/-- What a part of a body consumes: these variables, or the arguments of a call. -/
inductive Use
  | vars (l : List FVarId)
  | call (g : Name) (as : Array (Arg .impure))

/-- The variables of a use, under the flags `F`. -/
def Use.vs (F : Name → Option (List Bool)) : Use → List FVarId
  | .vars l => l
  | .call g as => match F g with
    | some fl => flaggedVars fl as
    | none => List.nil

/-- The use of the value of a `let`. -/
def useL : LetValue .impure → Use
  | .fap g as _ => .call g as
  | v => .vars (ownUsesLet (fun _ => none) v)

theorem useL_eq (F : Name → Option (List Bool)) (v : LetValue .impure) : (useL v).vs F = ownUsesLet F v := by
  cases v <;> rfl

/-- The uses of a code other than the returns (`ownUses'`); `rj`: the join points in scope that only return their argument. -/
def uses (rj : List FVarId) : Code .impure → List Use
  | .let d k => useL d.value :: uses rj k
  | .jp d k => uses rj d.value ++ uses (if isRetJp rj d then d.fvarId :: rj else rj) k
  | .jmp j args => List.cons (.vars (if rj.contains j then List.nil else argsVars args)) List.nil
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => uses rj a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => uses rj k
  | _ => List.nil
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

theorem uses_eq (F : Name → Option (List Bool)) (rj : List FVarId) (c : Code .impure) :
    (uses rj c).flatMap (Use.vs F) = ownUses' F rj c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c rj with
  | ind n ih =>
  subst hn
  cases c with
  | «let» d k => rw [uses, ownUses', List.flatMap_cons, useL_eq, ih (sizeOf k) (by simp_wf) _ k rfl]
  | jp d k =>
    have := sizeOf_value d
    rw [uses, ownUses', List.flatMap_append, ih (sizeOf k) (by simp_wf) _ k rfl, ih (sizeOf d.value) (by simp_wf; omega) _ _ rfl]
  | jmp j args => rw [uses, ownUses']; simp [Use.vs]
  | cases cs =>
    rw [uses, ownUses', List.flatMap_assoc]
    congr 1
    funext ⟨a, ha⟩
    have := sizeOf_alt ha
    exact ih (sizeOf a.getCode) (by simp_wf; omega) _ _ rfl
  | uset _ _ _ k _ => rw [uses, ownUses']; exact ih (sizeOf k) (by simp_wf) _ k rfl
  | sset _ _ _ _ _ k _ => rw [uses, ownUses']; exact ih (sizeOf k) (by simp_wf) _ k rfl
  | inc _ _ _ _ k _ => rw [uses, ownUses']; exact ih (sizeOf k) (by simp_wf) _ k rfl
  | dec _ _ _ _ _ k _ => rw [uses, ownUses']; exact ih (sizeOf k) (by simp_wf) _ k rfl
  | _ => rw [uses, ownUses'] <;> simp

/-! ## One step, on the flags as a function -/

/-- The flags of each function. -/
abbrev Flags := Name → Option (List Bool)

/-- The flags `fl` for `f`. -/
def upd (G : Flags) (f : Name) (fl : List Bool) : Flags := fun g => if f == g then some fl else G g

theorem flags_set (S : Sig) (f : Name) (fl : List Bool) : (S.set f fl).flags = upd S.flags f fl := by
  funext g
  simp only [flags_lookup, Sig.set, upd, List.lookup_cons]
  by_cases h : f = g
  · subst h; simp
  · have h1 : (g == f) = false := beq_eq_false_iff_ne.2 (Ne.symm h)
    have h2 : (f == g) = false := beq_eq_false_iff_ne.2 h
    rw [h1, h2]
    simp only [Bool.false_eq_true, ite_false]
    induction S with
    | nil => rfl
    | cons a S ih =>
      obtain ⟨a, l⟩ := a
      by_cases ha : a = f
      · subst ha; simpa [List.filter_cons, List.lookup_cons, h1] using ih
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, ha, not_false_eq_true, ite_true, List.lookup_cons, ih]

/-- `paramFlagsB` for flags as a function. -/
def parG (P : IProg) (G : Flags) (f : Name) : Option (List Bool) :=
  match P.decl? f with
  | some d => let g := G f; some (d.params.toList.zipIdx.map fun (p, i) => isObjParam p && ownedF g i)
  | none => none

/-- What a round needs of the body of `f`. -/
structure Info where
  f : Name
  ps : List (Param .impure × Nat)
  E : List (FVarId × FVarId)
  /-- `E` and the results of calls that can be a part of an argument -/
  Er : List (FVarId × FVarId)
  us : List Use
  /-- the returned variables -/
  rs : List FVarId
  /-- the tail calls of functions with a body, with the positions of the parameters -/
  ts : List (Name × Array (Arg .impure) × List Nat)

/-- The information on a declaration. `R`: the parameters of which a function can return a part (`parts`). -/
def infoD (P : IProg) (R : Flags) (f : Name) (d : Decl .impure) (b : Code .impure) : Info where
  f
  ps := d.params.toList.zipIdx
  E := projs b
  Er := projs b ++ resEdges R b
  us := uses List.nil b
  rs := rets List.nil b
  ts := (tailCalls List.nil b).filterMap fun (g, ys) => (bodyOf P g).map fun q => (g, ys, q.1.params.toList.zipIdx.map (·.2))

/-- The flags that the body gives to its own function; `F`: the flags of the calls, `g`: those of the function. -/
def ownI (I : Info) (F : Flags) (g : Option (List Bool)) : List Bool :=
  let own := closeBack I.Er (I.Er.length + 1) (I.us.flatMap (Use.vs F)) ++ I.rs
  I.ps.map fun (p, i) => ownedF g i || own.contains p.fvarId

/-- The borrowed variables for the flags `g` of the function. -/
def borI (projB : Bool) (I : Info) (g : Option (List Bool)) : List FVarId :=
  let ps := I.ps.filterMap fun (p, i) => if isObjParam p && !ownedF g i then some p.fvarId else none
  if projB then closeFwd I.E (I.E.length + 1) ps else ps

/-- The flags that a tail call gives to the function that it calls. -/
def tailI (bor : List FVarId) (g : Option (List Bool)) (ys : Array (Arg .impure)) (ps : List Nat) : List Bool :=
  ps.map fun i => ownedF g i || match ys[i]? with
    | some (.fvar y) => !bor.contains y
    | _ => false

/-- The step of a round for one function. -/
def stepG (projB : Bool) (P : IProg) (I : Info) (G : Flags) : Flags :=
  let fl := ownI I (parG P G) (G I.f)
  let bor := borI projB I (some fl)
  I.ts.foldl (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) (upd G I.f fl)

/-- The functions that a round visits. -/
def infoOf (P : IProg) (R : Flags) (keep : Name → Bool) (f : Name) : Option Info :=
  if keep f then none else (bodyOf P f).map fun q => infoD P R f q.1 q.2

theorem infoOf_f {P : IProg} {R : Flags} {keep : Name → Bool} {f : Name} {I : Info} (h : infoOf P R keep f = some I) : I.f = f := by
  unfold infoOf at h
  split at h
  · cases h
  · cases hb : bodyOf P f with
    | none => rw [hb] at h; cases h
    | some q => rw [hb] at h; cases h; rfl

theorem borVars_borI (projB : Bool) (P : IProg) (R : Flags) (S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) :
    borVars projB S f d b = borI projB (infoD P R f d b) (S.flags f) := rfl

theorem ownRound_ownI (P : IProg) (R S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) :
    ownRound P R S f d b = ownI (infoD P R.flags f d b) (parG P S.flags) (S.flags f) := by
  have h : paramFlagsB P S = parG P S.flags := by funext g; unfold paramFlagsB parG; cases P.decl? g <;> rfl
  simp only [ownI, infoD, uses_eq, ownRound, h]
  rfl

theorem tailFold (P : IProg) (bor : List FVarId) : ∀ (l : List (Name × Array (Arg .impure))) (S : Sig),
    (l.foldl (fun S (g, ys) =>
      match bodyOf P g with
      | some (dg, _) =>
        let fl := dg.params.toList.zipIdx.map fun (_, i) =>
          S.owned g i || match ys[i]? with
            | some (.fvar y) => !bor.contains y
            | _ => false
        S.set g fl
      | none => S) S).flags =
    (l.filterMap fun (g, ys) => (bodyOf P g).map fun q => (g, ys, q.1.params.toList.zipIdx.map (·.2))).foldl
      (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) S.flags
  | [], _ => rfl
  | (g, ys) :: l, S => by
    rw [List.foldl_cons, tailFold P bor l, List.filterMap_cons]
    cases hb : bodyOf P g with
    | none => simp only [hb, Option.map_none]
    | some q =>
      obtain ⟨dg, b⟩ := q
      simp only [hb, Option.map_some, List.foldl_cons, flags_set, tailI, List.map_map]
      rfl

/-- **The step for one function** in a round of `inferBorrow`. -/
theorem stepG_eq (projB : Bool) (P : IProg) (R S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) :
    (tailRound projB P (S.set f (ownRound P R S f d b)) f d b).flags = stepG projB P (infoD P R.flags f d b) S.flags := by
  have h : (S.set f (ownRound P R S f d b)).flags f = some (ownRound P R S f d b) := by rw [flags_set]; simp [upd]
  unfold tailRound
  rw [borVars_borI projB P R.flags, h]
  refine (tailFold P _ _ _).trans ?_
  rw [flags_set, ownRound_ownI]
  rfl

/-- A round, on the flags as a function. -/
theorem round_flags (projB : Bool) (P : IProg) (R : Sig) (keep : List Name) : ∀ (fs : List Name) (S : Sig),
    (round projB P R fs keep S).flags = (fs.filterMap (infoOf P R.flags fun f => keep.contains f)).foldl (fun G I => stepG projB P I G) S.flags
  | [], _ => rfl
  | f :: fs, S => by
    have h := round_flags projB P R keep fs
    unfold round at h ⊢
    rw [List.foldl_cons, h, List.filterMap_cons]
    unfold infoOf
    by_cases hk : keep.contains f = true
    · simp only [hk, ite_true]
    · simp only [hk]
      cases hb : bodyOf P f with
      | none => rfl
      | some q =>
        obtain ⟨d, b⟩ := q
        simp only [Option.map_some, List.foldl_cons, stepG_eq, Bool.false_eq_true, ite_false]

/-! ## A step reads and writes the flags of the names of the body -/

/-- The function of a call. -/
def Use.fn? : Use → Option Name
  | .vars _ => none
  | .call g _ => some g

/-- The functions whose flags a step writes. -/
def Info.writes (I : Info) : List Name := I.f :: I.ts.map (·.1)

/-- The functions whose flags a step reads or writes. -/
def Info.names (I : Info) : List Name := I.writes ++ I.us.filterMap Use.fn?

theorem ownI_congr {P : IProg} {I : Info} {G G' : Flags} (h : ∀ g ∈ I.names, G g = G' g) :
    ownI I (parG P G) (G I.f) = ownI I (parG P G') (G' I.f) := by
  have hf : G I.f = G' I.f := h _ (by simp [Info.names, Info.writes])
  have hu : I.us.flatMap (Use.vs (parG P G)) = I.us.flatMap (Use.vs (parG P G')) := by
    refine List.flatMap_congr fun u hu => ?_
    cases u with
    | vars l => rfl
    | call g as =>
      have : G g = G' g := h _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hu, rfl⟩))
      simp only [Use.vs, parG, this]
  unfold ownI
  rw [hf, hu]

theorem tailG_congr (bor : List FVarId) (N : List Name) : ∀ (l : List (Name × Array (Arg .impure) × List Nat)) (G G' : Flags),
    (∀ t ∈ l, t.1 ∈ N) → (∀ g ∈ N, G g = G' g) → ∀ g ∈ N,
      l.foldl (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) G g = l.foldl (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) G' g
  | [], _, _, _, h => h
  | t :: l, G, G', hl, h => by
    refine tailG_congr bor N l _ _ (fun s hs => hl s (List.mem_cons_of_mem _ hs)) fun g hg => ?_
    simp only [upd, h g hg, h t.1 (hl t List.mem_cons_self)]

theorem tailG_other (bor : List FVarId) : ∀ (l : List (Name × Array (Arg .impure) × List Nat)) (G : Flags) (g : Name),
    g ∉ l.map (·.1) → l.foldl (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) G g = G g
  | [], _, _, _ => rfl
  | t :: l, G, g, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, tailG_other bor l _ g h.2, upd, beq_eq_false_iff_ne.2 (Ne.symm h.1)]
    rfl

theorem stepG_congr {projB : Bool} {P : IProg} {I : Info} {G G' : Flags} (h : ∀ g ∈ I.names, G g = G' g) :
    ∀ g ∈ I.names, stepG projB P I G g = stepG projB P I G' g := by
  unfold stepG
  rw [ownI_congr h]
  refine tailG_congr _ _ _ _ _ (fun t ht => ?_) fun g hg => ?_
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
  · unfold upd; rw [h g hg]

theorem stepG_other {projB : Bool} {P : IProg} {I : Info} {G : Flags} {g : Name} (h : g ∉ I.writes) : stepG projB P I G g = G g := by
  rw [Info.writes, List.mem_cons, not_or] at h
  unfold stepG
  rw [tailG_other _ _ _ _ h.2, upd, beq_eq_false_iff_ne.2 (Ne.symm h.1)]
  rfl

/-- A step that changes nothing changes nothing for other flags that agree on the names of the body. -/
theorem noop_congr {projB : Bool} {P : IProg} {I : Info} {G G' : Flags} (h : ∀ g ∈ I.names, G g = G' g) (hn : stepG projB P I G = G) :
    stepG projB P I G' = G' := by
  funext g
  by_cases hg : g ∈ I.names
  · rw [← stepG_congr h g hg, hn, h g hg]
  · exact stepG_other fun hw => hg (List.mem_append_left _ hw)

/-! ## The inference with a table -/

/-- The flags in a table. -/
abbrev FTab := Std.HashMap Name (List Bool)

/-- The flags of a table. -/
def FTab.flg (T : FTab) : Flags := fun f => T[f]?

theorem get_insert (T : FTab) (f : Name) (fl : List Bool) : FTab.flg (T.insert f fl) = upd T.flg f fl := by
  funext g; simp only [FTab.flg, upd, Std.HashMap.getElem?_insert]

/-- `stepG` on a table. -/
def stepT (projB : Bool) (P : IProg) (I : Info) (T : FTab) : FTab :=
  let fl := ownI I (parG P T.flg) T[I.f]?
  let bor := borI projB I (some fl)
  I.ts.foldl (fun T t => let g := T[t.1]?; T.insert t.1 (tailI bor g t.2.1 t.2.2)) (T.insert I.f fl)

theorem stepT_get (projB : Bool) (P : IProg) (I : Info) (T : FTab) : (stepT projB P I T).flg = stepG projB P I T.flg := by
  have h : ∀ (bor : List FVarId) (l : List (Name × Array (Arg .impure) × List Nat)) (T : FTab),
      FTab.flg (l.foldl (fun T t => let g := T[t.1]?; T.insert t.1 (tailI bor g t.2.1 t.2.2)) T) =
        l.foldl (fun G t => upd G t.1 (tailI bor (G t.1) t.2.1 t.2.2)) T.flg := by
    intro bor l
    induction l with
    | nil => intro T; rfl
    | cons t l ih => intro T; rw [List.foldl_cons, List.foldl_cons, ih, get_insert]; rfl
  unfold stepT stepG
  dsimp only
  rw [h, get_insert]
  rfl

/-- For each name the values with it. -/
def groupTab (l : List (Name × Name)) : Std.HashMap Name (List Name) :=
  l.foldl (fun T q => T.insert q.1 (q.2 :: T.getD q.1 List.nil)) {}

theorem mem_groupTab {k v : Name} (l : List (Name × Name)) (h : (k, v) ∈ l) : v ∈ (groupTab l).getD k List.nil := by
  have key : ∀ (l : List (Name × Name)) (T : Std.HashMap Name (List Name)), (k, v) ∈ l ∨ v ∈ T.getD k List.nil →
      v ∈ (l.foldl (fun T q => T.insert q.1 (q.2 :: T.getD q.1 List.nil)) T).getD k List.nil := by
    intro l
    induction l with
    | nil => intro T h; simpa using h
    | cons q l ih =>
      intro T h
      refine ih _ ?_
      rw [Std.HashMap.getD_insert]
      by_cases hq : q.1 = k
      · rcases h with h | h
        · rcases List.mem_cons.1 h with h | h
          · subst h; right; simp
          · exact .inl h
        · right; simp [hq, h]
      · rw [beq_eq_false_iff_ne.2 hq]
        rcases h with h | h
        · rcases List.mem_cons.1 h with h | h
          · subst h; exact absurd rfl hq
          · exact .inl h
        · right; simpa using h
  exact key l {} (.inl h)

/-- The visit of a function. `R`: for a name the functions whose steps read it. The second part of the state has the functions whose step can change
something. -/
def visit (projB : Bool) (P : IProg) (R : Std.HashMap Name (List Name)) : FTab × Std.HashSet Name → Info → FTab × Std.HashSet Name
  | (T, D), I =>
    if D.contains I.f then
      let old := I.writes.map fun g => (g, T[g]?)
      let T := stepT projB P I T
      let ch := old.filter fun q => T[q.1]? != q.2
      match ch with
      | [] => (T, D.erase I.f)
      | ch => (T, ch.foldl (fun D q => (R.getD q.1 List.nil).foldl (fun D x => D.insert x) D) D)
    else (T, D)

/-- The functions outside `D` have steps that change nothing. -/
def Clean (projB : Bool) (P : IProg) (Is : List Info) (G : Flags) (D : Std.HashSet Name) : Prop :=
  ∀ I ∈ Is, I.f ∉ D → stepG projB P I G = G

theorem mem_foldl_insert {x : Name} : ∀ (l : List Name) (D : Std.HashSet Name), x ∈ l.foldl (fun D x => D.insert x) D ↔ x ∈ l ∨ x ∈ D
  | [], D => by simp
  | a :: l, D => by rw [List.foldl_cons, mem_foldl_insert l, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]; grind

theorem mem_wake {R : Std.HashMap Name (List Name)} {x : Name} : ∀ (l : List (Name × Option (List Bool))) (D : Std.HashSet Name),
    x ∈ l.foldl (fun D q => (R.getD q.1 List.nil).foldl (fun D x => D.insert x) D) D ↔ (∃ q ∈ l, x ∈ R.getD q.1 List.nil) ∨ x ∈ D
  | [], D => by simp
  | a :: l, D => by rw [List.foldl_cons, mem_wake l, mem_foldl_insert]; simp only [List.mem_cons, exists_eq_or_imp]; grind

theorem visit_ok {projB : Bool} {P : IProg} {R : Std.HashMap Name (List Name)} {Is : List Info}
    (hR : ∀ I ∈ Is, ∀ g ∈ I.names, I.f ∈ R.getD g List.nil) (hu : ∀ I ∈ Is, ∀ J ∈ Is, I.f = J.f → I = J)
    {T : FTab} {D : Std.HashSet Name} (hc : Clean projB P Is T.flg D) {I : Info} (hI : I ∈ Is) :
    (visit projB P R (T, D) I).1.flg = stepG projB P I T.flg ∧ Clean projB P Is (visit projB P R (T, D) I).1.flg (visit projB P R (T, D) I).2 := by
  unfold visit
  by_cases hD : D.contains I.f = true
  · simp only [hD, ite_true]
    have hT := stepT_get projB P I T
    have hch : ∀ g, stepG projB P I T.flg g ≠ T.flg g →
        (g, T[g]?) ∈ (I.writes.map fun g => (g, T[g]?)).filter fun q => (stepT projB P I T)[q.1]? != q.2 := by
      intro g hg
      refine List.mem_filter.2 ⟨List.mem_map_of_mem (Classical.byContradiction fun h => hg (stepG_other h)), ?_⟩
      rw [bne_iff_ne]
      intro h
      apply hg
      rw [← hT]
      exact h
    split
    · rename_i heq
      refine ⟨hT, ?_⟩
      have hno : stepG projB P I T.flg = T.flg := by
        funext g
        refine Classical.byContradiction fun h => ?_
        have := hch g h
        rw [heq] at this
        cases this
      rw [hT, hno]
      intro J hJ hJD
      by_cases hf : I.f = J.f
      · rw [← hu I hI J hJ hf]; exact hno
      · refine hc J hJ fun h => hJD ?_
        rw [Std.HashSet.mem_erase]
        exact ⟨by simpa using hf, h⟩
    · refine ⟨hT, ?_⟩
      rw [hT]
      intro J hJ hJD
      rw [mem_wake, not_or] at hJD
      refine noop_congr (fun g hg => ?_) (hc J hJ hJD.2)
      refine Classical.byContradiction fun h => hJD.1 ⟨_, hch g (Ne.symm h), hR J hJ g hg⟩
  · have hno := hc I hI fun h => hD (Std.HashSet.mem_iff_contains.1 h)
    simp only [hD, ite_false, Bool.false_eq_true]
    exact ⟨hno.symm, hc⟩

theorem visits_ok {projB : Bool} {P : IProg} {R : Std.HashMap Name (List Name)} {Is : List Info}
    (hR : ∀ I ∈ Is, ∀ g ∈ I.names, I.f ∈ R.getD g List.nil) (hu : ∀ I ∈ Is, ∀ J ∈ Is, I.f = J.f → I = J) :
    ∀ (l : List Info) (s : FTab × Std.HashSet Name), (∀ I ∈ l, I ∈ Is) → Clean projB P Is s.1.flg s.2 →
      (l.foldl (visit projB P R) s).1.flg = l.foldl (fun G I => stepG projB P I G) s.1.flg ∧
        Clean projB P Is (l.foldl (visit projB P R) s).1.flg (l.foldl (visit projB P R) s).2
  | [], _, _, hc => ⟨rfl, hc⟩
  | I :: l, (T, D), hl, hc => by
    have h1 := visit_ok hR hu hc (hl I List.mem_cons_self)
    have h2 := visits_ok hR hu l (visit projB P R (T, D) I) (fun J hJ => hl J (List.mem_cons_of_mem _ hJ)) h1.2
    refine ⟨?_, h2.2⟩
    rw [List.foldl_cons, List.foldl_cons, h2.1, h1.1]

/-- `ownedCount` for flags as a function. -/
def countG (G : Flags) (fs : List Name) : Nat := (fs.map fun f => ((G f).getD List.nil).countP id).sum

/-- The rounds, with the number of the owned flags before the round. -/
def goT (projB : Bool) (P : IProg) (R : Std.HashMap Name (List Name)) (fs : List Name) (Is : List Info) :
    Nat → Nat → FTab × Std.HashSet Name → FTab
  | 0, _, s => s.1
  | k + 1, c, s =>
    let s := Is.foldl (visit projB P R) s
    let c' := countG s.1.flg fs
    if c' == c then s.1 else goT projB P R fs Is k c' s

theorem goT_get {projB : Bool} {P : IProg} {R : Std.HashMap Name (List Name)} {Q : Sig} {keep fs : List Name}
    (hR : ∀ I ∈ fs.filterMap (infoOf P Q.flags fun f => keep.contains f), ∀ g ∈ I.names, I.f ∈ R.getD g List.nil) :
    ∀ (k : Nat) (S : Sig) (s : FTab × Std.HashSet Name), s.1.flg = S.flags →
      Clean projB P (fs.filterMap (infoOf P Q.flags fun f => keep.contains f)) s.1.flg s.2 →
        (goT projB P R fs (fs.filterMap (infoOf P Q.flags fun f => keep.contains f)) k (S.ownedCount fs) s).flg =(inferBorrow.go P projB Q fs keep k S).flags
  | 0, _, _, h, _ => by rw [goT, inferBorrow.go, h]
  | k + 1, S, s, h, hc => by
    have hu : ∀ I ∈ fs.filterMap (infoOf P Q.flags fun f => keep.contains f), ∀ J ∈ fs.filterMap (infoOf P Q.flags fun f => keep.contains f),
        I.f = J.f → I = J := by
      intro I hI J hJ hf
      obtain ⟨f, _, hf1⟩ := List.mem_filterMap.1 hI
      obtain ⟨g, _, hg1⟩ := List.mem_filterMap.1 hJ
      rw [infoOf_f hf1, infoOf_f hg1] at hf
      subst hf
      rw [hf1] at hg1
      exact Option.some.inj hg1
    have hv := visits_ok (R := R) hR hu _ s (fun _ h => h) hc
    have h1 : (List.foldl (visit projB P R) s (fs.filterMap (infoOf P Q.flags fun f => keep.contains f))).1.flg =
        (round projB P Q fs keep S).flags := by
      rw [hv.1, h, round_flags]
    have hcount : countG (round projB P Q fs keep S).flags fs = (round projB P Q fs keep S).ownedCount fs := rfl
    rw [goT, inferBorrow.go]
    dsimp only
    rw [h1, hcount]
    split
    · exact h1
    · exact goT_get hR k _ _ h1 hv.2

/-- **The flags of `inferBorrow`** in a table, for the reached functions `fs`. -/
def inferT (P : IProg) (roots fs : List Name) (projB : Bool) : FTab :=
  let keep := roots ++ fs.flatMap fun f => match bodyOf P f with
    | some (_, b) => papNames b
    | none => List.nil
  let K := Std.HashSet.ofList keep
  let S0 : Sig := fs.filterMap fun f => match bodyOf P f with
    | some (d, _) => let k := K.contains f; some (f, d.params.toList.map fun _ => k)
    | none => none
  let n := (fs.map fun f => match bodyOf P f with | some (d, _) => d.params.size | none => 0).sum
  let T : FTab := assocTab S0
  let Q := parts P fs (n + 2) List.nil
  let Is := fs.filterMap (infoOf P Q.flags fun f => K.contains f)
  let R := groupTab (Is.flatMap fun I => I.names.map fun g => (g, I.f))
  goT projB P R fs Is (n + 2) (countG T.flg fs) (T, Std.HashSet.ofList fs)

theorem inferT_get (P : IProg) (roots : List Name) (projB : Bool) :
    (inferT P roots (reach P roots) projB).flg =(RCB.inferBorrow P roots projB).flags := by
  unfold inferT RCB.inferBorrow
  simp only [Std.HashSet.contains_ofList]
  have h0 : ∀ S : Sig, FTab.flg (assocTab S) = S.flags := fun S => by funext f; rw [FTab.flg, assocTab_get, flags_lookup]
  rw [h0]
  refine goT_get ?_ _ _ _ (h0 _) ?_
  · intro I hI g hg
    exact mem_groupTab _ (List.mem_flatMap.2 ⟨I, hI, List.mem_map_of_mem hg⟩)
  · intro I hI hD
    obtain ⟨f, hf, h1⟩ := List.mem_filterMap.1 hI
    refine absurd ?_ hD
    rw [infoOf_f h1, Std.HashSet.mem_ofList]
    simpa using hf

/-! ## The insertion of the counts with the table -/

/-- `rcProgB` with the flags in a table. -/
def rcProgBT (P : IProg) (T : FTab) (init projB : Bool) : IProg :=
  { P with decl? := fun f => (P.decl? f).map fun d => rcDeclBQ (parG P T.flg) T.flg d init projB }

theorem rcProgBT_eq (P : IProg) (S : Sig) (T : FTab) (h : T.flg = S.flags) (init projB : Bool) : rcProgBT P T init projB = rcProgB P S init projB := by
  have hp : parG P S.flags = paramFlagsB P S := by funext g; unfold paramFlagsB parG; cases P.decl? g <;> rfl
  unfold rcProgBT rcProgB
  rw [h, hp]
  congr 1
  funext f
  congr 1
  funext d
  exact rcDeclBQ_eq P S d init projB

end Middle.Inline.Hyd.Fast
