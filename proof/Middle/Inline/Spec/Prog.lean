import Middle.Inline.Spec.Form

/-!
# Specialisation on function arguments: the program with the copies

`PT S T pr ds` is the target, `TT T pr ds` the table that the pass uses. A function keeps its name and parameters (`decl?_some`), no copy has
the name of a builtin (`decl?_none`), and the name of an entry is that of its copy (`decl?_copy`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.M4 (Prims progP)

/-! ## The table that the pass uses -/

theorem dedup_ok : ∀ (l : List Entry),
    (∀ e ∈ l.foldr (fun e l => if l.any (·.name == e.name) then l else e :: l) [], e ∈ l) ∧
      ((l.foldr (fun e l => if l.any (·.name == e.name) then l else e :: l) []).map (·.name)).Nodup
  | [] => ⟨fun _ h => h, List.nodup_nil⟩
  | a :: l => by
    obtain ⟨h1, h2⟩ := dedup_ok l
    simp only [List.foldr_cons]
    split
    · exact ⟨fun e he => List.mem_cons_of_mem _ (h1 e he), h2⟩
    · rename_i hn
      refine ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 e he)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hn ?_, h2⟩
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
        exact List.any_eq_true.mpr ⟨e, he, by simp [e1]⟩

theorem okTable_ok {P : IProg} {T : Table} {e : Entry} (h : e ∈ okTable P T) : okEntry P e = true :=
  (List.mem_filter.mp ((dedup_ok _).1 e h)).2

theorem okTable_nodup (P : IProg) (T : Table) : ((okTable P T).map (·.name)).Nodup := (dedup_ok _).2

/-- What the check of an entry says. -/
theorem okEntry_ok {P : IProg} {e : Entry} (h : okEntry P e = true) :
    ∃ d b, P.decl? e.fn = some d ∧ d.value = .code b ∧ e.pats.length = (declParams d).length ∧
      (bindsPs e.pats (declParams d)).Nodup ∧ okPats P.arity? e.pats = true ∧ P.arity? e.name = none := by
  simp only [okEntry, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases hd : P.decl? e.fn with
  | none => rw [hd] at h1; cases h1
  | some d =>
    rw [hd] at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨h4, h5⟩, h6⟩ := h1
    cases hv : d.value with
    | extern _ => rw [hv] at h4; cases h4
    | code b =>
      exact ⟨d, b, rfl, hv, by simpa [declParams] using h5, nodup_iff.mp h6, h2, by simpa using h3⟩

/-! ## The declarations -/

section Prog

variable {S : Std.HashSet Name} {T : Table} {pr : Prims} {ds : Array (Decl .impure)}

/-- The target. The functions of `S` stay. -/
abbrev PT (S : Std.HashSet Name) (T : Table) (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (specWith S T (progP pr ds) ds)

/-- The table that the pass uses. -/
abbrev TT (T : Table) (pr : Prims) (ds : Array (Decl .impure)) : Table := okTable (progP pr ds) T

theorem decl?_PT (f : Name) : (PT S T pr ds).decl? f =
    (((progP pr ds).decl? f).or ((copies ds (TT T pr ds)).find? (·.name == f))).map (specDecl S (TT T pr ds) (progP pr ds)) := by
  simp only [progP, specWith, Array.find?_map, Array.find?_append, List.find?_toArray]
  rfl

/-- A function keeps its name and its parameters. -/
theorem decl?_some {f : Name} {d : Decl .impure} (h : (progP pr ds).decl? f = some d) :
    (PT S T pr ds).decl? f = some (specDecl S (TT T pr ds) (progP pr ds) d) := by
  rw [decl?_PT, h]; rfl

theorem copies_name {T : Table} {c : Decl .impure} (h : c ∈ copies ds T) : ∃ e ∈ T, c.name = e.name := by
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp h
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨e, he, rfl⟩

/-- No copy has the name of a builtin. -/
theorem decl?_none {f : Name} {a : Nat} (h : (progP pr ds).decl? f = none) (ha : (progP pr ds).arity? f = some a) :
    (PT S T pr ds).decl? f = none := by
  rw [decl?_PT, h, Option.none_or, Option.map_eq_none_iff, List.find?_eq_none]
  intro c hc e
  obtain ⟨en, he, hn⟩ := copies_name hc
  obtain ⟨_, _, _, _, _, _, _, h7⟩ := okEntry_ok (okTable_ok he)
  rw [← hn, show c.name = f by simpa using e, ha] at h7
  cases h7

theorem arity?_ok {f : Name} {a : Nat} (h : (progP pr ds).arity? f = some a) : (PT S T pr ds).arity? f = some a := by
  cases hd : (progP pr ds).decl? f with
  | none =>
    have := decl?_none (S := S) (T := T) hd h
    unfold IProg.arity? at h ⊢
    rw [hd] at h
    rw [this]
    exact h
  | some d =>
    unfold IProg.arity? at h ⊢
    rw [hd] at h
    rw [decl?_some hd]
    exact h

theorem copies_find {e : Entry} {d : Decl .impure} (hd : ds.find? (·.name == e.fn) = some d) : ∀ {T : Table},
    (T.map (·.name)).Nodup → e ∈ T → (copies ds T).find? (·.name == e.name) = some (copyDecl d e)
  | [], _, h => by cases h
  | a :: T, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [copies, hd, copyDecl]
    · have hne : a.name ≠ e.name := fun e1 => hn.1 (e1 ▸ List.mem_map_of_mem h)
      have ih := copies_find hd hn.2 h
      cases ha : ds.find? (·.name == a.fn) with
      | none => simpa [copies, ha] using ih
      | some d' => simpa [copies, ha, copyDecl, hne] using ih

/-- The name of an entry is the name of its copy. -/
theorem decl?_copy {e : Entry} (he : e ∈ TT T pr ds) {d : Decl .impure} (h : (progP pr ds).decl? e.fn = some d) :
    (PT S T pr ds).decl? e.name = some (specDecl S (TT T pr ds) (progP pr ds) (copyDecl d e)) := by
  obtain ⟨_, _, _, _, _, _, _, h7⟩ := okEntry_ok (okTable_ok he)
  have hn : (progP pr ds).decl? e.name = none := by
    cases hc : (progP pr ds).decl? e.name with
    | none => rfl
    | some c => unfold IProg.arity? at h7; rw [hc] at h7; cases h7
  rw [decl?_PT, hn, Option.none_or, copies_find h (okTable_nodup _ _) he]
  rfl

/-- The parameters of a copy are the open places of its forms. -/
theorem declParams_copy (d : Decl .impure) (e : Entry) : declParams (copyDecl d e) = holesPs e.pats (declParams d) := by
  simp only [declParams, copyDecl, copyParams, List.map_map]
  conv => rhs; rw [← List.map_id (holesPs e.pats (d.params.toList.map (·.fvarId)))]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, id]
  split
  · rename_i p hp
    simpa using Array.find?_some hp
  · rfl

/-- A copy misses as many arguments as its function. -/
theorem arity?_copy {e : Entry} (he : e ∈ TT T pr ds) {qs : List Pat} {k : Nat} (hq : e.pats = qs ++ List.replicate k .any) {vs us : List IVal}
    (hv : PVs qs vs us) : (progP pr ds).arity? e.fn = some (vs.length + k) ∧ (PT S T pr ds).arity? e.name = some (us.length + k) := by
  obtain ⟨d, b, h1, h2, h3, -⟩ := okEntry_ok (okTable_ok he)
  have hz : PVs e.pats (vs ++ List.replicate k .erased) (us ++ List.replicate k .erased) := by
    have := PVs.anys (List.replicate k .erased)
    rw [List.length_replicate] at this
    rw [hq]; exact hv.append this
  constructor
  · unfold IProg.arity?
    rw [h1]
    have h4 := hz.length
    rw [h3] at h4
    simpa [declParams] using h4.symm
  · unfold IProg.arity?
    rw [decl?_copy he h1]
    have h4 := hz.holesPs h3
    rw [← declParams_copy d e] at h4
    simpa [declParams, specDecl] using h4.symm

end Prog

/-! ## The parameters in an environment -/

theorem params_none {ps : List FVarId} {vs : List IVal} {y : FVarId} (h : y ∉ ps) : IEnv.find? (ps.zip vs).reverse y = none := by
  have := Middle.Known.find?_append_notin (y := y) (ρ := []) (δ := (ps.zip vs).reverse) fun q hq e =>
    h (e ▸ (List.of_mem_zip (List.mem_reverse.mp hq)).1)
  rw [List.append_nil] at this
  rw [this]; rfl

theorem params_some : ∀ {ps : List FVarId} {vs : List IVal} {y : FVarId}, y ∈ ps → ps.length = vs.length →
    ∃ v, IEnv.find? (ps.zip vs).reverse y = some v
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, _, hl => by cases hl
  | p :: ps, v :: vs, y, h, hl => by
    simp only [List.zip_cons_cons, List.reverse_cons, Middle.LPure.find?_append]
    cases hr : IEnv.find? (ps.zip vs).reverse y with
    | some w => exact ⟨w, rfl⟩
    | none =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, Middle.Known.find?_cons_eq⟩
      · obtain ⟨w, hw⟩ := params_some h (Nat.succ.inj hl)
        rw [hw] at hr; cases hr

theorem bound_params : ∀ {ps : List FVarId} {vs : List IVal}, ps.Nodup → ps.length = vs.length → Bound (ps.zip vs).reverse ps vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => by cases hl
  | _ :: _, [], _, hl => by cases hl
  | p :: ps, v :: vs, hn, hl => by
    rw [List.nodup_cons] at hn
    have ih := bound_params hn.2 (Nat.succ.inj hl)
    simp only [List.zip_cons_cons, List.reverse_cons]
    refine Bound.cons ?_ (ih.congr fun x hx => ?_)
    · rw [Middle.LPure.find?_append, params_none hn.1]
      exact Middle.Known.find?_cons_eq
    · obtain ⟨w, hw⟩ := params_some hx (Nat.succ.inj hl)
      rw [Middle.LPure.find?_append, hw]; rfl

theorem Bound.eq {ρ ρ' : IEnv} {xs : List FVarId} {vs : List IVal} (h : Bound ρ xs vs) (h' : Bound ρ' xs vs) :
    ∀ x ∈ xs, ρ.find? x = ρ'.find? x := List.map_inj_left.mp (h.trans h'.symm)

end Middle.Inline.Spec
