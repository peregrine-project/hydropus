import Middle.Inline.Arity.Defs
import Middle.Inline.Arity.Rel

/-!
# Functions that match first and then return a function: the program with the versions

`PA T pr ds` is the target, for a table that passes `okTable`. A function keeps its name and parameters (`decl?_some`), no version has the name of a builtin
(`decl?_none`), and the name of an entry is that of its version (`decl?_ver`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure
open Middle.M4 (Prims progP)

theorem nodup_iff : ∀ {l : List FVarId}, nodup l = true ↔ l.Nodup
  | [] => by simp [nodup]
  | x :: l => by simp [nodup, nodup_iff (l := l)]

theorem nodupN_iff : ∀ {l : List Name}, nodupN l = true ↔ l.Nodup
  | [] => by simp [nodupN]
  | x :: l => by simp [nodupN, nodupN_iff (l := l)]

section Prog

variable {T : Table} {pr : Prims} {ds : Array (Decl .impure)}

/-- The declarations of the target. -/
abbrev verDs (T : Table) (ds : Array (Decl .impure)) : Array (Decl .impure) := (ds ++ (versions ds T).toArray).map (arDecl T)

/-- The target. -/
abbrev PA (T : Table) (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr (verDs T ds)

theorem okTable_ok {P : IProg} (h : okTable P T = true) :
    (∀ e ∈ T, okEntry T P e = true) ∧ (T.map (·.fn)).Nodup ∧ (T.map (·.name)).Nodup := by
  simp only [okTable, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1, nodupN_iff.mp h.1.2, nodupN_iff.mp h.2⟩

/-- What the check of an entry says. -/
theorem okEntry_ok {P : IProg} {e : Entry} (h : okEntry T P e = true) :
    ∃ d b, P.decl? e.fn = some d ∧ d.value = .code b ∧ cheapC T P e.miss (newPs e) [] b = true ∧ (declParams d ++ newPs e).Nodup ∧
      0 < e.miss ∧ P.arity? e.name = none := by
  grind [okEntry, nodup_iff, Option.isNone_iff_eq_none]

theorem decl?_PA (f : Name) : (PA T pr ds).decl? f =
    (((progP pr ds).decl? f).or ((versions ds T).find? (·.name == f))).map (arDecl T) := by
  simp only [progP, Array.find?_map, Array.find?_append, List.find?_toArray]
  rfl

/-- A function keeps its name and its parameters. -/
theorem decl?_some {f : Name} {d : Decl .impure} (h : (progP pr ds).decl? f = some d) : (PA T pr ds).decl? f = some (arDecl T d) := by
  rw [decl?_PA, h]; rfl

theorem versions_name {c : Decl .impure} (h : c ∈ versions ds T) : ∃ e ∈ T, c.name = e.name := by
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp h
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨e, he, rfl⟩

/-- No version has the name of a builtin. -/
theorem decl?_none (hT : ∀ e ∈ T, (progP pr ds).arity? e.name = none) {f : Name} {a : Nat} (h : (progP pr ds).decl? f = none)
    (ha : (progP pr ds).arity? f = some a) : (PA T pr ds).decl? f = none := by
  rw [decl?_PA, h, Option.none_or, Option.map_eq_none_iff, List.find?_eq_none]
  intro c hc e
  obtain ⟨en, he, hn⟩ := versions_name hc
  have h7 := hT en he
  rw [← hn, show c.name = f by simpa using e, ha] at h7
  cases h7

theorem arity?_ok (hT : ∀ e ∈ T, (progP pr ds).arity? e.name = none) {f : Name} {a : Nat} (h : (progP pr ds).arity? f = some a) :
    (PA T pr ds).arity? f = some a := by
  cases hd : (progP pr ds).decl? f with
  | none =>
    have := decl?_none (T := T) hT hd h
    unfold IProg.arity? at h ⊢
    rw [hd] at h
    rw [this]
    exact h
  | some d =>
    unfold IProg.arity? at h ⊢
    rw [hd] at h
    rw [decl?_some hd]
    exact h

theorem versions_find {e : Entry} {d : Decl .impure} (hd : ds.find? (·.name == e.fn) = some d) : ∀ {T : Table},
    (T.map (·.name)).Nodup → e ∈ T → (versions ds T).find? (·.name == e.name) = some (verDecl d e)
  | [], _, h => by cases h
  | a :: T, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [versions, hd, verDecl]
    · have hne : a.name ≠ e.name := fun e1 => hn.1 (e1 ▸ List.mem_map_of_mem h)
      have ih := versions_find hd hn.2 h
      cases ha : ds.find? (·.name == a.fn) with
      | none => simpa [versions, ha] using ih
      | some d' => simpa [versions, ha, verDecl, hne] using ih

/-- The name of an entry is the name of its version. -/
theorem decl?_ver (hn : (T.map (·.name)).Nodup) {e : Entry} (he : e ∈ T) (h7 : (progP pr ds).arity? e.name = none) {d : Decl .impure}
    (h : (progP pr ds).decl? e.fn = some d) : (PA T pr ds).decl? e.name = some (arDecl T (verDecl d e)) := by
  have hn' : (progP pr ds).decl? e.name = none := by
    cases hc : (progP pr ds).decl? e.name with
    | none => rfl
    | some c => unfold IProg.arity? at h7; rw [hc] at h7; cases h7
  rw [decl?_PA, hn', Option.none_or, versions_find h hn he]
  rfl

theorem declParams_ver (d : Decl .impure) (e : Entry) : declParams (verDecl d e) = declParams d ++ newPs e := by
  have : (newPs e).map (fun y => (newParam y).fvarId) = newPs e := by simp [newParam]
  simpa [declParams, verDecl, Function.comp_def] using this

theorem newPs_length (e : Entry) : (newPs e).length = e.miss := by simp [newPs]

end Prog

end Middle.Inline.Arity
