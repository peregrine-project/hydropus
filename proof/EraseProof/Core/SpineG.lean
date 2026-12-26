import EraseProof.Core.SpineKI

/-!
# Decidable recognition of a saturated recursor spine for route 6's source rule

The side conditions, not mentioning evaluation, of the source rule for a saturated recursor of a
block without indices whose induction hypotheses take no arguments, at any field position, as a
function with a soundness lemma: `recSpineG?` (the recursor, its member's position in the block,
the block, the minors' shapes, the arguments split as parameters, motives, minors and major), with
`recSpineG?_sound`. Counterpart: none (decidable side conditions of an evaluator).
-/

open Lean Erasure EraseProof

deriving instance DecidableEq for Erasure.RecIH
deriving instance DecidableEq for Erasure.RecMinor

namespace EraseProof.SpineKI

/-- The data of a saturated spine of a recursor of route 6's shape. -/
structure RecSpineG where
  c : Name
  us : List Level
  rv : RecursorVal
  T : Name
  ivs : List InductiveVal
  cvs : List ConstructorVal
  j : Nat
  motives : List (List Name)
  minors : List RecMinor
  ps : List Lean.Expr
  ms : List Lean.Expr
  mins : List Lean.Expr
  maj : Lean.Expr

/-- `SrcAtom`, decided. -/
def srcAtomB : Lean.Expr → Bool
  | .lam .. | .sort _ | .forallE .. => true
  | _ => false

theorem srcAtomB_sound {e : Lean.Expr} (h : srcAtomB e = true) : SrcAtom e := by
  cases e <;> simp_all [srcAtomB, SrcAtom]

/-- Structural equality of universe levels (`Level.beq` is opaque). -/
def levelEqB : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqB a b
  | .max a b, .max c d => levelEqB a c && levelEqB b d
  | .imax a b, .imax c d => levelEqB a c && levelEqB b d
  | .param n, .param m => decide (n = m)
  | .mvar n, .mvar m => decide (n.name = m.name)
  | _, _ => false

theorem levelEqB_sound : ∀ {a b : Level}, levelEqB a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by
    rw [levelEqB] at h; rw [levelEqB_sound h]
  | .max a b, .max c d, h => by
    rw [levelEqB, Bool.and_eq_true] at h; rw [levelEqB_sound h.1, levelEqB_sound h.2]
  | .imax a b, .imax c d, h => by
    rw [levelEqB, Bool.and_eq_true] at h; rw [levelEqB_sound h.1, levelEqB_sound h.2]
  | .param n, .param m, h => by
    rw [levelEqB, decide_eq_true_eq] at h; rw [h]
  | .mvar ⟨n⟩, .mvar ⟨m⟩, h => by
    rw [levelEqB, decide_eq_true_eq] at h; simp only at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .zero, .mvar _, h | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h
  | .succ _, .param _, h | .succ _, .mvar _, h | .max .., .zero, h | .max .., .succ _, h
  | .max .., .imax .., h | .max .., .param _, h | .max .., .mvar _, h | .imax .., .zero, h
  | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h | .imax .., .mvar _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h
  | .param _, .mvar _, h | .mvar _, .zero, h | .mvar _, .succ _, h | .mvar _, .max .., h
  | .mvar _, .imax .., h | .mvar _, .param _, h => by simp [levelEqB] at h

/-- Equality of optional levels, by `levelEqB`. -/
def optLevelEqB : Option Level → Option Level → Bool
  | none, none => true
  | some a, some b => levelEqB a b
  | _, _ => false

theorem optLevelEqB_sound {a b : Option Level} (h : optLevelEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [optLevelEqB]
  exact levelEqB_sound h

/-- The recursors of the other members of the block have the same minor premises. -/
def blockRecsB (σ : EvalEnv) (rv : RecursorVal) (cvs : List ConstructorVal)
    (motives : List (List Name)) (minors : List RecMinor) : Bool :=
  rv.all.all fun T' =>
    match findDecl σ.decls (mkRecName T') with
    | some (.recInfo rv') => decide (rv'.all = rv.all) &&
        decide (recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
          some (motives, minors))
    | _ => false

theorem blockRecsB_sound {σ : EvalEnv} {rv : RecursorVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor}
    (h : blockRecsB σ rv cvs motives minors = true) :
    ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      rv'.all = rv.all ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors) := by
  intro T' hT'
  have h1 := List.all_eq_true.1 h T' hT'
  split at h1
  · rename_i rv' hrv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨rv', hrv', h1.1, h1.2⟩
  · cases h1

/-- The decidable conditions of route 6's source rule on the shapes and the minors. -/
def shapeGB (rv : RecursorVal) (ivs : List InductiveVal) (minors : List RecMinor)
    (mins : List Lean.Expr) : Bool :=
  decide (rv.numIndices = 0) && decide (∀ iv ∈ ivs, iv.numIndices = 0) &&
    decide (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) &&
    decide (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) &&
    (ivs.all fun iv => ivs.all fun iv' =>
      optLevelEqB ((arityShape iv.type).map Prod.snd) ((arityShape iv'.type).map Prod.snd)) &&
    (List.range mins.length).all fun i =>
      match mins[i]?, minors[i]? with
      | some m, some mi =>
        decide (mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, []))) ||
          srcAtomB m
      | _, _ => true

/-- **Recognition of a saturated spine of a recursor of route 6's shape.** -/
def recSpineG? (σ : EvalEnv) (e : Lean.Expr) : Option RecSpineG :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.recInfo rv) =>
      match rv.all.find? (fun T => decide (c = mkRecName T)) with
      | some T =>
        match σ.recBlock? rv, rv.all.idxOf? T with
        | some (ivs, cvs), some j =>
          match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
          | some (motives, minors) =>
            let as := Steps.spineArgs e
            let np := rv.numParams
            let nm := rv.numMotives
            let nn := rv.numMinors
            if as.length = np + nm + nn + 1 then
              match as.drop (np + nm + nn) with
              | [maj] =>
                let mins := (as.drop (np + nm)).take nn
                if shapeGB rv ivs minors mins && blockRecsB σ rv cvs motives minors then
                  some ⟨c, us, rv, T, ivs, cvs, j, motives, minors, as.take np,
                    (as.drop np).take nm, mins, maj⟩
                else none
              | _ => none
            else none
          | none => none
        | _, _ => none
      | none => none
    | _ => none
  | _ => none

/-- The four parts of a list of the right length. -/
theorem split4_eq {α : Type} (as : List α) (np nm nn : Nat) (maj : α)
    (hmaj : as.drop (np + nm + nn) = [maj]) :
    as.take np ++ (as.drop np).take nm ++ (as.drop (np + nm)).take nn ++ [maj] = as := by
  rw [← hmaj]; simp only [List.append_assoc, ← List.drop_drop, List.take_append_drop]

/-- **Soundness of the recognition**: the premises of route 6's source rule that do not mention
evaluation. -/
theorem recSpineG?_sound {σ : EvalEnv} {e : Lean.Expr} {s : RecSpineG}
    (h : recSpineG? σ e = some s) :
    findDecl σ.decls s.c = some (.recInfo s.rv) ∧ s.T ∈ s.rv.all ∧ s.c = mkRecName s.T ∧
      σ.recBlock? s.rv = some (s.ivs, s.cvs) ∧ s.rv.numIndices = 0 ∧
      (∀ iv ∈ s.ivs, iv.numIndices = 0) ∧ s.rv.all.idxOf? s.T = some s.j ∧
      recShape s.rv.numParams s.rv.numMotives s.rv.type (s.cvs.map (·.numFields)) =
        some (s.motives, s.minors) ∧
      (∀ mi ∈ s.minors, ∀ h ∈ mi.ihs, h.binders = []) ∧
      (∀ mi ∈ s.minors, ∀ h ∈ mi.ihs, h.member < s.rv.all.length) ∧
      (∀ T' ∈ s.rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = s.rv.all ∧
        recShape rv'.numParams rv'.numMotives rv'.type (s.cvs.map (·.numFields)) =
          some (s.motives, s.minors)) ∧
      (∀ iv ∈ s.ivs, ∀ iv' ∈ s.ivs,
        (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) ∧
      s.ps.length = s.rv.numParams ∧ s.ms.length = s.rv.numMotives ∧
      s.mins.length = s.rv.numMinors ∧
      (∀ (i : Nat) m mi, s.mins[i]? = some m → s.minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) ∧
      e = mkAppN (.const s.c s.us) (s.ps ++ s.ms ++ s.mins ++ [s.maj]).toArray := by
  unfold recSpineG? at h
  split at h
  case h_2 => cases h
  rename_i c us hfn
  split at h
  case h_2 => cases h
  rename_i rv hrv
  split at h
  case h_2 => cases h
  rename_i T hT
  split at h
  case h_2 => cases h
  rename_i ivs cvs j hblk hj
  split at h
  case h_2 => cases h
  rename_i motives minors hsh
  simp only [] at h
  split at h
  case isFalse => cases h
  rename_i hlen
  split at h
  case h_2 => cases h
  rename_i maj hmaj
  split at h
  case isFalse => cases h
  rename_i hB
  cases h
  rw [Bool.and_eq_true] at hB
  obtain ⟨hS, hR⟩ := hB
  unfold shapeGB at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨hni, hnis⟩, hbnd⟩, hmem⟩, har⟩, hat⟩ := hS
  have hTm : T ∈ rv.all := List.mem_of_find?_eq_some hT
  have hcT : c = mkRecName T := by
    have := List.find?_some hT
    simpa using this
  have hsp := Steps.mkAppN_spine e
  rw [hfn] at hsp
  refine ⟨hrv, hTm, hcT, hblk, hni, hnis, hj, hsh, hbnd, hmem, blockRecsB_sound hR, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro iv hiv iv' hiv'
    exact optLevelEqB_sound (List.all_eq_true.1 (List.all_eq_true.1 har iv hiv) iv' hiv')
  · simp only [List.length_take]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · intro i m mi hm hmi hne
    have hi : i < (((Steps.spineArgs e).drop (rv.numParams + rv.numMotives)).take
        rv.numMinors).length := (List.getElem?_eq_some_iff.1 hm).1
    have h1 := List.all_eq_true.1 hat i (List.mem_range.2 hi)
    rw [hm, hmi] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hne
    · exact srcAtomB_sound h1
  · rw [split4_eq _ _ _ _ _ hmaj]
    exact hsp.symm

end EraseProof.SpineKI
