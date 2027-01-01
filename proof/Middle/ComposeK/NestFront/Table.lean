import Middle.ComposeK.NestFront.Rel
import Middle.ComposeK.NestFront.CorrCheck
import EraseProof.Simulation.Iota

/-!
# What the check says of the table

`TabOK u T σ σ'`: the facts on the pairs of constants of the table `T` that the simulation uses, as propositions; `tabOK_of` derives them from the
checks `tabOkB` and `headOkB`.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec

namespace Middle.NestFront

/-- A pair of constants of the kind `con`. -/
structure ConOK (u : Bool) (T : Tab) (σ σ' : EvalEnv) (h : Head) : Prop where
  n : h.n = 0
  n' : h.n' = 0
  op : kop u h.c = none
  op' : kop u h.c' = none
  ar : specialArity σ h.c = none
  ar' : specialArity σ' h.c' = none
  nat : isNatCtor h.c = false
  decl : ∃ ci', findDecl σ'.decls h.c' = some ci' ∧ (specialDecl ci' = true → σ'.isAtom h.c' = true)
  atom : σ'.isAtom h.c' = σ.isAtom h.c
  unfold : ∀ ci v, σ.unfold? h.c = some (ci, v) → ∃ ci' v', σ'.unfold? h.c' = some (ci', v') ∧ NCorr T (fun _ => False) v v'
  body : ∀ ci v, recBody? σ h.c = some (ci, v) → ∃ ci' v', recBody? σ' h.c' = some (ci', v') ∧ lamArity v = lamArity v' ∧ NCorr T (fun _ => False) v v'

/-- A pair of constants of the kind `op`. -/
structure OpOK (u : Bool) (T : Tab) (σ σ' : EvalEnv) (h : Head) : Prop where
  n : h.n = 0
  n' : h.n' = 0
  eq : h.c = h.c'
  op : ∃ o, kop u h.c = some o
  ar : specialArity σ h.c = none
  ar' : specialArity σ' h.c' = none
  atom : σ.isAtom h.c = false
  atom' : σ'.isAtom h.c' = false
  dec : ∀ o, decOp? h.c = some o → decDeclB σ o = true → decDeclB σ' o = true ∧ T.at₁ ``Nat = true ∧ T.at₁ o.head = true ∧
    ⟨``Decidable.intro, ``Decidable.intro, 1, 1, .ctor⟩ ∈ T.heads ∧ (``Decidable, ``Decidable) ∈ T.projs
  tt : ⟨``Bool.true, ``Bool.true, 0, 0, .ctor⟩ ∈ T.heads
  ff : ⟨``Bool.false, ``Bool.false, 0, 0, .ctor⟩ ∈ T.heads

/-- A pair of constructors. -/
structure CtorOK (u : Bool) (σ σ' : EvalEnv) (h : Head) (cv cv' : ConstructorVal) : Prop where
  decl : findDecl σ.decls h.c = some (.ctorInfo cv)
  decl' : findDecl σ'.decls h.c' = some (.ctorInfo cv')
  n : h.n = cv.numParams
  n' : h.n' = cv'.numParams
  fields : cv.numFields = cv'.numFields
  cidx : cv.cidx = cv'.cidx
  nat : cv.induct = ``Nat ↔ cv'.induct = ``Nat
  zero : h.c = ``Nat.zero ↔ h.c' = ``Nat.zero
  succ : h.c = ``Nat.succ ↔ h.c' = ``Nat.succ
  op : kop u h.c = none
  op' : kop u h.c' = none
  pis : cv'.numParams + cv'.numFields ≤ piArity cv'.type
  natn : isNatCtor h.c = true → h.n = 0

/-- A pair of `casesOn`. -/
structure CasesOK (u : Bool) (σ σ' : EvalEnv) (h : Head) (iv iv' : InductiveVal) (ci' : ConstantInfo) : Prop where
  cases : σ.casesOn? h.c = some iv
  cases' : σ'.casesOn? h.c' = some iv'
  decl' : findDecl σ'.decls h.c' = some ci'
  n : h.n = casesMajor iv
  n' : h.n' = casesMajor iv'
  ctors : iv.ctors.length = iv'.ctors.length
  nat : iv.name = ``Nat ↔ iv'.name = ``Nat
  op : kop u h.c = none
  op' : kop u h.c' = none
  pis : casesArity iv' ≤ piArity ci'.type
  natc : isNatCtor h.c = false

/-- What `recOneB` tests. -/
structure RecOne (σ : EvalEnv) (c : Name) (rv : RecursorVal) (T : Name) (iv : InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
    (minors : List RecMinor) : Prop where
  all : rv.all = [T]
  name : c = mkRecName T
  ne : T ≠ ``Nat
  ni : rv.numIndices = 0
  nm : rv.numMotives = 1
  blk : σ.recBlock? rv = some ([iv], cvs)
  shape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors)
  ihs : ∀ mi ∈ minors, mi.ihs = []
  zero : ∀ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) → cv.induct = ``Nat
  succ : ∀ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) → cv.induct = ``Nat

theorem recOneB_sound {σ : EvalEnv} {c : Name} {rv : RecursorVal} (h : recOneB σ c rv = true) :
    ∃ T iv cvs motives minors, RecOne σ c rv T iv cvs motives minors := by
  unfold recOneB at h
  split at h
  · rename_i T hall
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_cons, List.all_nil, Bool.and_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩ := h
    split at h5
    · rename_i iv cvs hb
      split at h5
      · rename_i mo minors hs
        simp only [List.all_eq_true, List.isEmpty_iff] at h5
        exact ⟨T, iv, cvs, mo, minors, hall, h1, h2, h3, h4, hb, hs, h5, fun cv hz => by simpa [hz] using h6, fun cv hz => by simpa [hz] using h7⟩
      · cases h5
    · cases h5
  · cases h

/-- A pair of recursors. -/
structure RecOK (u : Bool) (σ σ' : EvalEnv) (h : Head) (rv rv' : RecursorVal) : Prop where
  decl : findDecl σ.decls h.c = some (.recInfo rv)
  decl' : findDecl σ'.decls h.c' = some (.recInfo rv')
  one : ∃ T iv cvs motives minors, RecOne σ h.c rv T iv cvs motives minors
  one' : ∃ T iv cvs motives minors, RecOne σ' h.c' rv' T iv cvs motives minors
  n : h.n = rv.numParams + rv.numMotives
  n' : h.n' = rv'.numParams + rv'.numMotives
  minors : rv.numMinors = rv'.numMinors
  op : kop u h.c = none
  op' : kop u h.c' = none
  pis : h.n' + (rv.numMinors + 1) ≤ piArity rv'.type
  natc : isNatCtor h.c = false

/-- **The facts on the table.** `u`: the arithmetic is unary, so no constant is an operation of the kernel (`kop`). -/
structure TabOK (u : Bool) (T : Tab) (σ σ' : EvalEnv) : Prop where
  lvs : LvStable T
  table : ∀ c op, kop u c = some op → specialArity σ c = none
  at₀ : ∀ c, T.at₀ c = true → σ.isAtom c = true ∧ kop u c = none ∧ isNatCtor c = false
  at₁ : ∀ c, T.at₁ c = true → σ'.isAtom c = true ∧ kop u c = none
  dat : ∀ c n, T.dat c = some n → ∃ cv, findDecl σ'.decls c = some (.ctorInfo cv) ∧ cv.induct ≠ ``Nat ∧ n = cv.numParams + cv.numFields
  con : ∀ h ∈ T.heads, h.k = .con → ConOK u T σ σ' h
  op : ∀ h ∈ T.heads, h.k = .op → OpOK u T σ σ' h
  opLv : ∀ h us us', h.k = .op → T.lv h us us' = true → us = List.nil ∧ us' = List.nil
  opLv' : ∀ h, h.k = .op → T.lv h List.nil List.nil = true
  ctor : ∀ h ∈ T.heads, h.k = .ctor → ∃ cv cv', CtorOK u σ σ' h cv cv'
  ctorLv : ∀ h us us', h.k = .ctor → T.lv h us us' = true
  cases : ∀ h ∈ T.heads, h.k = .cases → ∃ iv iv' ci', CasesOK u σ σ' h iv iv' ci'
  recr : ∀ h ∈ T.heads, h.k = .recr → ∃ rv rv', RecOK u σ σ' h rv rv'
  casesLv : ∀ h us us' iv l, h.k = .cases → σ.casesOn? h.c = some iv → T.lv h us us' = true → oneNoField σ iv = true →
    casesSortLevel iv us = some l → l.isNeverZero = true
  projs : ∀ S S', (S, S') ∈ T.projs → σ.propInd S = true → σ'.propInd S' = true

/-! ## The levels -/

theorem lvB_stable (D : CorrData) (σ : EvalEnv) : LvStable (D.tab σ) := by
  intro h us us' ps vs ps' vs' hl
  simp only [CorrData.tab, lvB] at hl ⊢
  cases hk : h.k with
  | con | ctor | recr => rfl
  | op => rw [hk] at hl; simpa using hl
  | cases =>
    rw [hk] at hl
    simp only at hl ⊢
    cases hc : σ.casesOn? h.c with
    | none => rw [hc] at hl; cases hl
    | some iv =>
      rw [hc] at hl
      simp only [Bool.or_eq_true] at hl ⊢
      refine hl.imp id fun hl => ?_
      unfold casesSortLevel at hl ⊢
      cases harr : arityShape iv.type with
      | none => rfl
      | some p =>
        obtain ⟨m, u⟩ := p
        rw [harr] at hl
        simp only [Option.map_some, List.length_map, ← List.map_drop] at hl ⊢
        exact RelLevels.isNeverZero_instLevel_map (fun _ => RelLevels.isNeverZero_instLevel) hl

/-! ## The facts from the checks -/

theorem conOK_of {u : Bool} {T : Tab} {σ σ' : EvalEnv} {k : Nat} {h : Head} (hk : h.k = .con) (H : headOkB u T σ σ' k h = true) : ConOK u T σ σ' h := by
  unfold headOkB at H
  rw [hk] at H
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h0⟩, h7⟩, h8⟩, h9⟩ := H
  refine ⟨h1, h2, h3, h4, h5, h6, h0, ?_, h8, ?_, ?_⟩
  · split at h7
    · rename_i ci' hci
      refine ⟨ci', hci, fun hs => ?_⟩
      rw [hs] at h7; simpa using h7
    · cases h7
  · intro ci v hu
    have hna : σ.isAtom h.c = false := by
      cases ha : σ.isAtom h.c
      · rfl
      · rw [(SimIota.isAtom_spec ha).1] at hu; cases hu
    rw [hna, hu] at h9
    simp only [Bool.false_or, Bool.and_eq_true] at h9
    have h9 := h9.1
    split at h9
    · exact ⟨_, _, ‹_›, corrB_sound h9⟩
    · cases h9
  · intro ci v hu
    have hna : σ.isAtom h.c = false := by
      unfold recBody? at hu
      split at hu
      · split at hu
        · split at hu
          · rename_i hc
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact hc.1.1.2
          · cases hu
        · cases hu
      · cases hu
    rw [hna, hu] at h9
    simp only [Bool.false_or, Bool.and_eq_true] at h9
    have h9 := h9.2
    split at h9
    · simp only [Bool.and_eq_true, beq_iff_eq] at h9
      exact ⟨_, _, ‹_›, h9.1, corrB_sound h9.2⟩
    · cases h9

theorem opOK_of {u : Bool} {T : Tab} {σ σ' : EvalEnv} {k : Nat} {h : Head} (hk : h.k = .op) (H : headOkB u T σ σ' k h = true) : OpOK u T σ σ' h := by
  unfold headOkB at H
  rw [hk] at H
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Option.isSome_iff_exists, Bool.not_eq_true', List.contains_iff_mem] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := H
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11⟩
  intro o ho hd
  rw [ho] at h9
  simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at h9
  exact ⟨h9.1.1.1.1, h9.1.1.1.2, h9.1.1.2, h9.1.2, h9.2⟩

theorem iff_of_beq {a b c d : Name} (h : ((a == b) == (c == d)) = true) : a = b ↔ c = d := by
  rw [beq_iff_eq] at h
  rw [← beq_iff_eq (a := a), ← beq_iff_eq (a := c), h]

theorem ctorOK_of {u : Bool} {T : Tab} {σ σ' : EvalEnv} {k : Nat} {h : Head} (hk : h.k = .ctor) (H : headOkB u T σ σ' k h = true) : ∃ cv cv', CtorOK u σ σ' h cv cv' := by
  unfold headOkB at H
  rw [hk] at H
  simp only at H
  split at H
  · rename_i cv cv' h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at H
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ := H
    exact ⟨cv, cv', h1, h2, beq_iff_eq.1 a1, beq_iff_eq.1 a2, beq_iff_eq.1 a3, beq_iff_eq.1 a4, iff_of_beq a5, iff_of_beq a6, iff_of_beq a7, a8, a9, a10,
      fun hn => by simpa [hn] using a11⟩
  · cases H

theorem casesOK_of {u : Bool} {T : Tab} {σ σ' : EvalEnv} {k : Nat} {h : Head} (hk : h.k = .cases) (H : headOkB u T σ σ' k h = true) :
    ∃ iv iv' ci', CasesOK u σ σ' h iv iv' ci' := by
  unfold headOkB at H
  rw [hk] at H
  simp only at H
  split at H
  · rename_i iv iv' ci' h1 h2 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at H
    obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := H
    exact ⟨iv, iv', ci', h1, h2, h3, beq_iff_eq.1 a1, beq_iff_eq.1 a2, beq_iff_eq.1 a3, iff_of_beq a4, a5, a6, a7, a8⟩
  · cases H

theorem recOK_of {u : Bool} {T : Tab} {σ σ' : EvalEnv} {k : Nat} {h : Head} (hk : h.k = .recr) (H : headOkB u T σ σ' k h = true) : ∃ rv rv', RecOK u σ σ' h rv rv' := by
  unfold headOkB at H
  rw [hk] at H
  simp only at H
  split at H
  · rename_i rv rv' h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at H
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := H
    exact ⟨rv, rv', h1, h2, recOneB_sound a1, recOneB_sound a2, beq_iff_eq.1 a3, beq_iff_eq.1 a4, beq_iff_eq.1 a5, a6, a7, a8, a9⟩
  · cases H

/-- **The checks give the facts.** -/
theorem tabOK_of {u : Bool} {D : CorrData} {σ σ' : EvalEnv} {k : Nat} (h1 : tabOkB u D σ σ' = true)
    (h2 : D.heads.all (headOkB u (D.tab σ) σ σ' k) = true) : TabOK u (D.tab σ) σ σ' := by
  simp only [tabOkB, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨⟨⟨hdt, ht⟩, hp⟩, h0⟩, h1⟩ := h1
  rw [List.all_eq_true] at h2
  refine ⟨lvB_stable D σ, fun c op hk => ?_, ?_, ?_, ?_, fun h hm hk => conOK_of hk (h2 h hm), fun h hm hk => opOK_of hk (h2 h hm), ?_, ?_,
    fun h hm hk => ctorOK_of hk (h2 h hm), ?_, fun h hm hk => casesOK_of hk (h2 h hm), fun h hm hk => recOK_of hk (h2 h hm), ?_, ?_⟩
  · obtain ⟨rfl, hk'⟩ := kop_some hk
    rw [Bool.false_or, List.all_eq_true] at ht
    have h3 := ht op (List.mem_of_find?_eq_some hk')
    have h4 := List.find?_some hk'
    simp only [beq_iff_eq] at h4
    rw [h4] at h3
    simpa using h3
  · intro c hc
    have := h0 c (List.contains_iff_mem.1 hc)
    simpa [and_assoc] using this
  · intro c hc
    have := h1 c (List.contains_iff_mem.1 hc)
    simpa using this
  · intro c n hc
    obtain ⟨⟨c', n'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hc
    have h3 := hdt _ (List.mem_of_find?_eq_some hf)
    have h4 := List.find?_some hf
    simp only [beq_iff_eq] at h4
    subst h4
    unfold dataOkB at h3
    split at h3
    · rename_i cv hcv
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h3
      exact ⟨cv, hcv, h3.1, h3.2⟩
    · cases h3
  · intro h us us' hk hl
    simp only [CorrData.tab, lvB, hk, Bool.and_eq_true, List.isEmpty_iff] at hl
    exact hl
  · intro h hk
    simp [CorrData.tab, lvB, hk]
  · intro h us us' hk
    simp [CorrData.tab, lvB, hk]
  · intro h us us' iv l hk hc hl h1 hs
    simpa [CorrData.tab, lvB, hk, hc, h1, hs] using hl
  · intro S S' hm hS
    have := hp _ hm
    simpa [hS] using this

end Middle.NestFront
