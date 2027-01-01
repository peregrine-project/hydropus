import EraseProof.Machine.Iface8.MutEnvA

/-!
# `PhaseIDecl` of the closure as a decidable check

The property is `∀ ci ∈ decls, PhaseIDecl view cfg decls ci`. The run of `collectDepsMachine` does
not scan the `@[extern]` leaves, and the recursor case `RecInFragment` reads `cfg.nat` through
`recStaysConstant` (at `.machine` `Nat.rec` stays a constant, so its case is the `casesOn` disjunct
or `NatRecKept`). Here `PhaseIDecl` is a check on the closure:

* `phaseDeclB`: one Boolean test per constructor of `ConstantInfo`, the conjuncts of `PhaseIDecl`
  in the same order (`recCasesB`, `recOneB`, `recInFragB`, `recRoute6B`, `natRecKeptB` for the five
  disjuncts of the recursor case; `phaseSortB`, `phaseIdxB` for the inductive case);
* `phaseDecl_of_B`, `phaseB_sound`: the check gives `PhaseIDecl` at every declaration.

Counterpart: the first-phase fragment test of the eraser (`Erasure.declExclusion`,
`Erasure.closureStep`); none in CertiRocq or MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface9

/-- The recursor `T.rec` of a recognized `T.casesOn` of the closure. -/
def recCasesB (decls : List ConstantInfo) (r : RecursorVal) : Bool :=
  match r.name with
  | .str T "rec" =>
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str T "casesOn")).isSome &&
      (findDecl decls (.str T "casesOn")).isSome
  | _ => false

/-- The recursor `T.rec` of an inductive `T` of the closure with one constructor. -/
def recOneB (decls : List ConstantInfo) (r : RecursorVal) : Bool :=
  match r.name with
  | .str T "rec" =>
    match findDecl decls T with
    | some (.inductInfo iv) => iv.ctors.length == 1
    | _ => false
  | _ => false

/-- `RecInFragment` as a test. -/
def recInFragB (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Bool :=
  match r.name with
  | .str T "rec" =>
    decide (T ∈ r.all) &&
      match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r with
      | some (ivs, cvs) =>
        (recShapeInFragment r ivs cvs || recShapeIdxInFragment r ivs cvs ||
          recShapeIdxIhInFragment r ivs cvs) && !recStaysConstant cfg.nat r ivs cvs
      | none => false
  | _ => false

/-- `RecRoute6` as a test. -/
def recRoute6B (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Bool :=
  match r.name with
  | .str T "rec" =>
    decide (T ∈ r.all) &&
      match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r with
      | some (ivs, cvs) => (recShapeGenE r ivs cvs && noRecCtorE r ivs cvs) &&
          !recStaysConstant cfg.nat r ivs cvs
      | none => false
  | _ => false

/-- `NatRecKept` as a test. -/
def natRecKeptB (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Bool :=
  r.name == ``Nat.rec &&
    match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r with
    | some (ivs, cvs) => recStaysConstant cfg.nat r ivs cvs
    | none => false

/-- `Eliminated` as a test. -/
def phaseElimB (decls : List ConstantInfo) (iv : InductiveVal) : Bool :=
  ((EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome ||
    iv.ctors.length == 1) &&
    iv.ctors.any fun cn => match findDecl decls cn with
      | some (.ctorInfo cv) => decide (0 < cv.numFields)
      | _ => false

/-- The sort condition of the inductive case of `PhaseIDecl` as a test. -/
def phaseSortB (decls : List ConstantInfo) (iv : InductiveVal) : Bool :=
  match arityShape iv.type with
  | some (_, u) =>
    (match u with
      | .zero => true
      | _ => false) || u.isNeverZero || (mayBeNonZero iv.levelParams u && !phaseElimB decls iv)
  | none => false

/-- The index-field condition of the inductive case of `PhaseIDecl` as a test. -/
def phaseIdxB (decls : List ConstantInfo) (iv : InductiveVal) : Bool :=
  !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome ||
    iv.ctors.all fun cn =>
      match findDecl decls cn with
      | some (.ctorInfo cv) => (substFields iv.type cv.numParams cv.type).all (·.isNone)
      | _ => true

/-- **`PhaseIDecl` at one declaration as a test**, one arm per constructor of `ConstantInfo`.
Counterpart: `Erasure.declExclusion`. -/
def phaseDeclB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) :
    ConstantInfo → Bool
  | .quotInfo _ => true
  | .recInfo r => recCasesB decls r || recOneB decls r || recInFragB cfg decls r ||
      recRoute6B cfg decls r || natRecKeptB cfg decls r
  | .defnInfo d =>
    (match d.safety with
      | .safe => true
      | _ => false) &&
      ((view.find? (Compiler.mkUnsafeRecName d.name)).isNone ||
        ((isStructuralRecursive (.defnInfo d) && cfg.structural == .kernel) ||
          (preDef? view cfg (.defnInfo d)).isSome)) &&
      ((view.implementedBy? d.name).isNone || genCtorIdx view d) &&
      (d.all == [d.name] || (preDef? view cfg (.defnInfo d)).isSome)
  | .opaqueInfo o => !o.isUnsafe && (view.find? (Compiler.mkUnsafeRecName o.name)).isNone &&
      (view.implementedBy? o.name).isNone
  | .axiomInfo a => !a.isUnsafe && (view.implementedBy? a.name).isNone
  | .thmInfo _ => true
  | .inductInfo iv => !iv.isUnsafe && iv.numNested == 0 && phaseSortB decls iv && phaseIdxB decls iv
  | .ctorInfo cv => !cv.isUnsafe &&
      (match cfg.1 with
        | .preferAxiom => !view.isExtern cv.name
        | _ => true)

/-- The check of `PhaseIDecl` at every declaration of the closure. -/
def phaseB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all (phaseDeclB view cfg decls)

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

theorem recCases_of_B {r : RecursorVal} (h : recCasesB decls r = true) :
    ∃ T iv, r.name = mkRecName T ∧
      EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str T "casesOn") = some iv ∧
      (findDecl decls (.str T "casesOn")).isSome := by
  unfold recCasesB at h
  split at h
  · rename_i T hT
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨T, iv, hT, hiv, h2⟩
  · cases h

theorem recOne_of_B {r : RecursorVal} (h : recOneB decls r = true) :
    ∃ T iv, r.name = mkRecName T ∧ findDecl decls T = some (.inductInfo iv) ∧
      iv.ctors.length = 1 := by
  unfold recOneB at h
  split at h
  · rename_i T hT
    split at h
    · rename_i iv hiv
      exact ⟨T, iv, hT, hiv, beq_iff_eq.1 h⟩
    · cases h
  · cases h

theorem recInFrag_of_B {r : RecursorVal} (h : recInFragB cfg decls r = true) :
    RecInFragment cfg decls r := by
  unfold recInFragB at h
  split at h
  · rename_i T hT
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    split at h2
    · rename_i ivs cvs hblk
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
      exact ⟨T, ivs, cvs, hT, of_decide_eq_true h1, hblk, h3, by simpa using h4⟩
    · cases h2
  · cases h

theorem recRoute6_of_B {r : RecursorVal} (h : recRoute6B cfg decls r = true) :
    RecRoute6 cfg decls r := by
  unfold recRoute6B at h
  split at h
  · rename_i T hT
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    split at h2
    · rename_i ivs cvs hblk
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
      exact ⟨T, ivs, cvs, hT, of_decide_eq_true h1, hblk, h3, by simpa using h4⟩
    · cases h2
  · cases h

theorem natRecKept_of_B {r : RecursorVal} (h : natRecKeptB cfg decls r = true) :
    NatRecKept cfg decls r := by
  unfold natRecKeptB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i ivs cvs hb
    exact ⟨eq_of_beq h1, ivs, cvs, hb, h2⟩
  · cases h2

theorem not_eliminated_of_B{iv : InductiveVal} (h : phaseElimB decls iv = false) :
    ¬ Eliminated decls iv := by
  intro hel
  obtain ⟨hel, cn, hcm, cv, hcv, hnf⟩ := hel
  have h2 : (iv.ctors.any fun cn => match findDecl decls cn with
      | some (.ctorInfo cv) => decide (0 < cv.numFields)
      | _ => false) = true :=
    List.any_eq_true.2 ⟨cn, hcm, by rw [hcv]; exact decide_eq_true hnf⟩
  rw [phaseElimB, h2, Bool.and_true, Bool.or_eq_false_iff] at h
  rcases hel with hc | ⟨c, hc⟩
  · rw [hc] at h
    cases h.1
  · rw [hc] at h
    cases h.2

theorem phaseSort_of_B {iv : InductiveVal} (h : phaseSortB decls iv = true) :
    ∃ n u, arityShape iv.type = some (n, u) ∧ (u = .zero ∨ u.isNeverZero = true ∨
      (mayBeNonZero iv.levelParams u = true ∧ ¬ Eliminated decls iv)) := by
  unfold phaseSortB at h
  split at h
  · rename_i n u hsh
    refine ⟨n, u, hsh, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | ⟨h1, h2⟩
    · left
      revert h
      cases u <;> simp
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, not_eliminated_of_B h2⟩)
  · cases h

theorem phaseIdx_of_B {iv : InductiveVal} (h : phaseIdxB decls iv = true) :
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome →
      ∀ cn ∈ iv.ctors, ∀ cv, findDecl decls cn = some (.ctorInfo cv) →
        (substFields iv.type cv.numParams cv.type).all (·.isNone) = true := by
  intro hc cn hcn cv hcv
  simp only [phaseIdxB, hc, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have h1 := h cn hcn
  rw [hcv] at h1
  exact h1

/-- **The test gives `PhaseIDecl`.** Counterpart: `declExclusion_ok` (`Core/CollectSpec.lean`). -/
theorem phaseDecl_of_B {ci : ConstantInfo} (h : phaseDeclB view cfg decls ci = true) :
    PhaseIDecl view cfg decls ci := by
  cases ci with
  | quotInfo _ => trivial
  | recInfo r =>
    simp only [phaseDeclB, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact .inl (recCases_of_B h)
    · exact .inr (.inl (recOne_of_B h))
    · exact .inr (.inr (.inl (recInFrag_of_B h)))
    · exact .inr (.inr (.inr (.inl (recRoute6_of_B h))))
    · exact .inr (.inr (.inr (.inr (natRecKept_of_B h))))
  | defnInfo d =>
    simp only [phaseDeclB, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨?_, ?_, ?_, h4.imp_left beq_iff_eq.1⟩
    · revert h1
      cases d.safety <;> simp
    · rcases h2 with h2 | h2
      · exact .inl h2
      · exact .inr (by simpa [Bool.or_eq_true] using h2)
    · simpa [Bool.or_eq_true, Option.isNone_iff_eq_none] using h3
  | opaqueInfo o =>
    simp only [phaseDeclB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  | axiomInfo a =>
    simp only [phaseDeclB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨h.1, h.2⟩
  | thmInfo _ => trivial
  | inductInfo iv =>
    simp only [phaseDeclB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, phaseSort_of_B h.1.2, phaseIdx_of_B h.2⟩
  | ctorInfo cv =>
    simp only [phaseDeclB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, fun hp => ?_⟩
    have h2 := h.2
    rw [hp] at h2
    simpa using h2

/-- **The check gives `PhaseIDecl` at every declaration of the closure.** -/
theorem phaseB_sound (h : phaseB view cfg decls = true) :
    ∀ ci ∈ decls, PhaseIDecl view cfg decls ci :=
  fun ci hci => phaseDecl_of_B (List.all_eq_true.1 h ci hci)

end

/-- The check at the closures of a front source. -/
def frontPhaseB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => phaseB s.view s.cfg D
  | .error _ => false

end EraseProof.Machine.Iface9
