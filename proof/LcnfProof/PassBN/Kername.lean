import LcnfProof.PassBN.NamesTerm

/-!
# Names of the globals of constants and constructor wrappers

The derived `BEq` of `Kername` is lawful (`instLawfulBEqKername`); `lenvIdx` is injective on the
names that have a declaration in `lenv`, so `constName` and `ctorWrapName` are injective there.
The shapes of the names of the five kinds of globals (constants, lifted globals, `mainName`,
`boxName`, wrappers) are pairwise distinct.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

theorem ModPath.eq_of_beq' : ∀ (a b : ModPath), (a == b) = true → a = b := by
  intro a
  induction a with
  | MPfile dp =>
    intro b h
    cases b <;> simp [BEq.beq, instBEqModPath.beq] at h ⊢
    letI : BEq String := instBEqOfDecidableEq
    exact eq_of_beq (α := List String) h
  | MPdot mp id ih =>
    intro b h
    cases b <;> simp [BEq.beq, instBEqModPath.beq] at h ⊢
    exact ⟨ih _ h.1, h.2⟩

theorem Kername.eq_of_beq' (a b : Kername) (h : (a == b) = true) : a = b := by
  obtain ⟨m, i⟩ := a; obtain ⟨m', i'⟩ := b
  simp [BEq.beq, instBEqKername.beq] at h ⊢
  exact ⟨ModPath.eq_of_beq' _ _ h.1, h.2⟩

theorem ModPath.beq_refl' : ∀ (a : ModPath), (a == a) = true := by
  intro a
  induction a with
  | MPfile dp =>
    simp only [BEq.beq, instBEqModPath.beq]
    letI : BEq String := instBEqOfDecidableEq
    exact beq_self_eq_true (α := List String) dp
  | MPdot mp id ih =>
    simp only [BEq.beq, instBEqModPath.beq] at ih ⊢
    simp [ih]

theorem Kername.beq_refl' (a : Kername) : (a == a) = true := by
  obtain ⟨m, i⟩ := a
  simp only [BEq.beq, instBEqKername.beq]
  have := ModPath.beq_refl' m
  simp only [BEq.beq] at this
  simp [this]

instance instLawfulBEqKername : LawfulBEq Kername where
  eq_of_beq := Kername.eq_of_beq' _ _
  rfl := Kername.beq_refl' _

/-- A name with a declaration in `lenv`. -/
def InLenv (lenv : GlobalDeclarations) (kn : Kername) : Prop := ∃ d, (kn, d) ∈ lenv

theorem lenvIdx_spec {lenv : GlobalDeclarations} {kn : Kername} (h : InLenv lenv kn) :
    ∃ (hl : lenvIdx lenv kn < lenv.length), (lenv[lenvIdx lenv kn]'hl).1 = kn := by
  obtain ⟨d, hd⟩ := h
  have hlt : lenvIdx lenv kn < lenv.length :=
    List.findIdx_lt_length_of_exists ⟨(kn, d), hd, by simp⟩
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (p := fun x : Kername × GlobalDecl => x.1 == kn) (w := hlt)
  exact eq_of_beq this

theorem lenvIdx_inj {lenv : GlobalDeclarations} {kn kn' : Kername} (h : InLenv lenv kn)
    (h' : InLenv lenv kn') (e : lenvIdx lenv kn = lenvIdx lenv kn') : kn = kn' := by
  obtain ⟨hl, e1⟩ := lenvIdx_spec h
  obtain ⟨hl', e2⟩ := lenvIdx_spec h'
  have : lenv[lenvIdx lenv kn]'hl = lenv[lenvIdx lenv kn']'hl' := by simp only [e]
  rw [← e1, ← e2, this]

theorem inLenv_of_lookupConst {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (h : lookupConst lenv kn = some cb) : InLenv lenv kn := by
  simp only [lookupConst] at h
  split at h
  · rename_i k hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    exact ⟨_, h2 ▸ h1⟩
  · cases h

theorem inLenv_of_lookupInd {lenv : GlobalDeclarations} {ind : InductiveId} {r}
    (h : lookupInd lenv ind = some r) :
    ∃ mib, (ind.mutualBlockName, GlobalDecl.inductiveDecl mib) ∈ lenv ∧
      lenv.find? (·.1 == ind.mutualBlockName) = some (ind.mutualBlockName, .inductiveDecl mib) ∧
      (mib.bodies[ind.idx]?).map (mib, ·) = some r := by
  simp only [lookupInd] at h
  split at h
  · rename_i k mib hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    subst h2
    exact ⟨mib, h1, hf, h⟩
  · cases h

theorem constName_inj {lenv : GlobalDeclarations} {kn kn' : Kername} (h : InLenv lenv kn)
    (h' : InLenv lenv kn') (e : constName lenv kn = constName lenv kn') : kn = kn' := by
  simp only [constName, Name.str.injEq, Name.num.injEq, true_and] at e
  exact lenvIdx_inj h h' e.1

theorem ctorWrapName_inj {lenv : GlobalDeclarations} {ind ind' : InductiveId} {c c' : Nat}
    (h : InLenv lenv ind.mutualBlockName) (h' : InLenv lenv ind'.mutualBlockName)
    (e : ctorWrapName lenv ind c = ctorWrapName lenv ind' c') : ind = ind' ∧ c = c' := by
  simp only [ctorWrapName, Name.num.injEq, true_and] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have := lenvIdx_inj h h' e1
  obtain ⟨m, i⟩ := ind; obtain ⟨m', i'⟩ := ind'
  simp only at this e2
  subst this e2
  exact ⟨rfl, e3⟩

/-! ## The shapes of the names -/

def IsConstN (n : Name) : Prop := ∃ i s, n = .str (.num `passB.c i) s

def IsWrapN (n : Name) : Prop := ∃ a b c, n = .num (.num (.num `passB.ctor a) b) c

theorem isConstN_constName (lenv : GlobalDeclarations) (kn : Kername) :
    IsConstN (constName lenv kn) := ⟨_, _, rfl⟩

theorem isWrapN_ctorWrapName (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    IsWrapN (ctorWrapName lenv ind c) := ⟨_, _, _, rfl⟩

theorem LiftedIn.not_const {a b : Nat} {n : Name} (h : LiftedIn a b n) : ¬ IsConstN n := by
  obtain ⟨k, -, -, e⟩ := h
  rintro ⟨i, s, rfl⟩
  rcases e with e | e <;> cases e

theorem LiftedIn.not_wrap {a b : Nat} {n : Name} (h : LiftedIn a b n) : ¬ IsWrapN n := by
  obtain ⟨k, -, -, e⟩ := h
  rintro ⟨x, y, z, rfl⟩
  rcases e with e | e <;> simp at e

theorem LiftedIn.ne_main {a b : Nat} {n : Name} (h : LiftedIn a b n) : n ≠ mainName := by
  obtain ⟨k, -, -, e⟩ := h
  rintro rfl
  rcases e with e | e <;> cases e

theorem LiftedIn.ne_box {a b : Nat} {n : Name} (h : LiftedIn a b n) : n ≠ boxName := by
  obtain ⟨k, -, -, e⟩ := h
  rintro rfl
  rcases e with e | e <;> cases e

theorem IsConstN.not_wrap {n : Name} (h : IsConstN n) : ¬ IsWrapN n := by
  obtain ⟨i, s, rfl⟩ := h
  rintro ⟨x, y, z, e⟩; cases e

theorem IsConstN.ne_main {n : Name} (h : IsConstN n) : n ≠ mainName := by
  obtain ⟨i, s, rfl⟩ := h
  intro e; simp [mainName] at e

theorem IsConstN.ne_box {n : Name} (h : IsConstN n) : n ≠ boxName := by
  obtain ⟨i, s, rfl⟩ := h
  intro e; simp [boxName] at e

theorem IsWrapN.ne_main {n : Name} (h : IsWrapN n) : n ≠ mainName := by
  obtain ⟨x, y, z, rfl⟩ := h
  intro e; cases e

theorem IsWrapN.ne_box {n : Name} (h : IsWrapN n) : n ≠ boxName := by
  obtain ⟨x, y, z, rfl⟩ := h
  intro e; cases e

theorem mainName_ne_boxName : mainName ≠ boxName := by decide

end LcnfProof.PassB.N
