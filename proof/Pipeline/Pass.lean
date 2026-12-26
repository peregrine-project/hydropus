/-!
# Compiler passes and their composition

A language (`Lang`) has programs, values, a big-step evaluation relation `Eval p v` (the program
`p` evaluates to `v`), a set of allowed failures `Fails p` (the run of `p` ends in a failure
that a refinement statement admits, such as an exhausted heap; empty by default) and a set of
diverging programs `Diverges p` (for an interpreter with fuel: every run is out of fuel; empty by
default).

A pass (`Pass L₁ L₂`) has a compiler `compile`, a Boolean check `check` on the source program, a
value relation `Rel p v w` (indexed by the source program `p`, since the relation of an instance
may read the program's environment) and its correctness: a successful compilation of a program
that passes the check carries every result of the source to a related result of the target.

`Pass.comp` composes two passes; the composite check is `check₁ p && check₂ q` on the
intermediate program `q` (`comp_correct`). `PassR` is the refinement form, in which the target
may end in an allowed failure.

This file imports nothing beyond Lean's prelude.
-/

namespace Pipeline

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- A language: programs, values, a big-step evaluation relation and the allowed failures. -/
structure Lang where
  /-- Programs. -/
  Prog : Type u₁
  /-- Values. -/
  Val : Type v₁
  /-- `Eval p v`: the program `p` evaluates to the value `v`. -/
  Eval : Prog → Val → Prop
  /-- `Fails p`: the run of `p` ends in an allowed failure (a refinement admits it). -/
  Fails : Prog → Prop := fun _ => False
  /-- `Diverges p`: the run of `p` does not end (empty by default). -/
  Diverges : Prog → Prop := fun _ => False
  /-- `OutOfFuel p n`: the run of `p` with fuel `n` is out of fuel (for an interpreter with fuel;
  empty by default). -/
  OutOfFuel : Prog → Nat → Prop := fun _ _ => False

/-! ## Generic composition of compilers, checks and relations -/

/-- Sequential composition of two compilers. -/
def compileComp {P₁ : Type u₁} {P₂ : Type u₂} {P₃ : Type u₃} {E₁ E₂ : Type}
    (c₁ : P₁ → Except E₁ P₂) (c₂ : P₂ → Except E₂ P₃) (p : P₁) : Except (E₁ ⊕ E₂) P₃ :=
  match c₁ p with
  | .error e => .error (.inl e)
  | .ok q => match c₂ q with
    | .error e => .error (.inr e)
    | .ok r => .ok r

/-- The check of a composite: `check₁ p && check₂ q` on the intermediate program `q` (`false` when
the first compiler fails, in which case the composite compiler fails as well). -/
def checkComp {P₁ : Type u₁} {P₂ : Type u₂} {E₁ : Type} (c₁ : P₁ → Except E₁ P₂)
    (k₁ : P₁ → Bool) (k₂ : P₂ → Bool) (p : P₁) : Bool :=
  match c₁ p with
  | .error _ => false
  | .ok q => k₁ p && k₂ q

/-- The relation of a composite: related through an intermediate value of the intermediate
program. -/
def relComp {P₁ : Type u₁} {P₂ : Type u₂} {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type v₃}
    {E₁ : Type} (c₁ : P₁ → Except E₁ P₂) (R₁ : P₁ → V₁ → V₂ → Prop) (R₂ : P₂ → V₂ → V₃ → Prop)
    (p : P₁) (v : V₁) (w : V₃) : Prop :=
  ∃ q u, c₁ p = .ok q ∧ R₁ p v u ∧ R₂ q u w

theorem compileComp_ok {P₁ : Type u₁} {P₂ : Type u₂} {P₃ : Type u₃} {E₁ E₂ : Type}
    {c₁ : P₁ → Except E₁ P₂} {c₂ : P₂ → Except E₂ P₃} {p : P₁} {r : P₃} :
    compileComp c₁ c₂ p = .ok r ↔ ∃ q, c₁ p = .ok q ∧ c₂ q = .ok r := by
  unfold compileComp
  cases h₁ : c₁ p with
  | error e => simp
  | ok q =>
    cases h₂ : c₂ q with
    | error e => simp [h₂]
    | ok r' => simp [h₂]

theorem checkComp_eq {P₁ : Type u₁} {P₂ : Type u₂} {E₁ : Type} {c₁ : P₁ → Except E₁ P₂}
    {k₁ : P₁ → Bool} {k₂ : P₂ → Bool} {p : P₁} {q : P₂} (h : c₁ p = .ok q) :
    checkComp c₁ k₁ k₂ p = (k₁ p && k₂ q) := by
  simp [checkComp, h]

/-- A compiler pass from `L₁` to `L₂` with its correctness. -/
structure Pass (L₁ : Lang.{u₁, v₁}) (L₂ : Lang.{u₂, v₂}) where
  /-- The errors of the compiler. -/
  Err : Type
  /-- The compiler. -/
  compile : L₁.Prog → Except Err L₂.Prog
  /-- The Boolean check on the source program. -/
  check : L₁.Prog → Bool
  /-- The value relation, indexed by the source program. -/
  Rel : L₁.Prog → L₁.Val → L₂.Val → Prop
  /-- Correctness. -/
  correct : ∀ {p : L₁.Prog} {q : L₂.Prog} {v : L₁.Val}, check p = true → compile p = .ok q →
    L₁.Eval p v → ∃ w, L₂.Eval q w ∧ Rel p v w

namespace Pass

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}

/-! ## Composition -/

/-- **Correctness of the composite.** -/
theorem comp_correct (A : Pass L₁ L₂) (B : Pass L₂ L₃) {p : L₁.Prog} {r : L₃.Prog}
    {v : L₁.Val} (hc : checkComp A.compile A.check B.check p = true)
    (hr : compileComp A.compile B.compile p = .ok r) (hv : L₁.Eval p v) :
    ∃ w, L₃.Eval r w ∧ relComp A.compile A.Rel B.Rel p v w := by
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  rw [checkComp_eq hq, Bool.and_eq_true] at hc
  obtain ⟨u, hu, hAu⟩ := A.correct hc.1 hq hv
  obtain ⟨w, hw, hBw⟩ := B.correct hc.2 hr' hu
  exact ⟨w, hw, q, u, hq, hAu, hBw⟩

/-- The composite pass. -/
def comp (A : Pass L₁ L₂) (B : Pass L₂ L₃) : Pass L₁ L₃ where
  Err := A.Err ⊕ B.Err
  compile := compileComp A.compile B.compile
  check := checkComp A.compile A.check B.check
  Rel := relComp A.compile A.Rel B.Rel
  correct := comp_correct A B

@[inherit_doc] infixr:60 " ≫ₚ " => Pass.comp

theorem comp_compile_ok {A : Pass L₁ L₂} {B : Pass L₂ L₃} {p : L₁.Prog} {r : L₃.Prog} :
    (A.comp B).compile p = .ok r ↔ ∃ q, A.compile p = .ok q ∧ B.compile q = .ok r :=
  compileComp_ok

theorem comp_check {A : Pass L₁ L₂} {B : Pass L₂ L₃} {p : L₁.Prog} {q : L₂.Prog}
    (h : A.compile p = .ok q) : (A.comp B).check p = (A.check p && B.check q) :=
  checkComp_eq h

/-- The composite of the checks from the checks of both passes. -/
theorem comp_check_of {A : Pass L₁ L₂} {B : Pass L₂ L₃} {p : L₁.Prog} {q : L₂.Prog}
    (h : A.compile p = .ok q) (h₁ : A.check p = true) (h₂ : B.check q = true) :
    (A.comp B).check p = true := by
  rw [comp_check h, h₁, h₂]; rfl

/-! ## Graphs of functions -/

/-- When both relations are graphs of functions (from source values to target values), the
relation of the composite is the graph of the composite function, at the intermediate program
that the first compiler produces. -/
theorem comp_rel_graph {A : Pass L₁ L₂} {B : Pass L₂ L₃} (f : L₁.Prog → L₁.Val → L₂.Val)
    (g : L₂.Prog → L₂.Val → L₃.Val) (hA : ∀ p v u, A.Rel p v u ↔ u = f p v)
    (hB : ∀ q u w, B.Rel q u w ↔ w = g q u) {p : L₁.Prog} {q : L₂.Prog}
    (hq : A.compile p = .ok q) (v : L₁.Val) (w : L₃.Val) :
    (A.comp B).Rel p v w ↔ w = g q (f p v) := by
  show relComp A.compile A.Rel B.Rel p v w ↔ _
  constructor
  · rintro ⟨q', u, hq', hu, hw⟩
    rw [hq] at hq'
    cases hq'
    rw [(hA _ _ _).mp hu] at hw
    exact (hB _ _ _).mp hw
  · intro hw
    exact ⟨q, f p v, hq, (hA _ _ _).mpr rfl, (hB _ _ _).mpr hw⟩

/-- When both relations are graphs of read-back functions (from target values to source values:
`Rel p v w ↔ rb p w = v`), the relation of the composite is the graph of the composite
read-back. -/
theorem comp_rel_readBack {A : Pass L₁ L₂} {B : Pass L₂ L₃} (rb₁ : L₁.Prog → L₂.Val → L₁.Val)
    (rb₂ : L₂.Prog → L₃.Val → L₂.Val) (hA : ∀ p v u, A.Rel p v u ↔ rb₁ p u = v)
    (hB : ∀ q u w, B.Rel q u w ↔ rb₂ q w = u) {p : L₁.Prog} {q : L₂.Prog}
    (hq : A.compile p = .ok q) (v : L₁.Val) (w : L₃.Val) :
    (A.comp B).Rel p v w ↔ rb₁ p (rb₂ q w) = v := by
  show relComp A.compile A.Rel B.Rel p v w ↔ _
  constructor
  · rintro ⟨q', u, hq', hu, hw⟩
    rw [hq] at hq'
    cases hq'
    rw [(hB _ _ _).mp hw]
    exact (hA _ _ _).mp hu
  · intro hv
    exact ⟨q, rb₂ q w, hq, (hA _ _ _).mpr hv, (hB _ _ _).mpr rfl⟩

/-- First-order corollary of `comp_correct` with forward graphs. -/
theorem comp_correct_graph {A : Pass L₁ L₂} {B : Pass L₂ L₃} (f : L₁.Prog → L₁.Val → L₂.Val)
    (g : L₂.Prog → L₂.Val → L₃.Val) (hA : ∀ p v u, A.Rel p v u ↔ u = f p v)
    (hB : ∀ q u w, B.Rel q u w ↔ w = g q u) {p : L₁.Prog} {q : L₂.Prog} {r : L₃.Prog}
    {v : L₁.Val} (hq : A.compile p = .ok q) (hr : B.compile q = .ok r)
    (h₁ : A.check p = true) (h₂ : B.check q = true) (hv : L₁.Eval p v) :
    L₃.Eval r (g q (f p v)) := by
  obtain ⟨w, hw, hR⟩ := (A.comp B).correct (comp_check_of hq h₁ h₂)
    (comp_compile_ok.mpr ⟨q, hq, hr⟩) hv
  rwa [(comp_rel_graph f g hA hB hq v w).mp hR] at hw

/-! ## Divergence -/

/-- The pass carries diverging source programs to diverging target programs. -/
def DivPres (A : Pass L₁ L₂) : Prop :=
  ∀ {p : L₁.Prog} {q : L₂.Prog}, A.check p = true → A.compile p = .ok q → L₁.Diverges p →
    L₂.Diverges q

/-- **Divergence preservation of the composite.** -/
theorem comp_divPres {A : Pass L₁ L₂} {B : Pass L₂ L₃} (hA : A.DivPres) (hB : B.DivPres) :
    (A.comp B).DivPres := by
  intro p r hc hr hd
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  have hc' : checkComp A.compile A.check B.check p = true := hc
  rw [checkComp_eq hq, Bool.and_eq_true] at hc'
  exact hB hc'.2 hr' (hA hc'.1 hq hd)

/-- **The fuel bound of a pass**: a successful compilation of a checked program carries a source
run out of fuel at `f p n` to a target run out of fuel at `n`. -/
def FuelBound (A : Pass L₁ L₂) (f : L₁.Prog → Nat → Nat) : Prop :=
  ∀ {p : L₁.Prog} {q : L₂.Prog} (n : Nat), A.check p = true → A.compile p = .ok q →
    L₁.OutOfFuel p (f p n) → L₂.OutOfFuel q n

/-- The bound of a composite: the first pass's bound at the second pass's bound on the
intermediate program. -/
def compBound (A : Pass L₁ L₂) (f : L₁.Prog → Nat → Nat) (g : L₂.Prog → Nat → Nat)
    (p : L₁.Prog) (n : Nat) : Nat :=
  match A.compile p with
  | .ok q => f p (g q n)
  | .error _ => 0

/-- **Fuel bounds compose.** -/
theorem comp_fuelBound {A : Pass L₁ L₂} {B : Pass L₂ L₃} {f : L₁.Prog → Nat → Nat}
    {g : L₂.Prog → Nat → Nat} (hA : A.FuelBound f) (hB : B.FuelBound g) :
    (A.comp B).FuelBound (compBound A f g) := by
  intro p r n hc hr ho
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  have hc' : checkComp A.compile A.check B.check p = true := hc
  rw [checkComp_eq hq, Bool.and_eq_true] at hc'
  have ho' : L₁.OutOfFuel p (f p (g q n)) := by
    unfold compBound at ho
    rw [hq] at ho
    exact ho
  exact hB n hc'.2 hr' (hA (g q n) hc'.1 hq ho')

/-- A fuel bound gives divergence preservation in languages whose diverging programs are those
out of fuel at every fuel. -/
theorem divPres_of_fuelBound {A : Pass L₁ L₂} {f : L₁.Prog → Nat → Nat} (hA : A.FuelBound f)
    (h₁ : ∀ p, L₁.Diverges p → ∀ n, L₁.OutOfFuel p n)
    (h₂ : ∀ q, (∀ n, L₂.OutOfFuel q n) → L₂.Diverges q) : A.DivPres :=
  fun hc hq hd => h₂ _ fun n => hA n hc hq (h₁ _ hd _)

/-! ## Identity -/

/-- The identity pass. -/
def id (L : Lang.{u₁, v₁}) : Pass L L where
  Err := Empty
  compile := .ok
  check := fun _ => true
  Rel := fun _ v w => w = v
  correct := by
    intro p q v _ hq hv
    cases hq
    exact ⟨v, hv, rfl⟩

theorem id_divPres (L : Lang.{u₁, v₁}) : (Pass.id L).DivPres := by
  intro p q _ hq hd
  cases hq
  exact hd

end Pass

/-! ## Refinement -/

/-- A compiler pass in refinement form: the target run of a successful compilation either ends in
a value related to the source value or in an allowed failure of the target language. -/
structure PassR (L₁ : Lang.{u₁, v₁}) (L₂ : Lang.{u₂, v₂}) where
  /-- The errors of the compiler. -/
  Err : Type
  /-- The compiler. -/
  compile : L₁.Prog → Except Err L₂.Prog
  /-- The Boolean check on the source program. -/
  check : L₁.Prog → Bool
  /-- The value relation, indexed by the source program. -/
  Rel : L₁.Prog → L₁.Val → L₂.Val → Prop
  /-- Correctness up to the allowed failures of the target. -/
  correct : ∀ {p : L₁.Prog} {q : L₂.Prog} {v : L₁.Val}, check p = true → compile p = .ok q →
    L₁.Eval p v → (∃ w, L₂.Eval q w ∧ Rel p v w) ∨ L₂.Fails q

namespace PassR

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}

/-- The pass carries the allowed failures of its source program to allowed failures of its
target program. -/
def FailPres (A : PassR L₁ L₂) : Prop :=
  ∀ {p : L₁.Prog} {q : L₂.Prog}, A.check p = true → A.compile p = .ok q → L₁.Fails p → L₂.Fails q

/-- **Correctness of the composite refinement**, when the second pass preserves allowed
failures. -/
theorem comp_correct (A : PassR L₁ L₂) (B : PassR L₂ L₃) (hB : B.FailPres) {p : L₁.Prog}
    {r : L₃.Prog} {v : L₁.Val} (hc : checkComp A.compile A.check B.check p = true)
    (hr : compileComp A.compile B.compile p = .ok r) (hv : L₁.Eval p v) :
    (∃ w, L₃.Eval r w ∧ relComp A.compile A.Rel B.Rel p v w) ∨ L₃.Fails r := by
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  rw [checkComp_eq hq, Bool.and_eq_true] at hc
  rcases A.correct hc.1 hq hv with ⟨u, hu, hAu⟩ | hf
  · rcases B.correct hc.2 hr' hu with ⟨w, hw, hBw⟩ | hf'
    · exact .inl ⟨w, hw, q, u, hq, hAu, hBw⟩
    · exact .inr hf'
  · exact .inr (hB hc.2 hr' hf)

/-- The composite refinement pass. -/
def comp (A : PassR L₁ L₂) (B : PassR L₂ L₃) (hB : B.FailPres) : PassR L₁ L₃ where
  Err := A.Err ⊕ B.Err
  compile := compileComp A.compile B.compile
  check := checkComp A.compile A.check B.check
  Rel := relComp A.compile A.Rel B.Rel
  correct := comp_correct A B hB

/-- The refinement pass carries diverging sources to diverging targets. -/
def DivPres (A : PassR L₁ L₂) : Prop :=
  ∀ {p : L₁.Prog} {q : L₂.Prog}, A.check p = true → A.compile p = .ok q → L₁.Diverges p →
    L₂.Diverges q

theorem comp_divPres {A : PassR L₁ L₂} {B : PassR L₂ L₃} (hB : B.FailPres) (hA : A.DivPres)
    (hB' : B.DivPres) : (A.comp B hB).DivPres := by
  intro p r hc hr hd
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  have hc' : checkComp A.compile A.check B.check p = true := hc
  rw [checkComp_eq hq, Bool.and_eq_true] at hc'
  exact hB' hc'.2 hr' (hA hc'.1 hq hd)

/-- The composite preserves allowed failures when both passes do. -/
theorem comp_failPres {A : PassR L₁ L₂} {B : PassR L₂ L₃} (hA : A.FailPres) (hB : B.FailPres) :
    (A.comp B hB).FailPres := by
  intro p r hc hr hf
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  have hc' : checkComp A.compile A.check B.check p = true := hc
  rw [checkComp_eq hq, Bool.and_eq_true] at hc'
  exact hB hc'.2 hr' (hA hc'.1 hq hf)

end PassR

namespace Pass

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}

/-- **Embedding** of a pass into the refinement form: the target never ends in a failure the
statement needs. -/
def toR (A : Pass L₁ L₂) : PassR L₁ L₂ where
  Err := A.Err
  compile := A.compile
  check := A.check
  Rel := A.Rel
  correct := fun hc hq hv => .inl (A.correct hc hq hv)

theorem toR_correct (A : Pass L₁ L₂) {p : L₁.Prog} {q : L₂.Prog} {v : L₁.Val}
    (hc : A.toR.check p = true) (hq : A.toR.compile p = .ok q) (hv : L₁.Eval p v) :
    ∃ w, L₂.Eval q w ∧ A.toR.Rel p v w :=
  A.correct hc hq hv

/-- The embedding of a pass whose source has no allowed failure preserves allowed failures. -/
theorem toR_failPres (A : Pass L₁ L₂) (h : ∀ p, ¬ L₁.Fails p) : A.toR.FailPres :=
  fun _ _ hf => absurd hf (h _)

/-- The embedding of a pass that carries allowed failures to allowed failures. -/
theorem toR_failPres_of (A : Pass L₁ L₂)
    (h : ∀ {p q}, A.check p = true → A.compile p = .ok q → L₁.Fails p → L₂.Fails q) :
    A.toR.FailPres :=
  h

/-- The embedding commutes with composition (same compiler, check and relation). -/
theorem toR_comp (A : Pass L₁ L₂) (B : Pass L₂ L₃) (hB : B.toR.FailPres) :
    (A.comp B).toR.compile = (A.toR.comp B.toR hB).compile ∧
      (A.comp B).toR.check = (A.toR.comp B.toR hB).check ∧
      (A.comp B).toR.Rel = (A.toR.comp B.toR hB).Rel :=
  ⟨rfl, rfl, rfl⟩

theorem toR_divPres {A : Pass L₁ L₂} (h : A.DivPres) : A.toR.DivPres := h

/-- An exact pass followed by a refinement pass, with no condition. -/
def compR (A : Pass L₁ L₂) (B : PassR L₂ L₃) : PassR L₁ L₃ where
  Err := A.Err ⊕ B.Err
  compile := compileComp A.compile B.compile
  check := checkComp A.compile A.check B.check
  Rel := relComp A.compile A.Rel B.Rel
  correct := by
    intro p r v hc hr hv
    obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
    rw [checkComp_eq hq, Bool.and_eq_true] at hc
    obtain ⟨u, hu, hAu⟩ := A.correct hc.1 hq hv
    rcases B.correct hc.2 hr' hu with ⟨w, hw, hBw⟩ | hf
    · exact .inl ⟨w, hw, q, u, hq, hAu, hBw⟩
    · exact .inr hf

end Pass

end Pipeline
