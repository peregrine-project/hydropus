import Pipeline.Pass

/-!
# Passes with invariants

`PassI L₁ L₂` is a compiler pass with a precondition `pre` on its source programs, a
postcondition `post` on its target programs, the invariant theorem `wf : pre p → compile p = .ok q
→ post q` and the correctness theorem `correct : pre p → compile p = .ok q → Eval₁ p v → ∃ w,
Eval₂ q w ∧ Rel p v w`. Two passes compose when the postcondition of the first implies the
precondition of the second (`PassI.comp`); the composite's precondition is the first pass's and its
postcondition the second pass's, so the hypotheses of a composed theorem are the precondition of
the first pass only.

Counterparts: CertiRocq's `correct_rel Pre Post Rel` (the conjunction of `preserves_fv`-style
invariant preservation and the simulation of `LambdaANF/toplevel_theorems.v:884`) and its vertical
composition `correct_rel_compose` (`:901`); MetaRocq's `Transform.t` (`common/theories/Transform.v`:
MetaRocq's fields `pre`, `post`, `correctness : pre p → post (transform p)` and `obseq`), whose
composition, MetaRocq's `Transform.compose`, asks the postcondition of the first to imply the
precondition of the second.

A `Pass` (`Pipeline/Pass.lean`) has a Boolean check on the source in place of the precondition and
no postcondition.
-/

namespace Pipeline

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- A compiler pass from `L₁` to `L₂` with a precondition, a postcondition, the invariant theorem
`wf` and the correctness theorem `correct`. Counterpart: CertiRocq `correct_rel Pre Post Rel`
(`LambdaANF/toplevel_theorems.v:884`); MetaRocq `Transform.t` (`pre`, `post`, `correctness`). -/
structure PassI (L₁ : Lang.{u₁, v₁}) (L₂ : Lang.{u₂, v₂}) where
  /-- The errors of the compiler. -/
  Err : Type
  /-- The compiler. -/
  compile : L₁.Prog → Except Err L₂.Prog
  /-- The precondition on the source program. -/
  pre : L₁.Prog → Prop
  /-- The postcondition on the target program. -/
  post : L₂.Prog → Prop
  /-- The value relation, indexed by the source program. -/
  Rel : L₁.Prog → L₁.Val → L₂.Val → Prop
  /-- The invariant: a successful compilation of a program satisfying `pre` satisfies `post`. -/
  wf : ∀ {p : L₁.Prog} {q : L₂.Prog}, pre p → compile p = .ok q → post q
  /-- Correctness. -/
  correct : ∀ {p : L₁.Prog} {q : L₂.Prog} {v : L₁.Val}, pre p → compile p = .ok q →
    L₁.Eval p v → ∃ w, L₂.Eval q w ∧ Rel p v w

namespace PassI

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}

/-- **Correctness of the composite** (`correct_rel_compose`, CertiRocq
`LambdaANF/toplevel_theorems.v:901`): the precondition of the first pass, the postcondition of the
first implying the precondition of the second. -/
theorem comp_correct (A : PassI L₁ L₂) (B : PassI L₂ L₃) (h : ∀ q, A.post q → B.pre q)
    {p : L₁.Prog} {r : L₃.Prog} {v : L₁.Val} (hp : A.pre p)
    (hr : compileComp A.compile B.compile p = .ok r) (hv : L₁.Eval p v) :
    ∃ w, L₃.Eval r w ∧ relComp A.compile A.Rel B.Rel p v w := by
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  obtain ⟨u, hu, hAu⟩ := A.correct hp hq hv
  obtain ⟨w, hw, hBw⟩ := B.correct (h q (A.wf hp hq)) hr' hu
  exact ⟨w, hw, q, u, hq, hAu, hBw⟩

/-- **The invariant of the composite.** -/
theorem comp_wf (A : PassI L₁ L₂) (B : PassI L₂ L₃) (h : ∀ q, A.post q → B.pre q)
    {p : L₁.Prog} {r : L₃.Prog} (hp : A.pre p) (hr : compileComp A.compile B.compile p = .ok r) :
    B.post r := by
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  exact B.wf (h q (A.wf hp hq)) hr'

/-- The composite pass: precondition of `A`, postcondition of `B`. Counterpart: MetaRocq
`Transform.compose`, CertiRocq `correct_rel_compose`. -/
def comp (A : PassI L₁ L₂) (B : PassI L₂ L₃) (h : ∀ q, A.post q → B.pre q) : PassI L₁ L₃ where
  Err := A.Err ⊕ B.Err
  compile := compileComp A.compile B.compile
  pre := A.pre
  post := B.post
  Rel := relComp A.compile A.Rel B.Rel
  wf := comp_wf A B h
  correct := comp_correct A B h

theorem comp_compile_ok {A : PassI L₁ L₂} {B : PassI L₂ L₃} {h : ∀ q, A.post q → B.pre q}
    {p : L₁.Prog} {r : L₃.Prog} :
    (A.comp B h).compile p = .ok r ↔ ∃ q, A.compile p = .ok q ∧ B.compile q = .ok r :=
  compileComp_ok

/-- Strengthening the precondition. -/
def restrict (A : PassI L₁ L₂) (P : L₁.Prog → Prop) (h : ∀ p, P p → A.pre p) : PassI L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre := P
  post := A.post
  Rel := A.Rel
  wf := fun hp hq => A.wf (h _ hp) hq
  correct := fun hp hq hv => A.correct (h _ hp) hq hv

/-- Weakening the postcondition. -/
def weaken (A : PassI L₁ L₂) (Q : L₂.Prog → Prop) (h : ∀ q, A.post q → Q q) : PassI L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre := A.pre
  post := Q
  Rel := A.Rel
  wf := fun hp hq => h _ (A.wf hp hq)
  correct := A.correct

/-- The identity pass, with `pre = post = P`. -/
def id (L : Lang.{u₁, v₁}) (P : L.Prog → Prop) : PassI L L where
  Err := Empty
  compile := .ok
  pre := P
  post := P
  Rel := fun _ v w => w = v
  wf := by
    intro p q hp hq
    cases hq
    exact hp
  correct := by
    intro p q v _ hq hv
    cases hq
    exact ⟨v, hv, rfl⟩

/-- Forgetting the postcondition: the pass as a `Pass` whose check implies the precondition. -/
def toPass (A : PassI L₁ L₂) (check : L₁.Prog → Bool) (h : ∀ p, check p = true → A.pre p) :
    Pass L₁ L₂ where
  Err := A.Err
  compile := A.compile
  check := check
  Rel := A.Rel
  correct := fun hc hq hv => A.correct (h _ hc) hq hv

end PassI

namespace Pass

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}}

/-- **The embedding of a pass with a Boolean check**: `pre p := check p = true`, `post := True`.
Counterpart: none (the migration form; CertiRocq's and MetaRocq's passes have invariants). -/
def ofCheck (A : Pass L₁ L₂) : PassI L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre p := A.check p = true
  post _ := True
  Rel := A.Rel
  wf := fun _ _ => trivial
  correct := A.correct

theorem ofCheck_toPass (A : Pass L₁ L₂) :
    (A.ofCheck.toPass A.check fun _ h => h).compile = A.compile ∧
      (A.ofCheck.toPass A.check fun _ h => h).check = A.check ∧
      (A.ofCheck.toPass A.check fun _ h => h).Rel = A.Rel :=
  ⟨rfl, rfl, rfl⟩

/-- A pass with an invariant from a pass with a Boolean check: a precondition that implies the
check and an invariant theorem. -/
def withInv (A : Pass L₁ L₂) (pre : L₁.Prog → Prop) (post : L₂.Prog → Prop)
    (hc : ∀ p, pre p → A.check p = true)
    (wf : ∀ {p : L₁.Prog} {q : L₂.Prog}, pre p → A.compile p = .ok q → post q) : PassI L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre := pre
  post := post
  Rel := A.Rel
  wf := wf
  correct := fun hp hq hv => A.correct (hc _ hp) hq hv

end Pass

/-! ## Refinement -/

/-- A pass with invariants in refinement form: the target run either ends in a related value or in
an allowed failure of the target language (`PassR` with `pre`, `post`, `wf`). -/
structure PassIR (L₁ : Lang.{u₁, v₁}) (L₂ : Lang.{u₂, v₂}) where
  /-- The errors of the compiler. -/
  Err : Type
  /-- The compiler. -/
  compile : L₁.Prog → Except Err L₂.Prog
  /-- The precondition on the source program. -/
  pre : L₁.Prog → Prop
  /-- The postcondition on the target program. -/
  post : L₂.Prog → Prop
  /-- The value relation, indexed by the source program. -/
  Rel : L₁.Prog → L₁.Val → L₂.Val → Prop
  /-- The invariant. -/
  wf : ∀ {p : L₁.Prog} {q : L₂.Prog}, pre p → compile p = .ok q → post q
  /-- Correctness up to the allowed failures of the target. -/
  correct : ∀ {p : L₁.Prog} {q : L₂.Prog} {v : L₁.Val}, pre p → compile p = .ok q →
    L₁.Eval p v → (∃ w, L₂.Eval q w ∧ Rel p v w) ∨ L₂.Fails q

namespace PassR

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}}

/-- The embedding of a refinement pass with a Boolean check: `pre p := check p = true`,
`post := True`. -/
def ofCheck (A : PassR L₁ L₂) : PassIR L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre p := A.check p = true
  post _ := True
  Rel := A.Rel
  wf := fun _ _ => trivial
  correct := A.correct

end PassR

namespace PassI

variable {L₁ : Lang.{u₁, v₁}} {L₂ : Lang.{u₂, v₂}} {L₃ : Lang.{u₃, v₃}}

/-- **An exact pass followed by a refinement pass.** -/
theorem compR_correct (A : PassI L₁ L₂) (B : PassIR L₂ L₃) (h : ∀ q, A.post q → B.pre q)
    {p : L₁.Prog} {r : L₃.Prog} {v : L₁.Val} (hp : A.pre p)
    (hr : compileComp A.compile B.compile p = .ok r) (hv : L₁.Eval p v) :
    (∃ w, L₃.Eval r w ∧ relComp A.compile A.Rel B.Rel p v w) ∨ L₃.Fails r := by
  obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
  obtain ⟨u, hu, hAu⟩ := A.correct hp hq hv
  rcases B.correct (h q (A.wf hp hq)) hr' hu with ⟨w, hw, hBw⟩ | hf
  · exact .inl ⟨w, hw, q, u, hq, hAu, hBw⟩
  · exact .inr hf

/-- The composite of an exact pass and a refinement pass. -/
def compR (A : PassI L₁ L₂) (B : PassIR L₂ L₃) (h : ∀ q, A.post q → B.pre q) : PassIR L₁ L₃ where
  Err := A.Err ⊕ B.Err
  compile := compileComp A.compile B.compile
  pre := A.pre
  post := B.post
  Rel := relComp A.compile A.Rel B.Rel
  wf := by
    intro p r hp hr
    obtain ⟨q, hq, hr'⟩ := compileComp_ok.mp hr
    exact B.wf (h q (A.wf hp hq)) hr'
  correct := compR_correct A B h

/-- The embedding of an exact pass into the refinement form. -/
def toR (A : PassI L₁ L₂) : PassIR L₁ L₂ where
  Err := A.Err
  compile := A.compile
  pre := A.pre
  post := A.post
  Rel := A.Rel
  wf := A.wf
  correct := fun hp hq hv => .inl (A.correct hp hq hv)

end PassI

end Pipeline
