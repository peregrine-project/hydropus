/-!
# Application structures

An application structure `A : AppStr` is a type `A.V` of (closed) values with a partial,
call-by-value application given as a result relation `A.app f a v` ("`f` applied to `a` returns
`v`"). Nothing is asked of `app`: it need not be deterministic, total or combinatory complete.

The assemblies over `A` (`Asm/Assembly.lean`) track their maps by finite sequences of realizers,
applied in turn (`appSeq`); the composition laws that they need are the laws of `appSeq` under
concatenation (`appSeq_nil`, `appSeq_cons`, `appSeq_append`, `appSeq_singleton`). With
combinatory completeness (a composition combinator `B` with `B g f · a ≃ g · (f · a)`) a sequence
could be replaced by one realizer; no instance of this development is shown to have one, and the
functor of `Asm/Assembly.lean` does not need it.

The combinatory laws are stated (`HasK`, `HasS`) for reference only.

This file imports nothing.
-/

universe u

/-- An application structure: values and a partial application, as a result relation. -/
structure AppStr where
  /-- The values. -/
  V : Type u
  /-- `app f a v`: `f` applied to `a` returns `v`. -/
  app : V → V → V → Prop

namespace AppStr

variable {A : AppStr.{u}}

/-- `appSeq rs a v`: the realizers `rs` applied in turn, the first one first, to `a` return `v`. -/
def appSeq (A : AppStr.{u}) : List A.V → A.V → A.V → Prop
  | [], a, v => v = a
  | r :: rs, a, v => ∃ w, A.app r a w ∧ appSeq A rs w v

@[simp] theorem appSeq_nil {a v : A.V} : A.appSeq [] a v ↔ v = a := Iff.rfl

@[simp] theorem appSeq_cons {r : A.V} {rs : List A.V} {a v : A.V} :
    A.appSeq (r :: rs) a v ↔ ∃ w, A.app r a w ∧ A.appSeq rs w v := Iff.rfl

theorem appSeq_singleton {r a v : A.V} : A.appSeq [r] a v ↔ A.app r a v := by
  simp only [appSeq_cons, appSeq_nil]
  exact ⟨fun ⟨w, h, e⟩ => e ▸ h, fun h => ⟨v, h, rfl⟩⟩

/-- **Composition law**: a concatenation of realizer sequences applies as its parts in turn. -/
theorem appSeq_append : ∀ {rs ss : List A.V} {a v : A.V},
    A.appSeq (rs ++ ss) a v ↔ ∃ w, A.appSeq rs a w ∧ A.appSeq ss w v
  | [], ss, a, v => by
    simp only [List.nil_append, appSeq_nil]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨w, e, h⟩ => e ▸ h⟩
  | r :: rs, ss, a, v => by
    simp only [List.cons_append, appSeq_cons]
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨w', h3, h4⟩ := appSeq_append.mp h2
      exact ⟨w', ⟨w, h1, h3⟩, h4⟩
    · rintro ⟨w', ⟨w, h1, h3⟩, h4⟩
      exact ⟨w, h1, appSeq_append.mpr ⟨w', h3, h4⟩⟩

/-- Application is deterministic. -/
def Det (A : AppStr.{u}) : Prop :=
  ∀ {f a v v' : A.V}, A.app f a v → A.app f a v' → v = v'

/-- A `K` combinator on the values satisfying `D` (for reference; not used). -/
def HasK (A : AppStr.{u}) (D : A.V → Prop) : Prop :=
  ∃ k, ∀ a b, D a → D b → ∃ ka, A.app k a ka ∧ A.app ka b a

/-- An `S` combinator on the values satisfying `D` (for reference; not used). -/
def HasS (A : AppStr.{u}) (D : A.V → Prop) : Prop :=
  ∃ s, ∀ f g a, D f → D g → D a →
    ∃ sf sfg, A.app s f sf ∧ A.app sf g sfg ∧
      ∀ v, A.app sfg a v ↔ ∃ fa ga, A.app f a fa ∧ A.app g a ga ∧ A.app fa ga v

theorem Det.appSeq (hA : A.Det) : ∀ {rs : List A.V} {a v v' : A.V},
    A.appSeq rs a v → A.appSeq rs a v' → v = v'
  | [], _, _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, _, ⟨_, h1, h2⟩, ⟨_, h1', h2'⟩ => by
    cases hA h1 h1'
    exact Det.appSeq hA h2 h2'

end AppStr
