module

public import MetaleanExt.StructSemantics.Axioms
public import MetaleanExt.StructSemantics.ExistenceQuot

/-!
# A model of `ClassicalEnv.E`, and consistency

`classical_model`: from a quotient model and an interpretation of inductive blocks under which
`Iff` and `Nonempty` mean what they say (`ClassicalInterp`), `ClassicalEnv.E` has a model; its
axioms `Quot.sound`, `propext`, `Classical.choice` take the values of `Axioms.lean`.
`consistency_of_interp` is then the statement of `Metalean.consistency`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

open ClassicalEnv

variable {M : StructModel.{w}}

/-- An interpretation of inductive blocks in which the blocks `Iff` and `Nonempty` are interpreted
by equivalence and by inhabitation. -/
structure ClassicalInterp (Ind : IndInterp M) : Prop where
  iffValid : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (η : Head ζ (.inductive Iff.sig)),
    EnvWF E → Ind.OK E H η → (E.get η).block = Iff.block → IffValid H η
  nonemptyValid : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
    (η : Head ζ (.inductive Nonempty.sig)),
    EnvWF E → Ind.OK E H η → (E.get η).block = Nonempty.block → NonemptyValid H η

variable {Q : QuotModel M} {Ind : IndInterp M}

/-- **A model of `ClassicalEnv.E`.** -/
theorem classical_model (CI : ClassicalInterp Ind) :
    ∃ H : HeadSem ClassicalEnv.ζ M, Models Q Ind ClassicalEnv.E H := by
  have m₁ : Models Q Ind env₁ _ := Models.nil.ind (I := Eq.block)
  have m₂ : Models Q Ind env₂ _ := m₁.quot
  have m₃ : Models Q Ind env₃ _ := m₂.ind (I := Iff.block)
  have m₄ : Models Q Ind env₄ _ := m₃.ind (I := Nonempty.block)
  have heq₄ : (env₄.get Head.here.there.there.there).block = Eq.block := by
    simp! [Env.get, Entry.block]
  have m₅ : Models Q Ind env₅ _ :=
    m₄.val (entry := .axiom (quotSoundType Head.here.there.there.there Head.here.there.there))
      (fun _ => none) (by decide) fun us =>
        (quotSound_valid wf₄ heq₄ ((m₄.ok wf₄).quot _)
          (Ind.eqValid _ wf₄ ((m₄.ok wf₄).ind _) heq₄) us).mem_none
  have heq₅ : (env₅.get Head.here.there.there.there.there).block = Eq.block := by
    simp! [Env.get, Entry.block]
  have hiff₅ : (env₅.get Head.here.there.there).block = Iff.block := by
    simp! [Env.get, Entry.block]
  have m₆ : Models Q Ind env₆ _ :=
    m₅.val (entry := .axiom (propextType Head.here.there.there.there.there Head.here.there.there))
      (fun _ => none) (by decide) fun us =>
        (propext_valid wf₅ heq₅ hiff₅ (Ind.eqValid _ wf₅ ((m₅.ok wf₅).ind _) heq₅)
          (CI.iffValid _ wf₅ ((m₅.ok wf₅).ind _) hiff₅) us).mem_none
  have hne₆ : (env₆.get Head.here.there.there).block = Nonempty.block := by
    simp! [Env.get, Entry.block]
  exact ⟨_, m₆.val (entry := .axiom (classicalChoiceType Head.here.there.there))
    (choiceVal env₆ M _ Head.here.there.there) (by decide) fun us =>
      choice_valid wf₆ hne₆ (CI.nonemptyValid _ wf₆ ((m₆.ok wf₆).ind _) hne₆) us⟩

/-- **Consistency**, in the form of `Metalean.consistency`, from a quotient model and an
interpretation of inductive blocks. -/
theorem consistency_of_interp (Q : QuotModel M) (Ind : IndInterp M) (CI : ClassicalInterp Ind) :
    Con := by
  obtain ⟨H, hM⟩ := classical_model (Q := Q) CI
  exact con_of_model hM

/-- **Consistency** from a strictly increasing sequence of inaccessibles and an interpretation of
inductive blocks in the model of the sequence. -/
theorem consistency_of_inaccessibles_interp (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (Ind : IndInterp (towerModel κ hm hi))
    (CI : ClassicalInterp Ind) : Con :=
  consistency_of_interp (towerQuot κ hm hi) Ind CI

end Metalean.StructSemantics
