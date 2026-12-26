module

public import MetaleanExt.StructSemantics.NonVacuity
public import Metalean.Builtin.Env

/-!
# A non-vacuous example

An environment extending the built-in axiom-free environment `env₄` (`Eq`, quotients, `Iff`,
`Nonempty`) by a mutual block `Mut` (two sorts in `Type`, each constructor taking the other
sort) and `Acc` (an indexed family of propositions with a recursive field over a telescope,
eliminating into every universe), with a proof of well-formedness, and its model in the tower with
soundness.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

open ClassicalEnv

namespace Mut

@[reducible] def ctorSig (s : Fin 2) : CtorSig 2 where
  nfields := 0
  nrecFields := 1
  recursiveArity := fun _ => 0
  recursiveTarget := fun _ => s.rev

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 2
  nindices _ := 0
  nctors _ := 1
  ctors s _ := ctorSig s

/-- `mutual inductive A : Type | mk : B → A` and `inductive B : Type | mk : A → B`. -/
@[reducible] def block {ζ : Sigs} : Inductive ζ sig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ _ := {
    ordinary := fun f => Fin.elim0 f
    recursive := fun _ => { tele := .nil, indices := fun i => Fin.elim0 i }
    targetIndices := fun i => Fin.elim0 i
  }

theorem wf {ζ : Sigs} (E : Env ζ) : InductiveWF E block where
  params := by exact .nil
  indices _ := by exact .nil
  ctors _ _ := {
    ordinary := fun f => Fin.elim0 f
    recursive := fun _ => ⟨by exact .nil, fun i => Fin.elim0 i⟩
    targetIndices := fun i => Fin.elim0 i
  }

end Mut

namespace Acc

@[reducible] def ctorSig : CtorSig 1 where
  nfields := 1
  nrecFields := 1
  recursiveArity := fun _ => 2
  recursiveTarget := fun _ => 0

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 2
  nsorts := 1
  nindices _ := 1
  nctors _ := 1
  ctors _ _ := ctorSig

/-- `Acc.{u} {α : Sort u} (r : α → α → Prop) : α → Prop | intro (x : α) (h : ∀ y, r y x → Acc r y)`. -/
@[reducible] def block {ζ : Sigs} : Inductive ζ sig where
  params := #t[.sort (.param ⟨0, by decide⟩), .forallE (.var ⟨0, by decide⟩) (.forallE (.var ⟨0, by decide⟩) .prop)]
  indices | ⟨0, _⟩ => #t[.var ⟨0, by simp⟩]
  level := .zero
  ctors | ⟨0, _⟩, ⟨0, _⟩ => {
    ordinary | ⟨0, _⟩ => ⟨.var ⟨0, by simp⟩, .param ⟨0, by decide⟩⟩
    recursive | ⟨0, _⟩ => {
      tele := #t[.var ⟨0, by simp⟩, .app (.app (.var ⟨1, by simp⟩) (.var ⟨3, by simp⟩)) (.var ⟨2, by simp⟩)]
      indices | ⟨0, _⟩ => .var ⟨3, by simp⟩ }
    targetIndices | ⟨0, _⟩ => .var ⟨2, by simp⟩
  }

theorem wf {ζ : Sigs} (E : Env ζ) : InductiveWF E block where
  params := .snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial,
    .forallEDF (.var .sortDF) (.forallEDF (.var .sortDF) .sortDF .sortDF)
      (.forallEDF (.var .sortDF) .sortDF .sortDF)⟩
  indices | ⟨0, _⟩ => .snoc .nil ⟨_, trivial, .var .sortDF⟩
  ctors | ⟨0, _⟩, ⟨0, _⟩ => {
    ordinary | ⟨0, _⟩ => ⟨.var .sortDF, Inductive.levelOK_of_zero _ rfl⟩
    recursive | ⟨0, _⟩ => ⟨by
        refine .snoc (.snoc .nil ⟨_, Inductive.imax_le_of_zero _ rfl, .var .sortDF⟩)
          ⟨.zero, Inductive.imax_le_of_zero _ rfl, ?_⟩
        refine .appDF (t := .var 0) (t' := .prop) (.var .sortDF) .sortDF ?_
          (.var (.var .sortDF)) .sortDF
        refine .appDF (t := .var 0) (t' := .forallE (.var 0) .prop) (.var .sortDF)
          (.forallEDF (.var .sortDF) .sortDF .sortDF) ?_ (.var (.var .sortDF))
          (.forallEDF (.var .sortDF) .sortDF .sortDF)
        exact .var (.forallEDF (.var .sortDF) (.forallEDF (.var .sortDF) .sortDF .sortDF)
          (.forallEDF (.var .sortDF) .sortDF .sortDF)),
      fun | ⟨0, _⟩ => .var (.var .sortDF)⟩
    targetIndices | ⟨0, _⟩ => .var (.var .sortDF)
  }

end Acc

/-- The example environment. -/
abbrev exEnv : Env ((sigs₄.snoc (.inductive Mut.sig)).snoc (.inductive Acc.sig)) :=
  (env₄.snoc (.inductive Mut.block)).snoc (.inductive Acc.block)

theorem exEnv_wf : EnvWF exEnv := .snoc (.snoc wf₄ (.inductive (Mut.wf _))) (.inductive (Acc.wf _))

variable (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **A model of the example environment**, no hypothesis besides the tower. -/
theorem models_exEnv : ∃ H, Models (towerQuot κ hm hi) (structInterp κ hm hi) exEnv H := by
  obtain ⟨H, hM⟩ := models_builtin κ hm hi
  exact ⟨_, (hM.ind (I := Mut.block)).ind (I := Acc.block)⟩

/-- **Soundness for the example environment.** -/
theorem soundness_exEnv :
    ∃ H : HeadSem _ (towerModel κ hm hi), ∀ {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat}
      {Γ : Ctx _ ℓ 0 n} {e₁ e₂ t : Expr _ ℓ n}, exEnv[Γ] ⊢ e₁ ≡ e₂ : t → exEnv[Γ] ⊢ ok →
      ∀ γ, CtxVal exEnv (towerModel κ hm hi) H ν Γ γ →
        den exEnv (towerModel κ hm hi) H ν Γ e₁ γ = den exEnv (towerModel κ hm hi) H ν Γ e₂ γ ∧
        (towerModel κ hm hi).Mem (den exEnv (towerModel κ hm hi) H ν Γ e₁ γ)
          ((towerModel κ hm hi).decode (den exEnv (towerModel κ hm hi) H ν Γ t γ)) := by
  obtain ⟨H, hM⟩ := models_exEnv κ hm hi
  exact ⟨H, fun ν _ _ _ _ _ h hΓ γ hγ => hM.soundness exEnv_wf ν h hΓ γ hγ⟩

end Metalean.StructSemantics
