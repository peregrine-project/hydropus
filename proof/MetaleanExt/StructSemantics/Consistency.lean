module

public import MetaleanExt.StructSemantics.EnvModel
public import Metalean.Builtin.Env

/-!
# Consistency of extensions of an environment that has a model

`Models.extend`: a model of `E₁` extends to every well-formed extension of `E₁` without axioms (an
opaque constant takes the value of a witness of its type). `Models.con`: an environment with a
model is consistent, since the value of `∀ p : Prop, p` is empty. `con_of_classical` is the
statement of `Metalean.consistency` (`SetSemantics/Consistency/Main.lean`) with a model of
`ClassicalEnv.E` as hypothesis.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

/-- An axiom entry (restated from `SetSemantics/Consistency/Extension.lean`). -/
inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

variable {M : StructModel.{w}} {Q : QuotModel M} {Ind : IndInterp M}

/-- A model extends along a well-formed extension without axioms. -/
theorem Models.extend {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {H₁ : HeadSem ζ₁ M}
    (hM : Models Q Ind E₁ H₁) (pre : E₁.as ⟶ E₂.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E₂) :
    ∃ H₂, Models Q Ind E₂ H₂ := by
  induction pre with
  | refl => exact ⟨_, hM⟩
  | @step ζ₂' sig _ E₂' entry pre' ih =>
    have hrest : pre'.Forall fun entry => ¬ IsAxiom entry := by cases hax; assumption
    have hnot : ¬ IsAxiom entry := by cases hax; assumption
    replace ih := ih hM hrest
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := ih hE'
    cases entry with
    | «axiom» t => exact absurd (.intro t) hnot
    | «opaque» t =>
      obtain ⟨e, he⟩ : ∃ e, E₂'[.nil] ⊢ e : t := by
        cases entryWF_of_snoc hE with | «opaque» he _ => exact ⟨_, he⟩
      exact ⟨_, .val (entry := .opaque t) (fun us => den E₂' M H us .nil e Fin.elim0) (by decide)
        hH fun us => (hH.soundness hE' us he .nil Fin.elim0 trivial).2⟩
    | «def» t e => exact ⟨_, .defn hH⟩
    | «inductive» I => exact ⟨_, .ind hH⟩
    | quot η => exact ⟨_, .quot hH⟩

/-- The value of `∀ p : Sort 0, p` is an empty semantic type, in every environment. -/
theorem falseTy_empty_env {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (H : HeadSem ζ M) {ℓ : Nat}
    (ν : Param ℓ → Nat) :
    IsEmpty (M.Elt (M.decode (den E M H ν .nil (.falseTy : Expr ζ ℓ 0) Fin.elim0))) := by
  have hok0 : E[(Ctx.nil : Ctx ζ ℓ 0 0)] ⊢ ok := .nil
  have hok : E[(Ctx.nil : Ctx ζ ℓ 0 0).snoc .prop] ⊢ ok := hok0.snoc ⟨_, .sortDF⟩
  have hvar : E[(Ctx.nil : Ctx ζ ℓ 0 0).snoc .prop] ⊢ .var (Fin.last 0) : .sort .zero :=
    .var .sortDF
  rw [Expr.falseTy, den_forallE_eq hE hok hvar, M.decode_tyVal]
  simp only [den_var, Fin.snoc_last, Expr.prop]
  rw [den_sort, decode_sortVal]
  change IsEmpty (M.Elt (M.piTy ⟨0 + 1, M.univ 0⟩ 0 fun x => M.decodeAt 0 (M.enc ⟨0 + 1, M.univ 0⟩ x)))
  refine ⟨fun y => ?_⟩
  let c : M.U 0 := M.propEquiv.symm ⟨False⟩
  have h := M.piEquiv _ _ y ((M.univEquiv 0).symm c)
  have hc : M.decodeAt 0 (M.enc ⟨0 + 1, M.univ 0⟩ ((M.univEquiv 0).symm c)) = c :=
    M.decodeAt_tyVal' 0 c
  rw [hc] at h
  have := (M.prop_nonempty_iff c).1 ⟨h⟩
  simp [c] at this

/-- **An environment with a model is consistent.** -/
theorem Models.con {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hM : Models Q Ind E H)
    (hE : EnvWF E) : E.Con := by
  intro h
  obtain ⟨e, he⟩ := h .falseTy (Expr.falseTy_isType E)
  obtain ⟨-, x, -⟩ := hM.soundness hE (fun _ : Param 0 => 0) he .nil Fin.elim0 trivial
  exact (falseTy_empty_env hE H _).false x

/-- The statement of `Metalean.consistency` (`SetSemantics/Consistency/Main.lean`): every
well-formed extension of `ClassicalEnv.E` without axioms is consistent. -/
def Con : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ (pre : ClassicalEnv.E.as ⟶ E.as),
    (pre.Forall fun entry => ¬ IsAxiom entry) → EnvWF E → E.Con

/-- **Consistency** from a model of `ClassicalEnv.E`. -/
theorem con_of_model {H : HeadSem ClassicalEnv.ζ M} (hM : Models Q Ind ClassicalEnv.E H) :
    Con := by
  intro ζ E pre hax hE
  obtain ⟨H₂, hM₂⟩ := hM.extend pre hax hE
  exact hM₂.con hE

end Metalean.StructSemantics
