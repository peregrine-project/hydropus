import LcnfProof.ProgModel.SlowLit
import EraseProof.MachineEnv.SlowD

/-!
# Equality of typed terms at some type

`Cv E Γ a b`: the relation that the checker `SlowC.conv` and the evaluator `SlowC.evalC` establish, with its congruence rules. The derivations need no computed
type: the inversion lemmas give the types of the parts.
-/

open Metalean Metalean.Checker.Slow

namespace EraseProof.ProgModel.SlowC

open EraseProof.ProgModel.SlowW

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- Two terms are equal at some type. -/
abbrev Cv (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e₁ e₂ : Expr ζ ℓ n) : Prop := ∃ t, E[Γ] ⊢ e₁ ≡ e₂ : t

section
variable {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b c t : Expr ζ ℓ n}

/-- The equality at a given type of the left side. -/
theorem Cv.at (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Cv E Γ a b) (ha : E[Γ] ⊢ a : t) : E[Γ] ⊢ a ≡ b : t :=
  have ⟨_, h⟩ := h
  Defeq.retype hE hΓ h ha

theorem Cv.symm (h : Cv E Γ a b) : Cv E Γ b a :=
  have ⟨_, h⟩ := h
  ⟨_, Defeq.symm h⟩

theorem Cv.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Cv E Γ a b) (h' : Cv E Γ b c) : Cv E Γ a c :=
  have ⟨_, h⟩ := h
  ⟨_, Defeq.trans h (h'.at hE hΓ h.right)⟩

/-- Weak head steps of a typed term. -/
theorem cv_of_red (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : ∃ t, E[Γ] ⊢ a : t) (h : E ⊢ a ⤳* b) : Cv E Γ a b :=
  have ⟨_, ha⟩ := ha
  ⟨_, WHRedS.defeq hE hΓ h ha⟩

theorem Cv.right (h : Cv E Γ a b) : ∃ t, E[Γ] ⊢ b : t :=
  have ⟨_, h⟩ := h
  ⟨_, Defeq.right h⟩

end

section
variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem cv_app (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {f a f₁ a₁ : Expr ζ ℓ n} (he : ∃ t, E[Γ] ⊢ .app f a : t) (hf : Cv E Γ f f₁)
    (ha : Cv E Γ a a₁) : Cv E Γ (.app f a) (.app f₁ a₁) := by
  have ⟨_, h⟩ := he
  have ⟨_, _, hfn, harg, _⟩ := h.app_inv
  have ⟨_, hty⟩ := hfn.regular
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
  have haeq := ha.at hE hΓ harg
  exact ⟨_, .appDF ht ht' (hf.at hE hΓ hfn) haeq (ht'.inst_congr haeq)⟩

theorem cv_ctor (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s c ls ps fds recFds fds₁ recFds₁}
    (he : ∃ t, E[Γ] ⊢ .ctor η s c ls ps fds recFds : t) (hfds' : ∀ f, Cv E Γ (fds f) (fds₁ f))
    (hrecFds' : ∀ f, Cv E Γ (recFds f) (recFds₁ f)) :
    Cv E Γ (.ctor η s c ls ps fds recFds) (.ctor η s c ls ps fds₁ recFds₁) := by
  have hl := have ⟨_, h⟩ := he; Defeq.ctor_typed hE h
  have hi := (hE.entryWF η).block
  have hfds := fun f => (hfds' f).at hE hΓ (hl.2.1 f)
  have hrecFds := fun f => (hrecFds' f).at hE hΓ (hl.2.2 f)
  exact ⟨_, .ctorDF hl.1 hfds hrecFds
    (fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hl.1 (fun g _ => hfds g))
    (fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hl.1 hfds).choose_spec)
    ((hE.entryWF η).ctorType s c hl.1 hfds)⟩

theorem cv_recr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s ls l ps ms mins is maj maj₁}
    (he : ∃ t, E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t) (hmaj' : Cv E Γ maj maj₁) :
    Cv E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps ms mins is maj₁) := by
  have il := have ⟨_, h⟩ := he; Defeq.recr_typed hE h
  have hmaj := hmaj'.at hE hΓ il.2.2.2.2.2
  exact ⟨_, .recrDF il.1 il.2.1 il.2.2.1 il.2.2.2.1 il.2.2.2.2.1 hmaj
    ((hE.entryWF η).block.motiveResult_congr hΓ il.2.1 il.2.2.1 il.2.2.2.2.1 hmaj)⟩

end

end EraseProof.ProgModel.SlowC
