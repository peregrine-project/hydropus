module

public import Metalean.Typing.Substitution
public import Metalean.Typing.Inversion
public import Metalean.Typing.Inductive
public import Metalean.Syntax.Inductive.Iota
import Metalean.Typing.Telescope
import Metalean.Syntax.Substitution

/-!
# Lemmas of the earlier kernel used by the structural semantics

Upstream states the lifting of a well-formed substitution for the substitution equality
`SubstEq` (`SubstEq.lift`, `SubstEq.liftN`); a well-formed substitution is `SubstEq σ σ`
(`SubstWF`). The forms below restate them for `SubstWF`, under the names the structural
semantics uses. `Defeq.ind_inv`, the inversion of a typing of an inductive type, is removed
upstream (which keeps `Defeq.ind_result`); it is restated here with its earlier proof.
`InductiveWF.caseType_typed` is the typing of the case type that upstream's proof of
`InductiveWF.caseFnType` derives before abstracting the case telescope (the earlier kernel
stated it as `InductiveWF.caseType_congr`). `Ctor.iotaIH`, the induction hypothesis of a
recursive field in the iota rule, is the summand of upstream's `Inductive.iotaIHs`.
`Inductive.levelOK_of_zero` and `Inductive.imax_le_of_zero` give the level conditions of the
fields of a block of level `0` (upstream's `Inductive.LevelOK` for ordinary fields, the condition
`imax l I.level ≤ I.level` of `RecFieldWF.tele` for the telescopes of recursive fields).
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m}

theorem SubstWF.lift {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂.snoc (t.subst σ)] ⊢ σ.lift ⊣ Γ₁.snoc t :=
  SubstEq.lift

theorem SubstWF.liftN {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E P Γ₁ Δ) :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ Γ₁ ++ Δ :=
  SubstEq.liftN hΔ

namespace Defeq

local macro "rigid " h:Lean.Parser.Tactic.elimTarget : tactic => `(tactic|
  rcases $h with hside | hside <;>
    first
      | (cases hside; done)
      | solve_by_elim [Or.inl, Or.inr])

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
  {ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ind_inv :
    E[Γ] ⊢ .ind η s ls ps₂ is₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n),
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
        (E.get η).block.paramType ls ps₁ p) ∧
      (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
        (E.get η).block.indexType ls s ps₁ is₁ i) ∧
      E[Γ] ⊢ t ≡ .sort (E.get η).block.level{ls} typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
      {ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₂ : Fin (ι.nindices s) → Expr ζ ℓ n},
      e₁ = .ind η s ls ps₂ is₂ ∨ e₂ = .ind η s ls ps₂ is₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
        (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n),
        (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
          (E.get η).block.paramType ls ps₁ p) ∧
        (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
          (E.get η).block.indexType ls s ps₁ is₁ i) ∧
        E[Γ] ⊢ t ≡ .sort (E.get η).block.level{ls} typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t ps₂ is₂ he h
  induction h with
  | indDF hps his =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _,
        fun p => (hps p).left,
        fun i => (his i).left,
        .ofDefEq .sortDF⟩
    · exact ⟨_, _, hps, his, .ofDefEq .sortDF⟩
  | defeqDF ht _ _ ih =>
    have ⟨ps₁, is₁, hps, his, hT⟩ := ih he
    exact ⟨ps₁, is₁, hps, his,
      (TypeEq.ofDefEq ht).symm.trans hT⟩
  | _ => rigid he

end Defeq

section CaseType

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {Γ : Ctx ζ ℓ 0 n}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}

theorem InductiveWF.caseType_typed (hB : InductiveWF E (E.get η).block) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ i, E[Γ] ⊢ ms i : (E.get η).block.motiveType η ls ps l i) →
    E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢
      (E.get η).block.caseType η ls ps ms s c : .sort l := by
  intro hΓ hps hms
  have hC := hB.ctors s c
  have hp := (CtorWF.fieldParams ((E.get η).block.ctors s c) · hps)
  have hf := (hC.fieldOrdinary · hps)
  have hr := (hC.fieldRecursive · hΓ hps)
  have hi := (hC.targetIndex · (hC.fieldTargetSubst hps))
  have hj := Defeq.ctor_congr (s := s) (c := c) hB hp hf hr
  have ht := Inductive.motiveResult_congr (CtorWF.fieldMotive _ s hms) hi hj
  have hw := ht.wkN (Δ := ((E.get η).block.ctors s c).ihTele ls ps ms)
  rw [Tele.append_assoc, Expr.wkN_eq_subst, Inductive.motiveResult_subst] at hw
  simp only [Ctor.targetIndex_subst, Expr.subst, ← Expr.wkN_eq_subst] at hw
  unfold Inductive.caseType Inductive.caseTele CtorSig.caseParams CtorSig.caseOrdinary
    CtorSig.caseRecursive
  simpa using hw

end CaseType

/-- The induction hypothesis of the recursive field `f` in the iota rule: the summand of
`Inductive.iotaIHs`. -/
def Ctor.iotaIH {ζ₁ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts}
    (ctor : Ctor ζ₁ ι s csig) (η : Head ζ₁ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : Fin ι.nsorts → Expr ζ₁ ℓ n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ ℓ n)
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) : Expr ζ₁ ℓ n :=
  (ctor.recursive f).iotaIH η ls l ps ms mins (Fin.append ps fds) (recFds f)

theorem Inductive.levelOK_of_zero {ζ₁ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι)
    {l : Level ι.nlevels} : I.level = .zero → I.LevelOK l :=
  Or.inl

theorem Inductive.imax_le_of_zero {ζ₁ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι)
    {l : Level ι.nlevels} : I.level = .zero → Level.imax l I.level ≤ I.level :=
  Level.imax_le_right_of_eq_zero

end Metalean
