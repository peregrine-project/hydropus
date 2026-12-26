/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive
public import Metalean.Typing.Context
import Metalean.Typing.InstLevel
import Metalean.Typing.Map
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Syntax.Substitution

/-!
`RecFieldWF.teleAt`, `RecFieldWF.recursiveIndex` and `InductiveWF.motiveResult_congr` of the earlier `Typing/Inductive.lean`, with
their earlier proofs.
-/

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
  {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
  {nfields arity : Nat} {s target : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {csig : CtorSig ι.nsorts} {ctor : Ctor ζ ι s csig}
  {fd : RecField ζ ι nfields arity target}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {ms ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {is is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {σ : Subst ζ ℓ (ι.nparams + nfields) n} {r : Expr ζ ℓ n}

section

open Inductive

end

section

open Field

variable {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)} {fd : Field ζ ι nfields}

end

section

open RecField

variable {Γ Δ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)}

section

variable {Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields)}
variable {arity : Nat} {s : Fin ι.nsorts}
  {Θ : Ctx ζ ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + arity)}
  {is : Fin (ι.nindices s) → Expr ζ ι.nlevels (ι.nparams + nfields + arity)}

theorem RecFieldWF.teleAt (h : RecFieldWF E I Γ ⟨Θ, is⟩)
    {ls : Fin ι.nlevels → Level 0} {bound : Nat}
    (hblock : I.level{ls}.eval ![] = bound + 1) :
    TeleWF E (fun l => l.eval ![] ≤ bound + 1) Γ{ls} Θ{ls} := by
  have hnz : I.level.eval (Level.eval ![] ∘ ls) ≠ 0 := by
    rw [← Level.eval_inst]
    omega
  apply h.tele.instLevel ls
  intro l hl
  rw [Level.eval_inst, ← hblock, Level.eval_inst]
  exact Level.eval_le_of_imax_le hl hnz

theorem RecFieldWF.recursiveIndex (h : RecFieldWF E I Γ ⟨Θ, is⟩)
    {ls : Fin ι.nlevels → Level ℓ} (index : Fin (ι.nindices s)) :
    E[Γ{ls} ++ Θ{ls}] ⊢
      (is index){ls} :
        I.indexType ls s
          (fun param => .var ⟨param.val, by omega⟩)
          is{ls} index := by
  simpa! using h.indices.instLevel ls index

end

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

/-- The earlier `InductiveWF.motiveResult_congr`, with its earlier statement; it follows from
upstream's `Inductive.motiveResult_congr` (the parameter congruences are not needed). -/
theorem InductiveWF.motiveResult_congr (_hB : InductiveWF E (E.get η).block)
    {maj₁ maj₂ : Expr ζ ℓ n} :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
      (E.get η).block.paramType ls ps₁ p) →
    (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
      (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ :
      .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l :=
  fun _ _ hms his hmaj => Inductive.motiveResult_congr (hms s) his hmaj

end

section

open Ctor

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {I : Inductive ζ ι}
  {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts} {ctor : Ctor ζ ι s csig}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {fds : Fin csig.nfields → Expr ζ ℓ n}

/-- The earlier `CtorWF.ordinaryFieldExpr`, with its earlier statement and proof. -/
theorem CtorWF.ordinaryFieldExpr (hctor : CtorWF E I ctor) (f : Fin csig.nfields) :
    (∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) →
    (∀ f, E[Γ] ⊢ fds f :
      ((ctor.ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) →
    E[Γ] ⊢ ctor.ordinaryFieldExpr ls ps fds f : .sort (ctor.ordinary f).level{ls} := by
  intro hps hfields
  have hσ := Ctor.forall_ordinarySubst f.isLt.le hps
    fun prior => hfields (prior.castLE f.isLt.le)
  simpa! [Ctor.ordinaryFieldExpr, Ctor.fieldType] using ((hctor.ordinary f).typeExact.instLevel ls).substitution hσ

end

section CaseRecursive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ms : Fin ι.nsorts → Expr ζ ℓ n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

/-- The typing of a recursive field variable in the context extended by the case telescope of a
constructor (the earlier tree's statement and proof; upstream inlines it in
`InductiveWF.caseFnType`). -/
theorem InductiveWF.caseRecursive_typed (hB : InductiveWF E (E.get η).block)
    (f : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ ++ (E.get η).block.caseTele η ls ps ms s c] ⊢ (ι.ctors s c).caseRecursive f :
        (((E.get η).block.ctors s c).recursive f).instantiatedType η ls
          ((ι.ctors s c).caseParams ps)
          (Fin.append
            ((ι.ctors s c).caseParams ps)
            (ι.ctors s c).caseOrdinary) := by
  intro hΓ hps
  have hrecFieldsField := (hB.ctors s c).fieldRecursive f hΓ hps
  have hv := hrecFieldsField.wkN
    (Δ := ((E.get η).block.ctors s c).ihTele ls ps ms)
  rw [RecField.instantiatedType_wkN] at hv
  have hpsEq :
      (fun p => ((ι.ctors s c).fieldParams ps p).wkN
        (ι.ctors s c).nrecFields) = (ι.ctors s c).caseParams ps := rfl
  have hsubstEq :
      (fun v => (Fin.append
        ((ι.ctors s c).fieldParams ps)
        (ι.ctors s c).fieldOrdinary v).wkN (ι.ctors s c).nrecFields) =
        Fin.append ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary := by
    funext v
    cases v using Fin.addCases with
    | left p => simp [CtorSig.caseParams]
    | right fds => simp [CtorSig.caseOrdinary]
  rw [hpsEq, hsubstEq] at hv
  simpa [Tele.append_assoc, Inductive.caseTele, CtorSig.caseRecursive] using hv

/-- A constructor without fields applied to well-typed parameters is typed (the earlier tree's
statement; upstream derives it from `Defeq.ctor_congr`). -/
theorem Defeq.nullaryCtor {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hB : InductiveWF E (E.get η).block) (hf : IsEmpty (Fin (ι.ctors s c).nfields))
    (hr : IsEmpty (Fin (ι.ctors s c).nrecFields)) :
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ .ctor η s c ls ps fds recFds :
      .ind η s ls ps fun i => ((E.get η).block.ctors s c).targetIndex ls ps fds i :=
  fun hps => Defeq.ctor_congr hB hps (fun f => hf.elim f) (fun f => hr.elim f)

end CaseRecursive

end Metalean
