module

public import Metalean.Typing.Context
public import Metalean.Typing.Quot
public import Metalean.Typing.Inversion
public import MetaleanExt.StructSemantics.Compat
import Metalean.Syntax.Substitution

/-!
# Compatibility: the inversion lemmas of the earlier kernel

Upstream's `Metalean/Typing/Inversion.lean` keeps the generation lemma and the `_result`
inversions; the inversions below, with their earlier statements and proofs, are restated for the
modules that use them: `Defeq.ctor_inv`, `Defeq.recr_inv`, `Defeq.quotInd_prem`,
`Defeq.quotMk_prem`, `Defeq.quotLift_prem` (`Defeq.ind_inv` is in
`Metalean/StructSemantics/Compat.lean`). `Defeq.recr_inv` states upstream's premise
`RecAllowed l` of `recrDF` (the earlier kernel had `RecAllowed ls l`).
-/

@[expose] public section

namespace Metalean.Defeq

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e t t₁ α r β f a α₂ r₂ β₂ f₂ h₂ a₂ : Expr ζ ℓ n}
  {e' t' : Expr ζ ℓ (n + 1)} {η : Head ζ .quot} {l l₁ l₂ u : Level ℓ}

local macro "rigid " h:Lean.Parser.Tactic.elimTarget : tactic => `(tactic|
  rcases $h with hside | hside <;>
    first
      | (cases hside; done)
      | solve_by_elim [Or.inl, Or.inr])

section Inductive

variable {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {maj₂ : Expr ζ ℓ n}

theorem ctor_inv :
    E[Γ] ⊢ .ctor η s c ls ps₂ fds₂ recFds₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (fds₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (recFds₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
        (E.get η).block.paramType ls ps₁ p) ∧
      (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
        (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val =>
            fds₁ (previous.castLE f.isLt.le))) ∧
      (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
        (((E.get η).block.ctors s c).recursive f).instantiatedType
          η ls ps₁
          (Fin.append ps₁ fds₁)) ∧
      E[Γ] ⊢ .ind η s ls ps₁
          (fun i => ((E.get η).block.ctors s c).targetIndex
            ls ps₁ fds₁ i) ≡
        .ind η s ls ps₂
          (fun i => ((E.get η).block.ctors s c).targetIndex
            ls ps₂ fds₂ i) :
          .sort (E.get η).block.level{ls} ∧
      E[Γ] ⊢ t ≡ .ind η s ls ps₁
        (fun i => ((E.get η).block.ctors s c).targetIndex
          ls ps₁ fds₁ i) typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
      {ps₂ : Fin ι.nparams → Expr ζ ℓ n}
      {fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
      e₁ = .ctor η s c ls ps₂ fds₂ recFds₂ ∨ e₂ = .ctor η s c ls ps₂ fds₂ recFds₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
        (fds₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
        (recFds₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
        (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
          (E.get η).block.paramType ls ps₁ p) ∧
        (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
          (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
            (Fin.append ps₁ fun previous : Fin f.val =>
              fds₁ (previous.castLE f.isLt.le))) ∧
        (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
          (((E.get η).block.ctors s c).recursive f).instantiatedType
            η ls ps₁
            (Fin.append ps₁ fds₁)) ∧
        E[Γ] ⊢ .ind η s ls ps₁
            (fun i => ((E.get η).block.ctors s c).targetIndex
              ls ps₁ fds₁ i) ≡
          .ind η s ls ps₂
            (fun i => ((E.get η).block.ctors s c).targetIndex
              ls ps₂ fds₂ i) :
            .sort (E.get η).block.level{ls} ∧
        E[Γ] ⊢ t ≡ .ind η s ls ps₁
          (fun i => ((E.get η).block.ctors s c).targetIndex
            ls ps₁ fds₁ i) typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t ps₂ fds₂ recFds₂ he h
  induction h with
  | ctorDF hps hfields hrecFields _ _ htype =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _,
        fun p => (hps p).left,
        fun f => (hfields f).left,
        fun f => (hrecFields f).left,
        htype.left, .ofDefEq htype.left⟩
    · exact ⟨_, _, _, hps, hfields, hrecFields,
        htype, .ofDefEq htype.left⟩
  | defeqDF ht _ _ ih =>
    have ⟨ps₁, fds₁, recFds₁, hps,
      hfields, hrecFields, hresult, hT⟩ := ih he
    exact ⟨ps₁, fds₁, recFds₁, hps,
      hfields, hrecFields, hresult, (TypeEq.ofDefEq ht).symm.trans hT⟩
  | _ => rigid he

theorem recr_inv :
    E[Γ] ⊢ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (ms₁ : Fin ι.nsorts → Expr ζ ℓ n)
      (mins₁ : (s : Fin ι.nsorts) →
        Fin (ι.nctors s) → Expr ζ ℓ n)
      (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n)
      (maj₁ : Expr ζ ℓ n),
      (E.get η).block.RecAllowed l ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
        (E.get η).block.paramType ls ps₁ p) ∧
      (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
        (E.get η).block.motiveType η ls ps₁ l s) ∧
      (∀ s c,
        E[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
          (E.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
      (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
        (E.get η).block.indexType ls s ps₁ is₁ i) ∧
      E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ ∧
      E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
        Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l ∧
      E[Γ] ⊢ t ≡
        Inductive.motiveResult (ms₁ s) is₁ maj₁ typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
      {ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
      {mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₂ : Expr ζ ℓ n},
      e₁ = .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ ∨ e₂ = .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
        (ms₁ : Fin ι.nsorts → Expr ζ ℓ n)
        (mins₁ : (s : Fin ι.nsorts) →
          Fin (ι.nctors s) → Expr ζ ℓ n)
        (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n)
        (maj₁ : Expr ζ ℓ n),
        (E.get η).block.RecAllowed l ∧
        (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
          (E.get η).block.paramType ls ps₁ p) ∧
        (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
          (E.get η).block.motiveType η ls ps₁ l s) ∧
        (∀ s c,
          E[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
            (E.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
        (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
          (E.get η).block.indexType ls s ps₁ is₁ i) ∧
        E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ ∧
        E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
          Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l ∧
        E[Γ] ⊢ t ≡
          Inductive.motiveResult (ms₁ s) is₁ maj₁ typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t ps₂ ms₂ mins₂ is₂ maj₂ he h
  induction h with
  | recrDF hallowed hps hms hmins his hmaj hresult =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _, _, _, hallowed,
        fun p => (hps p).left,
        fun s => (hms s).left,
        fun s c => (hmins s c).left,
        fun i => (his i).left,
        hmaj.left, hresult.left,
        .ofDefEq hresult.left⟩
    · exact ⟨_, _, _, _, _, hallowed, hps, hms,
        hmins, his, hmaj, hresult, .ofDefEq hresult.left⟩
  | defeqDF ht _ _ ih =>
    have ⟨ps₁, ms₁, mins₁, is₁, maj₁,
      hallowed, hps, hms, hmins, his, hmaj,
      hresult, hT⟩ := ih he
    exact ⟨ps₁, ms₁, mins₁, is₁, maj₁,
      hallowed, hps, hms, hmins, his, hmaj,
      hresult, (TypeEq.ofDefEq ht).symm.trans hT⟩
  | _ => rigid he

end Inductive

theorem quotInd_prem :
    E[Γ] ⊢ .quotInd η l α₂ r₂ β₂ f₂ a₂ : t →
    ∃ α₁ r₁ β₁ f₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ ∧
      E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ ∧
      E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop ∧
      E[Γ] ⊢ t ≡ .app β₁ a₁ typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
      {α₂ r₂ β₂ f₂ a₂ : Expr ζ ℓ n},
      e₁ = .quotInd η l α₂ r₂ β₂ f₂ a₂ ∨ e₂ = .quotInd η l α₂ r₂ β₂ f₂ a₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ α₁ r₁ β₁ f₁ a₁ : Expr ζ ℓ n,
        E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
        E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
        E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ ∧
        E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ ∧
        E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop ∧
        E[Γ] ⊢ t ≡ .app β₁ a₁ typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t α₂ r₂ β₂ f₂ a₂ he h
  induction h with
  | quotIndDF hα hr hβ he ha hresult =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _, _, _,
        hα.left, hr.left, hβ.left,
        he.left, ha.left, hresult.left,
        .ofDefEq hresult.left⟩
    · exact ⟨_, _, _, _, _, hα, hr, hβ, he, ha, hresult,
        .ofDefEq hresult.left⟩
  | defeqDF ht _ _ ih =>
    have ⟨α₁, r₁, β₁, f₁, a₁, hα, hr, hβ, he, ha, hresult, hT⟩ := ih he
    exact ⟨α₁, r₁, β₁, f₁, a₁, hα, hr, hβ, he, ha, hresult,
      (TypeEq.ofDefEq ht).symm.trans hT⟩
  | _ => rigid he

theorem quotMk_prem :
    E[Γ] ⊢ .quotMk η l α₂ r₂ a₂ : t →
    ∃ α₁ r₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : α₁ ∧
      E[Γ] ⊢ t ≡ .quot η l α₁ r₁ typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t α₂ r₂ a₂ : Expr ζ ℓ n},
      e₁ = .quotMk η l α₂ r₂ a₂ ∨ e₂ = .quotMk η l α₂ r₂ a₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ α₁ r₁ a₁ : Expr ζ ℓ n,
        E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
        E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
        E[Γ] ⊢ a₁ ≡ a₂ : α₁ ∧
        E[Γ] ⊢ t ≡ .quot η l α₁ r₁ typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t α₂ r₂ a₂ he h
  induction h with
  | quotMkDF hα hr ha =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _, hα.left, hr.left,
        ha.left,
        .ofDefEq (.quotDF hα.left hr.left)⟩
    · exact ⟨_, _, _, hα, hr, ha,
        .ofDefEq (.quotDF hα.left hr.left)⟩
  | defeqDF ht _ _ ih =>
    have ⟨α₁, r₁, a₁, hα, hr, ha, hT⟩ := ih he
    exact ⟨α₁, r₁, a₁, hα, hr, ha,
      (TypeEq.ofDefEq ht).symm.trans hT⟩
  | _ => rigid he

theorem quotLift_prem :
    E[Γ] ⊢ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : t →
    ∃ α₁ r₁ β₁ f₁ h₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ ∧
      E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk ∧
      E[Γ] ⊢ h₁ ≡ h₂ :
        Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ ∧
      E[Γ] ⊢ t ≡ β₁ typ := by
  suffices hgen : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
      {α₂ r₂ β₂ f₂ h₂ a₂ : Expr ζ ℓ n},
      e₁ = .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ ∨
        e₂ = .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ →
      E[Γ] ⊢ e₁ ≡ e₂ : t →
      ∃ α₁ r₁ β₁ f₁ h₁ a₁ : Expr ζ ℓ n,
        E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ ∧
        E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
        E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk ∧
        E[Γ] ⊢ h₁ ≡ h₂ :
          Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ ∧
        E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ ∧
        E[Γ] ⊢ t ≡ β₁ typ from
    hgen (Or.inl rfl)
  intro n Γ e₁ e₂ t α₂ r₂ β₂ f₂ h₂ a₂ he hd
  induction hd with
  | quotLiftDF hα hr hβ he hcompatType hcompat ha =>
    rcases he with he | he <;> cases he
    · exact ⟨_, _, _, _, _, _,
        hα.left, hr.left, hβ.left,
        he.left, hcompatType.left,
        hcompat.left,
        .ofDefEq hβ.left⟩
    · exact ⟨_, _, _, _, _, _, hα, hr, hβ, he,
        hcompatType, hcompat, .ofDefEq hβ.left⟩
  | defeqDF ht _ _ ih =>
    have ⟨α₁, r₁, β₁, f₁, h₁, a₁, hα,
      hr, hβ, he, hcompat, ha, hT⟩ := ih he
    exact ⟨α₁, r₁, β₁, f₁, h₁, a₁, hα,
      hr, hβ, he, hcompat, ha,
      (TypeEq.ofDefEq ht).symm.trans hT⟩
  | quotIota hα hr hβ he hcompat ha _ _ _ _ _ _ _ _ _ ih =>
    rcases he with he | he
    · cases he
      exact ⟨_, _, _, _, _, _,
        hα.left, hr.left, hβ.left,
        he.left, hcompat.left,
        .quotMkDF hα.left hr.left
          ha.left,
        .ofDefEq hβ.left⟩
    · exact ih (Or.inl he)
  | _ => rigid he

end Metalean.Defeq
