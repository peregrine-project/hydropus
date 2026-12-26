/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import MetaleanExt.Compat.Metatheory.Unique
public import MetaleanExt.Compat.Typing.Inversion
import Metalean.Typing.Inversion

/-!
# Compatibility: `UniqTyFrom` of the earlier `Metatheory/Unique.lean`

`UniqTyFrom E Γ e t` says that every type of `e` is convertible to `t`. The lemmas are those of
the earlier module, proved from upstream's inversion lemmas (`Defeq.ind_result`,
`Defeq.ctor_result`, `Defeq.recr_result`, `Defeq.quot_inv`, ...). `UniqTyFrom.quot` states
upstream's typing of a quotient, `Sort (max 1 l)`.
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e t t₁ t₂ : Expr ζ ℓ n}

abbrev UniqTyFrom (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e t₁ : Expr ζ ℓ n) : Prop :=
  ∀ {t₂}, E[Γ] ⊢ e : t₂ → E[Γ] ⊢ t₁ ≡ t₂ typ

local notation:65 E "[" Γ "]" " ⊢ " e " !: " t:lead => UniqTyFrom E Γ e t

namespace UniqTyFrom

theorem conv {l : Level ℓ} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l →
    E[Γ] ⊢ e !: t₂ →
    E[Γ] ⊢ e !: t₁ :=
  fun ht h _ hc => (TypeEq.ofDefEq ht).trans (h hc)

theorem var {v : Var n} : E[Γ] ⊢ .var v !: Γ.get v :=
  fun hc => hc.var_inv.symm

theorem sort {l : Level ℓ} : E[Γ] ⊢ .sort l !: .sort (.succ l) :=
  fun hc => hc.sort_inv.symm

theorem const {kind : ConstKind} {k : Nat} {η : Head ζ (.const kind k)}
    {ls : Fin k → Level ℓ} :
    E[Γ] ⊢ .const η ls !: (E.get η).constType{ls}.wkClosed :=
  fun hc => hc.const_inv.symm

section

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem ind : E[Γ] ⊢ .ind η s ls ps is !: .sort (E.get η).block.level{ls} :=
  fun hc => hc.ind_result.symm

theorem ctor :
    E[Γ] ⊢ .ctor η s c ls ps fds recFds !:
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds) :=
  fun hc => hc.ctor_result.symm

theorem recr :
    E[Γ] ⊢ .recr η s ls l ps ms mins is maj !: Inductive.motiveResult (ms s) is maj :=
  fun hc => hc.recr_result.symm

end

section

variable {η : Head ζ .quot} {l l₁ l₂ : Level ℓ} {α r β f h a : Expr ζ ℓ n}

theorem quot : E[Γ] ⊢ .quot η l α r !: .sort (.max .one l) :=
  fun hc => hc.quot_inv.symm

theorem quotMk : E[Γ] ⊢ .quotMk η l α r a !: .quot η l α r :=
  fun hc => hc.quotMk_inv.symm

theorem quotLift : E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a !: β :=
  fun hc => hc.quotLift_inv.symm

theorem quotInd : E[Γ] ⊢ .quotInd η l α r β f a !: .app β a :=
  fun hc => hc.quotInd_inv.symm

end

section

variable {l l₁ l₂ : Level ℓ} {e' t' : Expr ζ ℓ (n + 1)}

theorem lam :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t : .sort l →
    E[Γ.snoc t] ⊢ e' !: t' →
    E[Γ] ⊢ .lam t e' !: .forallE t t' :=
  fun _ ht hl _ hc =>
    have ⟨_, _, he', hres⟩ := hc.lam_inv
    (TypeEq.forallE_congr (TypeEq.ofDefEq ht) (hl he')).trans hres.symm

theorem letE {v r : Expr ζ ℓ n} :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e'.inst v !: r →
    E[Γ] ⊢ .letE t v e' !: r :=
  fun _ hl _ hc =>
    have ⟨_, _, _, he, hres⟩ := hc.letE_inv
    (hl he).trans hres.symm

theorem app {f a : Expr ζ ℓ n} (hinst : t'.inst a = t₂) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ f !: .forallE t₁ t' →
    E[Γ] ⊢ a : t₁ →
    E[Γ] ⊢ .app f a !: t₂ := by
  subst hinst
  intro hE hΓ hl ha _ hc
  have ⟨_, _, hf, _, ht⟩ := hc.app_inv
  have ⟨_, hcod, _⟩ := TypeEq.forallE_inj hE hΓ (hl hf)
  exact (TypeEq.instCongr hΓ ha hcod).trans ht.symm

theorem forallE :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t !: .sort l₁ →
    E[Γ.snoc t] ⊢ t' !: .sort l₂ →
    E[Γ] ⊢ .forallE t t' !: .sort (.imax l₁ l₂) := by
  intro hE hΓ ht ht' _ hc
  have ⟨_, _, hu, hv, hres⟩ := hc.forallE_ty_inv
  obtain rfl := TypeEq.sort_inj hE hΓ (ht hu)
  obtain rfl := TypeEq.sort_inj hE (hΓ.snoc ⟨_, hu⟩) (ht' hv)
  exact hres.symm

end

theorem typed :
    E[Γ] ⊢ e !: t →
    (∃ t₁, E[Γ] ⊢ e : t₁) →
    E[Γ] ⊢ e : t :=
  fun hu ⟨_, h⟩ => (hu h).symm.conv h

end UniqTyFrom

end Metalean
