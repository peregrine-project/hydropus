/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Substitution

/-!
The substitution of contexts split in two and three parts (`Ctx.substN₂`, `Ctx.substN₃`) and their
equations (`Ctx.substN₃_append`, `Ctx.pi_subst₃`, `Ctx.lam_subst₃`), from the earlier
`Syntax/Ctx.lean` and `Syntax/Substitution.lean`, with their earlier definitions and proofs.
Upstream states these facts with `Ctx.Lifts`.
-/

@[expose] public section

namespace Metalean

open CategoryTheory MonoidalCategory

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m p a b d k : Nat}

namespace Ctx

@[reducible] def substFunctor₂ (a b : Nat) : @Functor Nat (Subst.category ζ ℓ) Type _ :=
  letI := Subst.category ζ ℓ
  { __ := (substFunctor a ⊗ (Subst.shift a ⋙ substFunctor b)).copyObj
      (fun n => Ctx ζ ℓ n (n + a + b))
      (fun n => Tele.appendIso (Nat.le_add_right n a) b)
    obj n := Ctx ζ ℓ n (n + a + b) }

def substN₂ (σ : Subst ζ ℓ m n) (a b : Nat) :
    Ctx ζ ℓ m (m + a + b) → Ctx ζ ℓ n (n + a + b) :=
  letI := Subst.category ζ ℓ
  (substFunctor₂ a b).map σ

@[reducible] def substFunctor₃ (a b k : Nat) : @Functor Nat (Subst.category ζ ℓ) Type _ :=
  letI := Subst.category ζ ℓ
  { __ := (substFunctor₂ a b ⊗ (Subst.shift a ⋙ Subst.shift b ⋙ substFunctor k)).copyObj
      (fun n => Ctx ζ ℓ n (n + a + b + k))
      (fun n => Tele.appendIso ((Nat.le_add_right n a).trans (Nat.le_add_right _ b)) k)
    obj n := Ctx ζ ℓ n (n + a + b + k) }

def substN₃ (σ : Subst ζ ℓ m n) (a b k : Nat) :
    Ctx ζ ℓ m (m + a + b + k) → Ctx ζ ℓ n (n + a + b + k) :=
  letI := Subst.category ζ ℓ
  (substFunctor₃ a b k).map σ


@[reducible] def foldSubstHom₂
    (α : letI := Subst.category ζ ℓ; Subst.functor ζ ℓ ⊗ (Subst.shift 1 ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ)
    (a b : Nat) :
    letI := Subst.category ζ ℓ
    substFunctor₂ a b ⊗ (Subst.shift a ⋙ Subst.shift b ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ := by
  letI := Subst.category ζ ℓ
  let β :=
    ((substFunctor a ⊗ (Subst.shift a ⋙ substFunctor b)).isoCopyObj
      (fun n => Ctx ζ ℓ n (n + a + b))
      (fun n => Tele.appendIso (Nat.le_add_right n a) b)).inv ▷
        (Subst.shift a ⋙ Subst.shift b ⋙ Subst.functor ζ ℓ) ≫
      (α_ _ _ _).hom ≫
      substFunctor a ◁ Functor.whiskerLeft (Subst.shift a) (foldSubstHom α b) ≫
      foldSubstHom α a
  have h (n) : β.app n = ↾fun ⟨Δ, e⟩ => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ := by
    ext ⟨Δ, e⟩
    let parts := Tele.split (Nat.le_add_right n a) b Δ
    exact (Tele.foldr_append (fun {d} t e => α.app d ⟨t, e⟩) e parts.1 parts.2).symm.trans
      (congrArg (Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e) (Tele.append_split (Nat.le_add_right n a) Δ))
  exact
    { app _ := ↾fun ⟨Δ, e⟩ => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ
      naturality X Y σ :=
        (congr(_ ≫ $((h Y).symm))).trans ((β.naturality σ).trans congr($(h X) ≫ _)) }

@[reducible] def foldSubstHom₃
    (α : letI := Subst.category ζ ℓ; Subst.functor ζ ℓ ⊗ (Subst.shift 1 ⋙ Subst.functor ζ ℓ) ⟶ Subst.functor ζ ℓ)
    (a b k : Nat) :
    letI := Subst.category ζ ℓ
    substFunctor₃ a b k ⊗ (Subst.shift a ⋙ Subst.shift b ⋙ Subst.shift k ⋙ Subst.functor ζ ℓ) ⟶
      Subst.functor ζ ℓ := by
  letI := Subst.category ζ ℓ
  let β :=
    ((substFunctor₂ a b ⊗ (Subst.shift a ⋙ Subst.shift b ⋙ substFunctor k)).isoCopyObj
      (fun n => Ctx ζ ℓ n (n + a + b + k))
      (fun n => Tele.appendIso ((Nat.le_add_right n a).trans (Nat.le_add_right _ b)) k)).inv ▷
        (Subst.shift a ⋙ Subst.shift b ⋙ Subst.shift k ⋙ Subst.functor ζ ℓ) ≫
      (α_ _ _ _).hom ≫
      substFunctor₂ a b ◁ Functor.whiskerLeft (Subst.shift a ⋙ Subst.shift b) (foldSubstHom α k) ≫
      foldSubstHom₂ α a b
  have h (n) : β.app n = ↾fun ⟨Δ, e⟩ => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ := by
    ext ⟨Δ, e⟩
    let parts := Tele.split ((Nat.le_add_right n a).trans (Nat.le_add_right _ b)) k Δ
    exact (Tele.foldr_append (fun {d} t e => α.app d ⟨t, e⟩) e parts.1 parts.2).symm.trans
      (congrArg (Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e)
        (Tele.append_split ((Nat.le_add_right n a).trans (Nat.le_add_right _ b)) Δ))
  exact
    { app _ := ↾fun ⟨Δ, e⟩ => Tele.foldr (fun {d} t e => α.app d ⟨t, e⟩) e Δ
      naturality X Y σ :=
        (congr(_ ≫ $((h Y).symm))).trans ((β.naturality σ).trans congr($(h X) ≫ _)) }

end Ctx

variable (σ : Subst ζ ℓ m n)

@[simp] theorem Ctx.substN₂_append (Γ : Ctx ζ ℓ m (m + a))
    (Δ : Ctx ζ ℓ (m + a) (m + a + b)) :
    Ctx.substN₂ σ a b (Γ ++ Δ) =
      Ctx.substN σ a Γ ++ Ctx.substN (σ.liftN a) b Δ :=
  congrArg (fun ⟨Γ, Δ⟩ => Ctx.substN σ a Γ ++ Ctx.substN (σ.liftN a) b Δ)
    (Tele.split_append (Nat.le_add_right m a) Γ Δ)

@[simp] theorem Ctx.substN₃_append (Γ : Ctx ζ ℓ m (m + a + b))
    (Δ : Ctx ζ ℓ (m + a + b) (m + a + b + k)) :
    Ctx.substN₃ σ a b k (Γ ++ Δ) =
      Ctx.substN₂ σ a b Γ ++
        Ctx.substN ((σ.liftN a).liftN b) k Δ :=
  congrArg (fun ⟨Γ, Δ⟩ => Ctx.substN₂ σ a b Γ ++ Ctx.substN ((σ.liftN a).liftN b) k Δ)
    (Tele.split_append ((Nat.le_add_right m a).trans (Nat.le_add_right _ b)) Γ Δ)

@[simp] theorem Ctx.pi_subst₂ (Δ : Ctx ζ ℓ m (m + a + b)) (e : Expr ζ ℓ (m + a + b)) :
    (Ctx.pi e Δ).subst σ =
      Ctx.pi (e.subst ((σ.liftN a).liftN b))
        (Ctx.substN₂ σ a b Δ) :=
  letI := Subst.category ζ ℓ
  ((Ctx.foldSubstHom₂ Expr.forallSubstHom a b).naturality_apply σ ⟨Δ, e⟩).symm

@[simp] theorem Ctx.pi_subst₃ (Δ : Ctx ζ ℓ m (m + a + b + k))
    (e : Expr ζ ℓ (m + a + b + k)) :
    (Ctx.pi e Δ).subst σ =
      Ctx.pi (e.subst (((σ.liftN a).liftN b).liftN k))
        (Ctx.substN₃ σ a b k Δ) :=
  letI := Subst.category ζ ℓ
  ((Ctx.foldSubstHom₃ Expr.forallSubstHom a b k).naturality_apply σ ⟨Δ, e⟩).symm

@[simp] theorem Ctx.lam_subst₃ (Δ : Ctx ζ ℓ m (m + a + b + k))
    (e : Expr ζ ℓ (m + a + b + k)) :
    (Δ.lam e).subst σ =
      (Ctx.substN₃ σ a b k Δ).lam
        (e.subst (((σ.liftN a).liftN b).liftN k)) :=
  letI := Subst.category ζ ℓ
  ((Ctx.foldSubstHom₃ Expr.lamSubstHom a b k).naturality_apply σ ⟨Δ, e⟩).symm

end Metalean
