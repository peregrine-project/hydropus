import NaturalModel.ZSem

open Metalean.OldSet

/-!
# A heterogeneous relational denotation between two ZF-presented models

`tmR` (`RelSem.lean`) relates two interpretations of the atoms in Metalean's set
model. Here the two sides are interpretations in two ZF-presented models `Z₁`, `Z₂`
(`ZModel`), and the witness of a universe is a parameter `U` of the pair: a set of
admissible relations between the carriers of two types (`HModel`).

`tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e` is defined by recursion on syntax:

* a type `A` denotes a set-valued function with `app (app (tmH A) x₁) x₂` the set of witnesses
  that `x₁ ∈ Z₁.car ⟦A⟧₁` and `x₂ ∈ Z₂.car ⟦A⟧₂` are related;
* `tmH (Sort l)` sends codes `a₁ ∈ Z₁.car (Z₁.sort l)`, `a₂ ∈ Z₂.car (Z₂.sort l)` to `U l a₁ a₂`;
* `λ`, `∀`, application, `let`, atoms: as `tmR`, with Aczel's functions taken on the
  carriers `Zᵢ.car` and the denotations `zden Zᵢ`.

Renaming and substitution commute with `tmH` (`tmH_rename`, `tmH_subst`, `tmH_inst`).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- A pair of ZF-presented models with the admissible relations between types of level `l`. -/
structure HModel where
  Z₁ : ZModel.{u}
  Z₂ : ZModel.{u}
  /-- `U l a₁ a₂`: the admissible relations between `Z₁.car a₁` and `Z₂.car a₂`. -/
  U : Nat → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}

/-- The witness of the universe `Sort l`: the admissible relations between codes. -/
noncomputable def HModel.uR (M : HModel.{u}) (l : Nat) : ZFSet.{u} :=
  Aczel.lam (M.Z₁.car (M.Z₁.sort l)) fun a₁ => Aczel.lam (M.Z₂.car (M.Z₂.sort l)) fun a₂ =>
    M.U l a₁ a₂

/-- **The relational denotation.** -/
noncomputable def tmH (M : HModel.{u}) (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}) {n : Nat}
    (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) : Expr ζ 0 n → ZFSet.{u}
  | .var v => ρ v
  | .sort l => M.uR (l.eval ![])
  | .const η ls => εR (.const η ls)
  | .ind η s ls ps is =>
    εR (.ind η s ls
      (fun p => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (ps p)) (zden M.Z₂ ε₂ ![] γ₂ (ps p)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (is i)) (zden M.Z₂ ε₂ ![] γ₂ (is i)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (is i))))
  | .ctor η s c ls ps fds recFds =>
    εR (.ctor η s c ls
      (fun p => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (ps p)) (zden M.Z₂ ε₂ ![] γ₂ (ps p)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (fds i)) (zden M.Z₂ ε₂ ![] γ₂ (fds i)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (fds i)))
      (fun i => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (recFds i)) (zden M.Z₂ ε₂ ![] γ₂ (recFds i)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (recFds i))))
  | .recr η s ls l ps ms mins is maj =>
    εR (.recr η s ls l
      (fun p => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (ps p)) (zden M.Z₂ ε₂ ![] γ₂ (ps p)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (ms i)) (zden M.Z₂ ε₂ ![] γ₂ (ms i)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (ms i)))
      (fun s c => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (mins s c)) (zden M.Z₂ ε₂ ![] γ₂ (mins s c)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (mins s c)))
      (fun i => ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (is i)) (zden M.Z₂ ε₂ ![] γ₂ (is i)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (is i)))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (maj)) (zden M.Z₂ ε₂ ![] γ₂ (maj)))
        (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ maj)))
  | .quot η l α r =>
    εR (.quot η l
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (α)) (zden M.Z₂ ε₂ ![] γ₂ (α))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (r)) (zden M.Z₂ ε₂ ![] γ₂ (r))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ r)))
  | .quotMk η l α r a =>
    εR (.quotMk η l
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (α)) (zden M.Z₂ ε₂ ![] γ₂ (α))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (r)) (zden M.Z₂ ε₂ ![] γ₂ (r))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (a)) (zden M.Z₂ ε₂ ![] γ₂ (a))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .quotLift η l₁ l₂ α r β f h a =>
    εR (.quotLift η l₁ l₂
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (α)) (zden M.Z₂ ε₂ ![] γ₂ (α))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (r)) (zden M.Z₂ ε₂ ![] γ₂ (r))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (β)) (zden M.Z₂ ε₂ ![] γ₂ (β))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ β))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (f)) (zden M.Z₂ ε₂ ![] γ₂ (f))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ f))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (h)) (zden M.Z₂ ε₂ ![] γ₂ (h))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ h))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (a)) (zden M.Z₂ ε₂ ![] γ₂ (a))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .quotInd η l α r β f a =>
    εR (.quotInd η l
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (α)) (zden M.Z₂ ε₂ ![] γ₂ (α))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (r)) (zden M.Z₂ ε₂ ![] γ₂ (r))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (β)) (zden M.Z₂ ε₂ ![] γ₂ (β))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ β))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (f)) (zden M.Z₂ ε₂ ![] γ₂ (f))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ f))
      (ZFSet.pair (ZFSet.pair (zden M.Z₁ ε₁ ![] γ₁ (a)) (zden M.Z₂ ε₂ ![] γ₂ (a))) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .app f a =>
    Aczel.app (Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ f) (zden M.Z₁ ε₁ ![] γ₁ (a))) (zden M.Z₂ ε₂ ![] γ₂ (a)))
      (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ a)
  | .lam t b =>
    Aczel.lam (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ t)) fun x₁ =>
      Aczel.lam (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ t)) fun x₂ =>
      Aczel.lam (Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ t) x₁) x₂) fun r =>
        tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) b
  | .forallE t b =>
    Aczel.lam (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ (.forallE t b))) fun f₁ =>
      Aczel.lam (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ (.forallE t b))) fun f₂ =>
      Aczel.pi (M.Z₁.car (zden M.Z₁ ε₁ ![] γ₁ t)) fun x₁ =>
      Aczel.pi (M.Z₂.car (zden M.Z₂ ε₂ ![] γ₂ t)) fun x₂ =>
        Aczel.pi (Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ t) x₁) x₂) fun r =>
          Aczel.app (Aczel.app (tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) b)
            (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂)
  | .letE _ v b =>
    tmH M ε₁ ε₂ εR (Fin.snoc γ₁ (zden M.Z₁ ε₁ ![] γ₁ (v))) (Fin.snoc γ₂ (zden M.Z₂ ε₂ ![] γ₂ (v)))
      (Fin.snoc ρ (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ v)) b

section Rename

variable (M : HModel.{u}) (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

private theorem snoc_comp_lift {m n : Nat} (γ : Fin n → ZFSet.{u}) (r : Ren m n) (x : ZFSet.{u}) :
    Fin.snoc γ x ∘ r.lift = Fin.snoc (γ ∘ r) x := by
  funext v
  cases v using Fin.lastCases <;> simp

theorem tmH_rename {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (r : Ren m n) (e : Expr ζ 0 m) :
    tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e.rename r) = tmH M ε₁ ε₂ εR (γ₁ ∘ r) (γ₂ ∘ r) (ρ ∘ r) e := by
  induction e generalizing n <;> simp! [snoc_comp_lift, *]

theorem tmH_wk {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (x₁ x₂ r : ZFSet.{u}) (e : Expr ζ 0 n) :
    tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) e.wk =
      tmH M ε₁ ε₂ εR γ₁ γ₂ ρ e := by
  rw [Expr.wk, Expr.wkFrom, tmH_rename]
  congr 1 <;> funext v <;> simp

private theorem zden_substLift' {m n : Nat} (Z : ZModel.{u}) (ε : Atom ζ 0 → ZFSet.{u})
    (γ : Fin n → ZFSet.{u})
    (σ : Subst ζ 0 m n) (x : ZFSet.{u}) :
    (zden Z ε ![] (Fin.snoc γ x) <| σ.lift ·) = Fin.snoc (zden Z ε ![] γ <| σ ·) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

private theorem tmH_substLift {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 m n)
    (x₁ x₂ r : ZFSet.{u}) :
    (tmH M ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) <| σ.lift ·) =
      Fin.snoc (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ <| σ ·) r := by
  funext v
  cases v using Fin.lastCases with
  | last => simp! [Subst.lift]
  | cast v =>
    simp only [Subst.lift_castSucc, Fin.snoc_castSucc]
    exact tmH_wk M ε₁ ε₂ εR γ₁ γ₂ ρ x₁ x₂ r (σ v)

theorem tmH_subst {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 m n)
    (e : Expr ζ 0 m) :
    tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e.subst σ) =
      tmH M ε₁ ε₂ εR ((zden M.Z₁ ε₁ ![] γ₁ <| σ ·)) ((zden M.Z₂ ε₂ ![] γ₂ <| σ ·)) (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ <| σ ·) e := by
  induction e generalizing n <;> simp! [tmH_substLift, zden_substLift', *]

theorem tmH_inst {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (a : Expr ζ 0 n)
    (e' : Expr ζ 0 (n + 1)) :
    tmH M ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst a) =
      tmH M ε₁ ε₂ εR (Fin.snoc γ₁ (zden M.Z₁ ε₁ ![] γ₁ (a))) (Fin.snoc γ₂ (zden M.Z₂ ε₂ ![] γ₂ (a)))
        (Fin.snoc ρ (tmH M ε₁ ε₂ εR γ₁ γ₂ ρ a)) e' := by
  rw [Expr.inst, tmH_subst]
  congr 1 <;> funext v <;> cases v using Fin.lastCases <;> simp! [Subst.id]

end Rename

end NaturalModel.SetModel
