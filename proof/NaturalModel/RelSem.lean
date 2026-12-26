import MetaleanExt.Compat.OldSet.SetSemantics.Soundness

open Metalean.OldSet

/-!
# The relational denotation of Metalean's expressions

Given two interpretations `ε₁`, `ε₂` of the atoms and a relational interpretation `εR` of the
atoms, `tmR ε₁ ε₂ εR γ₁ γ₂ ρ e` is the relational denotation of `e` at valuations `γ₁`, `γ₂` and
a relational valuation `ρ` (a witness for each variable). It is a set, defined by recursion on
the syntax (Bernardy–Jansson–Paterson's translation, read in the set model):

* a type `A` denotes a set-valued function `tmR A` with `app (app (tmR A) x₁) x₂` the set of
  witnesses that `x₁ ∈ ⟦A⟧₁` and `x₂ ∈ ⟦A⟧₂` are related;
* `tmR (Sort l)` sends `a₁`, `a₂` to the set of relations `a₁ → a₂ → S_ l` (`relSet`);
* `tmR (∀ x : A, B)` relates `f₁`, `f₂` by functions from related arguments (with a witness) to
  witnesses for the results;
* `tmR (fun x : A => b)` is the function of the two arguments and the witness;
* `tmR (f a)` applies the witness of `f` to the two denotations of `a` and the witness of `a`;
* atoms are interpreted by `εR`, at the triples (two denotations, witness) of their arguments.

Renaming and substitution commute with `tmR` (`tmR_rename`, `tmR_subst`, `tmR_inst`).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The set of relations between `a₁` and `a₂` with values in `S_ l`. -/
noncomputable def relSet (l : Nat) (a₁ a₂ : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.pi a₁ fun _ => Aczel.pi a₂ fun _ => S_ l

/-- The witness of the universe `Sort l`: relations between codes. -/
noncomputable def relU (l : Nat) : ZFSet.{u} :=
  Aczel.lam (S_ l) fun a₁ => Aczel.lam (S_ l) fun a₂ => relSet l a₁ a₂

/-- **The relational denotation.** -/
noncomputable def tmR (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}) {n : Nat}
    (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) : Expr ζ 0 n → ZFSet.{u}
  | .var v => ρ v
  | .sort l => relU (l.eval ![])
  | .const η ls => εR (.const η ls)
  | .ind η s ls ps is =>
    εR (.ind η s ls
      (fun p => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ps p⟧ ε₂[![]; γ₂]⟦ps p⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦is i⟧ ε₂[![]; γ₂]⟦is i⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (is i))))
  | .ctor η s c ls ps fds recFds =>
    εR (.ctor η s c ls
      (fun p => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ps p⟧ ε₂[![]; γ₂]⟦ps p⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦fds i⟧ ε₂[![]; γ₂]⟦fds i⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (fds i)))
      (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦recFds i⟧ ε₂[![]; γ₂]⟦recFds i⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (recFds i))))
  | .recr η s ls l ps ms mins is maj =>
    εR (.recr η s ls l
      (fun p => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ps p⟧ ε₂[![]; γ₂]⟦ps p⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ps p)))
      (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ms i⟧ ε₂[![]; γ₂]⟦ms i⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ms i)))
      (fun s c => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦mins s c⟧ ε₂[![]; γ₂]⟦mins s c⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (mins s c)))
      (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦is i⟧ ε₂[![]; γ₂]⟦is i⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (is i)))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦maj⟧ ε₂[![]; γ₂]⟦maj⟧)
        (tmR ε₁ ε₂ εR γ₁ γ₂ ρ maj)))
  | .quot η l α r =>
    εR (.quot η l
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦α⟧ ε₂[![]; γ₂]⟦α⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦r⟧ ε₂[![]; γ₂]⟦r⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ r)))
  | .quotMk η l α r a =>
    εR (.quotMk η l
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦α⟧ ε₂[![]; γ₂]⟦α⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦r⟧ ε₂[![]; γ₂]⟦r⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦a⟧ ε₂[![]; γ₂]⟦a⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .quotLift η l₁ l₂ α r β f h a =>
    εR (.quotLift η l₁ l₂
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦α⟧ ε₂[![]; γ₂]⟦α⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦r⟧ ε₂[![]; γ₂]⟦r⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦β⟧ ε₂[![]; γ₂]⟦β⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ β))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦f⟧ ε₂[![]; γ₂]⟦f⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ f))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦h⟧ ε₂[![]; γ₂]⟦h⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ h))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦a⟧ ε₂[![]; γ₂]⟦a⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .quotInd η l α r β f a =>
    εR (.quotInd η l
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦α⟧ ε₂[![]; γ₂]⟦α⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦r⟧ ε₂[![]; γ₂]⟦r⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ r))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦β⟧ ε₂[![]; γ₂]⟦β⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ β))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦f⟧ ε₂[![]; γ₂]⟦f⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ f))
      (ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦a⟧ ε₂[![]; γ₂]⟦a⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ a)))
  | .app f a =>
    Aczel.app (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ f) ε₁[![]; γ₁]⟦a⟧) ε₂[![]; γ₂]⟦a⟧)
      (tmR ε₁ ε₂ εR γ₁ γ₂ ρ a)
  | .lam t b =>
    Aczel.lam ε₁[![]; γ₁]⟦t⟧ fun x₁ => Aczel.lam ε₂[![]; γ₂]⟦t⟧ fun x₂ =>
      Aczel.lam (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ t) x₁) x₂) fun r =>
        tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) b
  | .forallE t b =>
    Aczel.lam ε₁[![]; γ₁]⟦.forallE t b⟧ fun f₁ => Aczel.lam ε₂[![]; γ₂]⟦.forallE t b⟧ fun f₂ =>
      Aczel.pi ε₁[![]; γ₁]⟦t⟧ fun x₁ => Aczel.pi ε₂[![]; γ₂]⟦t⟧ fun x₂ =>
        Aczel.pi (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ t) x₁) x₂) fun r =>
          Aczel.app (Aczel.app (tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) b)
            (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂)
  | .letE _ v b =>
    tmR ε₁ ε₂ εR (Fin.snoc γ₁ ε₁[![]; γ₁]⟦v⟧) (Fin.snoc γ₂ ε₂[![]; γ₂]⟦v⟧)
      (Fin.snoc ρ (tmR ε₁ ε₂ εR γ₁ γ₂ ρ v)) b

section Rename

variable (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

private theorem snoc_comp_lift {m n : Nat} (γ : Fin n → ZFSet.{u}) (r : Ren m n) (x : ZFSet.{u}) :
    Fin.snoc γ x ∘ r.lift = Fin.snoc (γ ∘ r) x := by
  funext v
  cases v using Fin.lastCases <;> simp

theorem tmR_rename {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (r : Ren m n) (e : Expr ζ 0 m) :
    tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e.rename r) = tmR ε₁ ε₂ εR (γ₁ ∘ r) (γ₂ ∘ r) (ρ ∘ r) e := by
  induction e generalizing n <;> simp! [snoc_comp_lift, *]

theorem tmR_wk {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (x₁ x₂ r : ZFSet.{u}) (e : Expr ζ 0 n) :
    tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) e.wk =
      tmR ε₁ ε₂ εR γ₁ γ₂ ρ e := by
  rw [Expr.wk, Expr.wkFrom, tmR_rename]
  congr 1 <;> funext v <;> simp

private theorem denote_substLift' {m n : Nat} (ε : Atom ζ 0 → ZFSet.{u}) (γ : Fin n → ZFSet.{u})
    (σ : Subst ζ 0 m n) (x : ZFSet.{u}) :
    (ε[![]; Fin.snoc γ x]⟦σ.lift ·⟧) = Fin.snoc (ε[![]; γ]⟦σ ·⟧) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

private theorem tmR_substLift {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 m n)
    (x₁ x₂ r : ZFSet.{u}) :
    (tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) <| σ.lift ·) =
      Fin.snoc (tmR ε₁ ε₂ εR γ₁ γ₂ ρ <| σ ·) r := by
  funext v
  cases v using Fin.lastCases with
  | last => simp! [Subst.lift]
  | cast v =>
    simp only [Subst.lift_castSucc, Fin.snoc_castSucc]
    exact tmR_wk ε₁ ε₂ εR γ₁ γ₂ ρ x₁ x₂ r (σ v)

theorem tmR_subst {m n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 m n)
    (e : Expr ζ 0 m) :
    tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e.subst σ) =
      tmR ε₁ ε₂ εR (ε₁[![]; γ₁]⟦σ ·⟧) (ε₂[![]; γ₂]⟦σ ·⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ <| σ ·) e := by
  induction e generalizing n <;> simp! [tmR_substLift, denote_substLift', *]

theorem tmR_inst {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (a : Expr ζ 0 n)
    (e' : Expr ζ 0 (n + 1)) :
    tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst a) =
      tmR ε₁ ε₂ εR (Fin.snoc γ₁ ε₁[![]; γ₁]⟦a⟧) (Fin.snoc γ₂ ε₂[![]; γ₂]⟦a⟧)
        (Fin.snoc ρ (tmR ε₁ ε₂ εR γ₁ γ₂ ρ a)) e' := by
  rw [Expr.inst, tmR_subst]
  congr 1 <;> funext v <;> cases v using Fin.lastCases <;> simp! [Subst.id]

end Rename

end NaturalModel.SetModel
