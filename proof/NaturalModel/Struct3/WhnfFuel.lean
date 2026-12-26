import Metalean.Frontend.Slow.Whnf

set_option autoImplicit false

/-!
# Weak-head reduction with fuel, with its reduction sequence

`whnfF E fuel e` reduces `e` by β and ι at the head (and in the major premise of a recursor), at
most `fuel` nested calls, and returns the reduct with a proof of `E ⊢ e ⤳* e₂`. The ι-step is
metalean's `Frontend.Slow.iotaStep`, which compares the heads of the recursor and the constructor by
decidable equality. Unlike metalean's `Frontend.Slow.whnfCore` (a `partial def`), `whnfF` is
structural in the fuel, so the kernel evaluates it. `redTo_sound` turns a kernel evaluation of
`redTo E fuel a b = true` into `E ⊢ a ⤳* b`, and `WHRedS.defeq` into a conversion.
-/

namespace NaturalModel.Struct3.WhnfFuel

open Metalean

section whnf

open Relation

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

/-- Weak-head reduction by β and ι, at most `fuel` nested calls, with the reduction sequence.
The ι-step is metalean's `Frontend.Slow.iotaStep`; a node that does not reduce is returned. -/
def whnfF {n : Nat} : Nat → (e : Expr ζ ℓ n) → {e₂ : Expr ζ ℓ n // E ⊢ e ⤳* e₂}
  | 0, e => ⟨e, .refl⟩
  | k + 1, .app f a =>
    match whnfF k f with
    | ⟨.lam _ e', h₁⟩ =>
      let r := whnfF k (e'.inst a)
      ⟨r.1, (WHRedS.frame (.app a) h₁).trans ((ReflTransGen.single .beta).trans r.2)⟩
    | ⟨f₂, h₁⟩ => ⟨.app f₂ a, WHRedS.frame (.app a) h₁⟩
  | k + 1, .recr η s ls l ps ms mins is maj =>
    let r₁ := whnfF k maj
    match Frontend.Slow.iotaStep E η s ls l ps ms mins is r₁.1 with
    | some ⟨e₂, hι⟩ =>
      let r₂ := whnfF k e₂
      ⟨r₂.1, (WHRedS.frame (.recr η s ls l ps ms mins is) r₁.2).trans
        ((ReflTransGen.single hι).trans r₂.2)⟩
    | none => ⟨.recr η s ls l ps ms mins is r₁.1, WHRedS.frame (.recr η s ls l ps ms mins is) r₁.2⟩
  | _ + 1, e => ⟨e, .refl⟩

/-- `whnfF` reaches `b` from `a` (syntactic comparison by `Expr`'s decidable equality). -/
def redTo (E : Env ζ) {n : Nat} (fuel : Nat) (a b : Expr ζ ℓ n) : Bool :=
  decide ((whnfF E fuel a).1 = b)

theorem redTo_sound {n : Nat} {fuel : Nat} {a b : Expr ζ ℓ n} (h : redTo E fuel a b = true) :
    E ⊢ a ⤳* b := by
  unfold redTo at h
  exact of_decide_eq_true h ▸ (whnfF E fuel a).2

end whnf

end NaturalModel.Struct3.WhnfFuel
