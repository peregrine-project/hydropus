import EraseProof.Machine.Trav.M.Open

/-!
# The closure of a fragment under application to a variable, without `Nat.rec`

The steps of the traversal at `casesOn` η-expand a short spine and open an alternative that is not a
λ, so they ask the fragment to be closed under application to a free variable. Closure at every term,
`∀ f x, Q f → Q (.app f (.fvar x))`, asks too much: since the fragment is closed under subterms, it
puts `Nat.rec y` into every fragment that holds a `Nat.rec` spine, and no check on the motive holds at
a variable `y`. `FvCl` asks what the steps use:

* `head`: closure at the terms whose head is a constant other than `Nat.rec` (the η-expansion of a
  `casesOn` spine);
* `alt`: a part `Qa` of the fragment that holds every argument of an application (so the
  alternatives) and is closed under opening λs and under application to a variable.

`FvClC` is the variant that does not ask `head` at `Nat.casesOn` either.

Counterpart: none.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Iface14

open EraseProof.Machine.Trav.M

/-- **The closure of a fragment under application to a free variable, as the traversal uses it.**
Counterpart: none. -/
structure FvCl (Q : Lean.Expr → Prop) : Prop where
  head : ∀ f x c us, f.getAppFn = .const c us → c ≠ ``Nat.rec → Q f → Q (.app f (.fvar x))
  alt : ∃ Qa : Lean.Expr → Prop, (∀ x, Qa x → Q x) ∧
    (∀ (z : Name) (A b : Lean.Expr) (bi : BinderInfo) (y : FVarId), Qa (.lam z A b bi) →
      Qa (b.instantiate1' (.fvar y))) ∧
    (∀ f x, Qa f → Qa (.app f (.fvar x))) ∧ ∀ f a, Q (.app f a) → Qa a

/-- **`FvCl` without the short `Nat.casesOn` spines**: `head` is not asked at
`Nat.casesOn` either. A check on the motive of a `Nat.casesOn` spine does not hold at the variable that
the η-expansion of the bare constant gives; the step at `Nat.casesOn` carries its own invariant
(`Iface15.CasesOnOK`). Counterpart: none. -/
structure FvClC (Q : Lean.Expr → Prop) : Prop where
  head : ∀ f x c us, f.getAppFn = .const c us → c ≠ ``Nat.rec → c ≠ ``Nat.casesOn → Q f →
    Q (.app f (.fvar x))
  alt : ∃ Qa : Lean.Expr → Prop, (∀ x, Qa x → Q x) ∧
    (∀ (z : Name) (A b : Lean.Expr) (bi : BinderInfo) (y : FVarId), Qa (.lam z A b bi) →
      Qa (b.instantiate1' (.fvar y))) ∧
    (∀ f x, Qa f → Qa (.app f (.fvar x))) ∧ ∀ f a, Q (.app f a) → Qa a

/-- `FvCl` implies `FvClC`. Counterpart: none. -/
theorem FvCl.toC {Q : Lean.Expr → Prop} (h : FvCl Q) : FvClC Q :=
  ⟨fun f x c us hf hc _ => h.head f x c us hf hc, h.alt⟩

/-- **The weaker premise implies `FvCl`.** Counterpart: none. -/
theorem FvCl.of {Q : Lean.Expr → Prop} (hF : FragLAM Q)
    (h : ∀ f x, Q f → Q (.app f (.fvar x))) : FvCl Q :=
  ⟨fun f x _ _ _ _ => h f x, Q, fun _ h => h, fun _ _ _ _ _ h => hF.lamQ h, h,
    fun f a h => (hF.appQ f a h).2⟩

/-- Every argument of a spine of the fragment is in the part that holds the arguments of
applications. Counterpart: none. -/
theorem args_of_app {Q Qa : Lean.Expr → Prop} (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQa : ∀ f a, Q (.app f a) → Qa a) :
    ∀ {f : Lean.Expr} {as : List Lean.Expr}, Q (as.foldl .app f) → Q f ∧ ∀ a ∈ as, Qa a
  | _, [], h => ⟨h, by simp⟩
  | f, b :: as, h => by
    obtain ⟨h1, h2⟩ := args_of_app hQapp hQa (f := .app f b) (as := as) h
    refine ⟨(hQapp f b h1).1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hQa f _ h1
    · exact h2 a ha

end EraseProof.Machine.Iface14
