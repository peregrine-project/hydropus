import EraseProof.Machine.Iface10.FragR

/-!
# Closure conditions that exclude `Nat.casesOn` spines and `Nat.succ` applications

Two sets of closure conditions on a fragment `Q` of source terms are too strong:

* `not_casesOn_of_fragCasesNM`: suppose that `Q (f a)` implies `Q f` and `Q a` (`hQapp`), that `Q f`
  implies `Q (f x)` for a free variable `x` (the η-expansion of a short spine), and that the
  successor alternative of every `Nat.casesOn` spine of `Q` is a λ. Then `Q` holds no `Nat.casesOn`
  spine with three or more arguments: drop the fourth argument and apply the spine to a free
  variable, which is then the successor alternative and no λ.
* `not_succ_of_hsucc`: suppose `hQapp` and that every `Nat.succ` spine of `Q` has one argument
  (`hsucc`). Then `Q` holds no application of `Nat.succ`: `hQapp` gives the head alone, whose spine
  has no argument.

So the erasure steps for these constructs must admit a free variable as successor alternative and a
`Nat.succ` spine without its argument.

Counterpart: none (the `.machine` encoding of `Nat.casesOn` and `Nat.succ`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface10

open EraseProof.Machine.Trav.M

/-- **No `Nat.casesOn` spine with three or more arguments in a fragment with `hQapp`** that
is closed under application to free variables and whose `Nat.casesOn` spines have a λ as successor
alternative. Counterpart: none. -/
theorem not_casesOn_of_fragCasesNM {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hC : FragCasesNM cfg Q) (us : List Level)
    (m n z : Lean.Expr) (rest : List Lean.Expr) :
    ¬ Q (mkAppN (.const ``Nat.casesOn us) (([m, n, z] ++ rest).toArray)) := by
  intro h
  -- the spine with its first three arguments
  have h3 : Q (mkAppN (.const ``Nat.casesOn us) ([m, n, z].toArray)) := by
    induction rest using List.reverseRecOn with
    | nil => simpa using h
    | append_singleton l a ih =>
      apply ih
      have : mkAppN (.const ``Nat.casesOn us) (([m, n, z] ++ (l ++ [a])).toArray) =
          .app (mkAppN (.const ``Nat.casesOn us) (([m, n, z] ++ l).toArray)) a := by
        rw [← List.append_assoc, mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]
        rfl
      rw [this] at h
      exact (hQapp _ _ h).1
  -- applied to a free variable
  have h4 := hC.fvApp _ ⟨`IFACE10.x⟩ h3
  have h4' : Q (mkAppN (.const ``Nat.casesOn us) ([m, n, z, .fvar ⟨`IFACE10.x⟩].toArray)) := h4
  obtain ⟨nm, A, b, bi, hl⟩ := hC.natLam us ([m, n, z, .fvar ⟨`IFACE10.x⟩]) h4' _ rfl
  cases hl

/-- **No application of `Nat.succ` in a fragment with `hQapp` and `hsucc`.** Counterpart: none. -/
theorem not_succ_of_hsucc {Q : Lean.Expr → Prop} (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → (Steps.spineArgs e).length = 1)
    (us : List Level) (a : Lean.Expr) : ¬ Q (.app (.const ``Nat.succ us) a) := by
  intro h
  have h1 := hsucc _ us (hQapp _ _ h).1 rfl
  simp [Steps.spineArgs] at h1

/-- A `Nat.succ` application reachable from a term through λ bodies (opened at the free variable
`⟨IFACE10.y⟩`, `instantiate1'`), metadata and the two sides of applications. -/
def succReachB : Nat → Lean.Expr → Bool
  | 0, _ => false
  | k + 1, .app f a =>
    (match f with
      | .const c _ => c == ``Nat.succ
      | _ => false) || succReachB k f || succReachB k a
  | k + 1, .lam _ _ b _ => succReachB k (b.instantiate1' (.fvar ⟨`IFACE10.y⟩))
  | k + 1, .mdata _ e => succReachB k e
  | _ + 1, _ => false

/-- **A term with a reachable `Nat.succ` application is in no fragment** with `hQapp`, `hQl`,
`hQm` and `hsucc` (`not_succ_of_hsucc` along the path). Counterpart: none. -/
theorem not_Q_of_succReachB {Q : Lean.Expr → Prop} (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → (Steps.spineArgs e).length = 1) :
    ∀ (k : Nat) (e : Lean.Expr), succReachB k e = true → ¬ Q e
  | 0, _, h, _ => by simp [succReachB] at h
  | k + 1, .app f a, h, hq => by
    simp only [succReachB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · split at h
      · rename_i c us
        simp only [beq_iff_eq] at h
        subst h
        exact not_succ_of_hsucc hQapp hsucc us a hq
      · cases h
    · exact not_Q_of_succReachB hQapp hQl hQm hsucc k f h (hQapp _ _ hq).1
    · exact not_Q_of_succReachB hQapp hQl hQm hsucc k a h (hQapp _ _ hq).2
  | k + 1, .lam _ _ b _, h, hq =>
    not_Q_of_succReachB hQapp hQl hQm hsucc k _ h (hQl hq)
  | k + 1, .mdata _ e, h, hq => not_Q_of_succReachB hQapp hQl hQm hsucc k e h (hQm hq)
  | _ + 1, .bvar _, h, _ | _ + 1, .fvar _, h, _ | _ + 1, .mvar _, h, _ | _ + 1, .sort _, h, _
  | _ + 1, .const _ _, h, _ | _ + 1, .forallE .., h, _ | _ + 1, .letE .., h, _
  | _ + 1, .lit _, h, _ | _ + 1, .proj .., h, _ => by simp [succReachB] at h

end EraseProof.Machine.Iface10
