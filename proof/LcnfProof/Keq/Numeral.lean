import LcnfProof.Keq.SimConv

/-!
# Numerals in the kernel semantics

Numerals (`NatShape`: a raw literal, `Nat.zero`, `Nat.succ` of a numeral) evaluate only to
themselves (`numeral_fixed`), are results (`numeral_res`), and have no free or loose bound
variables (`lift_numeral`, `inst_numeral`, `substF_numeral`). `numVal` reads the number of a
numeral; `eq_of_fixed` identifies the values of arguments that evaluate only to themselves. These are the facts that the premise
of the successor rule of `VConv` (every value of the argument of `Nat.succ` is a numeral) needs for a function on
numbers.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem lift_numeral : ∀ {t : Expr}, NatShape t → ∀ s d, t.liftLooseBVars' s d = t
  | _, .lit _, _, _ => rfl
  | _, .zero, _, _ => rfl
  | _, .succ h, s, d => by simp only [Expr.liftLooseBVars', lift_numeral h s d]

theorem inst_numeral : ∀ {t : Expr}, NatShape t → ∀ z d, t.instantiate1' z d = t
  | _, .lit _, _, _ => rfl
  | _, .zero, _, _ => rfl
  | _, .succ h, z, d => by simp only [Expr.instantiate1', inst_numeral h z d]

theorem substF_numeral : ∀ {t : Expr}, NatShape t → ∀ θ k, substF θ k t = t
  | _, .lit _, _, _ => rfl
  | _, .zero, _, _ => rfl
  | _, .succ h, θ, k => by simp only [substF, substF_numeral h θ k]

/-- A numeral evaluates to itself only. -/
theorem numeral_fixed {P : Prog} (hN : NatOK σ P) : ∀ {t : Expr}, NatShape t → SimIota.Fixed σ C t
  | _, .lit _, w, h => srcEval_lit_inv h
  | _, .zero (us := us), w, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.zero
    obtain ⟨vs, hl, -, rfl⟩ := srcEval_ctor_inv (as := []) (us := us) hc hN.zeroCases
      (by simp [hp, hf]) h
    cases vs with
    | nil => rfl
    | cons => cases hl
  | _, .succ (us := us) (a := a) ha, w, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    have h' : SrcEval σ C (mkAppN (.const ``Nat.succ us) [a].toArray) w := h
    obtain ⟨vs, hl, hargs, rfl⟩ := srcEval_ctor_inv (as := [a]) hc hN.succCases
      (by simp [hp, hf]) h'
    match vs, hl with
    | [a'], _ =>
      have := numeral_fixed hN ha a' (hargs 0 a a' rfl rfl)
      subst this
      rfl

/-- A numeral is a result. -/
theorem numeral_res {P : Prog} (hN : NatOK σ P) : ∀ {t : Expr}, NatShape t → SimIota.Res σ C t
  | _, .lit _ => by
    refine .mk .lit (numeral_fixed hN (.lit _)) ?_
    intro c us cv as _ hx
    exact absurd hx (mkAppN_const_ne (fun _ _ h => by cases h))
  | _, .zero (us := us) => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.zero
    refine .mk (.ctor (args := []) hc (by simp [hp, hf])) (numeral_fixed hN .zero) ?_
    intro c us' cv' as _ hx
    obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj (as := []) hx
    intro a ha; cases ha
  | _, .succ (us := us) (a := a) ha => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    refine .mk (.ctor (args := [a]) hc (by simp [hp, hf])) (numeral_fixed hN (.succ ha)) ?_
    intro c us' cv' as _ hx
    obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj (as := [a]) hx
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact numeral_res hN ha

/-- The number a numeral denotes. -/
def numVal : Expr → Nat
  | .lit (.natVal n) => n
  | .app _ a => numVal a + 1
  | _ => 0

/-- Arguments that evaluate only to themselves are their own values. -/
theorem eq_of_fixed {as vs : List Expr} (hfix : ∀ a ∈ as, SimIota.Fixed σ C a)
    (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) : vs = as := by
  refine List.ext_getElem hl.symm fun i h1 h2 => ?_
  exact hfix _ (List.getElem_mem h2) _
    (hargs i _ _ (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1))

end LcnfProof.Keq
