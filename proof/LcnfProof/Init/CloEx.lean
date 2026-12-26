import LcnfProof.Init.CloSim

/-!
# The logical relation on a closure, both halves of the fundamental lemma

A non-vacuity check of `Init/CloRel.lean` and `Init/CloSim.lean`: the closure of the local function
`fun y := return y` (empty environment) is related to the kernel λ `fun x => x` at `data ⇒ data`
(`lrel_clo`, the code relation of the body by the `return` and variable rules), and its
application to the number `3` gives a result related to the kernel value of `(fun x => x) 3`
(`LRel.appN`, the kernel spine by the β rule of the source evaluation).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure

namespace LcnfProof.Init.CloEx

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The parameter of the local function. -/
def y : FVarId := ⟨`cloEx.y⟩

/-- The kernel identity on `Nat`. -/
def idK : Expr := .lam `x (.const ``Nat []) (.bvar 0) .default

theorem idK_rel {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    LRel σ C P (.arr (.data none) (.data none)) idK (.clo [] [y] (.return y)) := by
  have hb : VCode σ C P [] RCtx.none [] [] ((Expr.bvar 0).instantiate1' (.fvar y)) (.return y) := by
    show VCode σ C P [] RCtx.none [] [] (.fvar y) (.return y)
    exact .ret .var
  have h := lrel_clo (θ := []) (ρ := []) (n := `x) (T := .const ``Nat []) (bi := .default) hwf hN hb
    rfl rfl (.mk fun x w hx => by simp [Env.find?] at hx) (fun x hx => absurd (by simp [look]) hx)
    (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun p a hp => by simp [sfind] at hp) trivial rfl
    (fun ws => by
      cases ws with
      | nil => exact .ret
      | cons w ws => exact .ret)
  simpa [substF, idK] using h

/-- The kernel spine `idK 3` evaluates to `3`. -/
theorem idK_three : SpineEval σ C idK [.lit (.natVal 3)] (.lit (.natVal 3)) := by
  refine .cons ?_ ?_ .nil
  · refine .beta ?_ (.atom trivial) .lit ?_
    · rintro ⟨c, us, ar, h1, -, -⟩
      simp [idK, Expr.getAppFn] at h1
    · show SrcEval σ C ((Expr.bvar 0).instantiate1' (.lit (.natVal 3))) (.lit (.natVal 3))
      exact .lit
  · exact SimIota.res_of_eval (C := C) (σ := σ) (.lit (k := 3))

/-- **Application of the related closure to `3`.** -/
theorem idK_app (C : Expr → Expr → Prop) {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∃ n r, applyVal P n (.clo [] [y] (.return y)) [.nat 3] = .ok r ∧
      VRel σ (.lit (.natVal 3)) r := by
  have hl : LRelL σ C P [.data none] [.lit (.natVal 3)] [.nat 3] :=
    .cons (SimIota.res_of_eval (C := C) (σ := σ) (.lit (k := 3))) (.lit 3) .nil
  obtain ⟨n, r, h1, h2⟩ := LRel.appN (as := [.data none]) (b := .data none)
    (idK_rel (C := C) hwf hN) hl idK_three
  exact ⟨n, r, h1, h2⟩

end LcnfProof.Init.CloEx
