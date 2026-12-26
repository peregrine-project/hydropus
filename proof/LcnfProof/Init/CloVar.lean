import LcnfProof.Init.CloSim

/-!
# The application of a function-typed variable

A parameter of function type (P1Sieve's `P.filter f l`, whose code applies `f` to the head of the
list) is bound in the kernel substitution to a closed λ and at run time to a closure. `SubstRel`
(`Keq/SimVar.lean:23`) asks `VRel` of every substituted variable, which has no case for a λ and a
closure; the function-typed variables are therefore kept apart: `FunRel Φ ρ` holds when each
`(f, t, lam) ∈ Φ` has a closed kernel value `lam` and a run-time value related to it by `LRel` at
`t` (`Init/CloRel.lean`). The kernel substitution of a term is `phiSubst Φ ++ θ`, with `θ` related
by `SubstRel`.

`appVar_sim`: the simulation case of `let r := f x₁ … xₖ` for such a variable, from `appL_sim`
(`Init/CloSim.lean`), when the arguments do not mention the function-typed variables.
`FunRel.cons`: a closure bound to a fresh variable (created by `fun`, its `LRel` property by
`lrel_clo_arrs`) extends the relation; `funRel_bind`: the function-typed parameters of a call, bound
by `bindParams`, satisfy it in the callee's environment, and `funRel_var` gives that premise for a
function-typed variable passed on, and `funRel_call` composes the two for a call whose
function-typed arguments are the caller's function-typed variables (step (iii)); `FunRel.mono`: it holds in an environment that keeps the
bindings of the function-typed variables. This is the
steps (ii)–(iv) and the binding part of (i); the substitution
relation of `vcode_sim` with function-typed variables (i) and the rules of `VCode` and `chk` are not
done.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.CloVar

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The kernel substitution of the function-typed variables. -/
def phiSubst (Φ : List (FVarId × FTy × Expr)) : List (FVarId × Expr) :=
  Φ.map fun x => (x.1, x.2.2)

/-- Each function-typed variable has a closed kernel value and a run-time value related to it at
its run-time type. -/
def FunRel (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (Φ : List (FVarId × FTy × Expr))
    (ρ : Env) : Prop :=
  ∀ f t lam, (f, t, lam) ∈ Φ →
    (∀ q, fvOcc q lam = false) ∧ ∃ fv, ρ.find? f = some fv ∧ LRel σ C P t lam fv

theorem sfind_append_notin {θ' θ : List (FVarId × Expr)} {q : FVarId}
    (h : ∀ x ∈ θ', x.1 ≠ q) : sfind (θ' ++ θ) q = sfind θ q := by
  unfold sfind
  rw [List.find?_append]
  have : θ'.find? (·.1 == q) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using h x hx
  rw [this]
  rfl

/-- A term without the function-typed variables has the same substitution. -/
theorem substF_phi {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {e : Expr}
    (h : ∀ x ∈ Φ, fvOcc x.1 e = false) (k : Nat) :
    substF (phiSubst Φ ++ θ) k e = substF θ k e := by
  apply substF_ext e k
  intro q hq
  apply sfind_append_notin
  intro x hx
  simp only [phiSubst, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  intro heq
  have := h y hy
  rw [heq] at this
  rw [this] at hq
  cases hq

/-- **The application of a function-typed variable** (`let r := f x₁ … xₖ`, the denotation
`.app (.var f) ds`): when `f` is bound in `Φ` to the λ `lam` at `data ⇒ … ⇒ data`, the arguments
match the kernel arguments (`VConvL`) and do not mention the function-typed variables, and the
kernel spine `lam e₁ … eₖ` evaluates through its prefixes at values of the arguments under the
whole substitution `phiSubst Φ ++ θ`, the application denotes a value related to the spine's
value. -/
theorem appVar_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {N : List FVarId} {R : RCtx}
    {Φ : List (FVarId × FTy × Expr)} {f : FVarId} {lam : Expr} {as : List FTy}
    {ds : List Den} {es : List Expr}
    (hdata : ∀ a ∈ as, a = .data none) (hlen : as.length = es.length)
    (hl : VConvL σ C P N R ds es) (hocc : ∀ e ∈ es, ∀ x ∈ Φ, fvOcc x.1 e = false)
    {θ : List (FVarId × Expr)} {ρ : Env} (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ)
    (hsr : SubstRel σ C θ ρ) (hrh : RecHyp σ C P R θ)
    (hΦ : FunRel σ C P Φ ρ) (hmem : (f, FTy.arrs as (.data none), lam) ∈ Φ)
    {vs : List Expr} (hvl : es.length = vs.length)
    (hargs : ∀ (i : Nat) a v, (es.map (substF (phiSubst Φ ++ θ) 0))[i]? = some a → vs[i]? = some v →
      SrcEval σ C a v)
    {v : Expr} (hsp : SpineEval σ C lam vs v) :
    ∃ w, DenVal P ρ (.app (.var f) ds) w ∧ VRel σ v w := by
  obtain ⟨hcl, fv, hfv, hlr⟩ := hΦ f _ lam hmem
  have hes : es.map (substF (phiSubst Φ ++ θ) 0) = es.map (substF θ 0) :=
    List.map_congr_left fun e he => substF_phi (fun x hx => hocc e he x hx) 0
  rw [hes] at hargs
  have hlam : substF θ 0 lam = lam := substF_closed hcl θ 0
  exact appL_sim hwf hN hdata hlen hl hne hty hsr hrh (f := .var f) (h := lam) (.var hfv)
    (by rw [hlam]; exact hlr) hvl hargs (by rw [hlam]; exact hsp)

/-- `FunRel` holds in an environment that keeps the bindings of the function-typed variables. -/
theorem FunRel.mono {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ ρ' : Env}
    (h : FunRel σ C P Φ ρ) (hk : ∀ x ∈ Φ, ρ'.find? x.1 = ρ.find? x.1) : FunRel σ C P Φ ρ' := by
  intro f t lam hm
  obtain ⟨hc, fv, hfv, hl⟩ := h f t lam hm
  exact ⟨hc, fv, by rw [hk _ hm]; exact hfv, hl⟩

theorem find_cons_ne {ρ : Env} {x y : FVarId} {w : Val} (h : x ≠ y) :
    Env.find? ((x, w) :: ρ) y = ρ.find? y := by
  simp [Env.find?, h]

/-- **A closure bound to a fresh variable extends `FunRel`**: the closure created by `fun f ps :=
body` (whose `LRel` property `lrel_clo_arrs` gives at the kernel λ under the substitution) bound
to `f` at run time, with the closed kernel λ. -/
theorem FunRel.cons {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env} {f : FVarId} {t : FTy}
    {lam : Expr} {w : Val} (h : FunRel σ C P Φ ρ) (hfresh : ∀ x ∈ Φ, x.1 ≠ f)
    (hcl : ∀ q, fvOcc q lam = false) (hlr : LRel σ C P t lam w) :
    FunRel σ C P ((f, t, lam) :: Φ) ((f, w) :: ρ) := by
  intro g u m hm
  rcases List.mem_cons.mp hm with he | hm
  · cases he
    exact ⟨hcl, w, by simp [Env.find?], hlr⟩
  · obtain ⟨hc, fv, hfv, hl⟩ := h g u m hm
    refine ⟨hc, fv, ?_, hl⟩
    rw [find_cons_ne (fun he => hfresh _ hm he.symm)]
    exact hfv

theorem find_bindParams_get {ρ : Env} : ∀ {ps : List FVarId} {ws : List Val}, ps.Nodup →
    ps.length = ws.length → ∀ i (h : i < ps.length), (bindParams ρ ps ws).find? ps[i] = ws[i]?
  | [], _, _, _, i, h => by simp at h
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | p :: ps, w :: ws, hnd, hl, i, h => by
    rw [← bindParams_cons1]
    have hp : p ∉ ps := (List.nodup_cons.mp hnd).1
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero, List.getElem?_cons_zero]
      have hn : (bindParams (bindParams ρ [p] [w]) ps ws).find? p = (bindParams ρ [p] [w]).find? p := by
        simp only [bindParams, Env.find?]
        exact lk_bind_notin ps ws _ hp
      rw [hn]
      simp [bindParams, Env.find?]
    | i + 1 =>
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
      exact find_bindParams_get (List.nodup_cons.mp hnd).2 (by simpa using hl) i (by simpa using h)

/-- **The function-typed parameters of a call**: when each `(f, t, lam) ∈ Φ` is a parameter `ps[i]`
whose argument `ws[i]` is related to the closed λ `lam` at `t`, `FunRel` holds in the callee's
environment `bindParams ρ ps ws`. -/
theorem funRel_bind {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env} {ps : List FVarId}
    {ws : List Val} (hnd : ps.Nodup) (hl : ps.length = ws.length)
    (h : ∀ x ∈ Φ, (∀ q, fvOcc q x.2.2 = false) ∧
      ∃ (i : Nat) (hi : i < ps.length) (w : Val), ps[i] = x.1 ∧ ws[i]? = some w ∧
        LRel σ C P x.2.1 x.2.2 w) :
    FunRel σ C P Φ (bindParams ρ ps ws) := by
  intro f t lam hm
  obtain ⟨hcl, i, hi, w, hpi, hwi, hlr⟩ := h _ hm
  refine ⟨hcl, w, ?_, hlr⟩
  have := find_bindParams_get (ρ := ρ) hnd hl i hi
  rw [hpi] at this
  rw [this]
  exact hwi

/-- **A function-typed variable passed on** (the recursive call `P.filter f tail`): its run-time
value is the one `FunRel` relates to its closed kernel λ, the premise of `funRel_bind` for the
callee. -/
theorem funRel_var {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env} {f : FVarId} {t : FTy}
    {lam : Expr} {w : Val} (h : FunRel σ C P Φ ρ) (hm : (f, t, lam) ∈ Φ)
    (hw : DenVal P ρ (.var f) w) : (∀ q, fvOcc q lam = false) ∧ LRel σ C P t lam w := by
  obtain ⟨hcl, fv, hfv, hl⟩ := h f t lam hm
  cases hw with
  | var hw' =>
    rw [hfv] at hw'
    cases hw'
    exact ⟨hcl, hl⟩

/-- **The function-typed parameters of a call on function-typed variables** (the recursive call
`P.filter f tail`): when the `j`-th parameter `ps[j]` of the callee is function-typed in `Φ'` and
the `j`-th argument is a function-typed variable of the caller with the same type and kernel value,
the callee's environment `bindParams ρ' ps ws`, at the values `ws` the arguments denote, satisfies
`FunRel Φ'`. -/
theorem funRel_call {P : Prog} {Φ Φ' : List (FVarId × FTy × Expr)} {ρ ρ' : Env} {ps : List FVarId}
    {ds : List Den} {ws : List Val} (hΦ : FunRel σ C P Φ ρ) (hd : DenValL P ρ ds ws)
    (hnd : ps.Nodup) (hl : ps.length = ws.length)
    (h : ∀ x ∈ Φ', ∃ (i : Nat) (hi : i < ps.length) (g : FVarId), ps[i] = x.1 ∧
      ds[i]? = some (.var g) ∧ (g, x.2.1, x.2.2) ∈ Φ) :
    FunRel σ C P Φ' (bindParams ρ' ps ws) := by
  apply funRel_bind hnd hl
  intro x hx
  obtain ⟨i, hi, g, hpi, hdi, hg⟩ := h x hx
  obtain ⟨w, hwi, hw⟩ := DenValL.getElem? hd hdi
  obtain ⟨hcl, hlr⟩ := funRel_var hΦ hg hw
  exact ⟨hcl, i, hi, w, hpi, hwi, hlr⟩

end LcnfProof.Init.CloVar
