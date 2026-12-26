import LcnfProof.Keq.SimNat

/-!
# Join points

A non-tail `match` is compiled to a join point `jp j y := body; k` whose alternatives in `k` end
in `jmp j x`. The kernel term is the β-redex `(fun y => b) s`: `k` computes the value of `s`, and
the jump passes it to `b`. The code relation carries the stack `κ` of the join points that the tail
positions of the code jump to, each with the body `b` of its λ (`KStack`). `Kont` is the kernel
side of the stack (the value reached from the value of the term through the continuations), and
`KOK` the run-time side (each join point is bound to a closure that computes its continuation).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The join points that tail positions jump to, innermost first, with the body of the kernel λ
that receives the value. -/
abbrev KStack := List (FVarId × Expr)

/-- The kernel value `v` reached from the value `ve` through the continuations of `κ`. -/
def Kont (σ : EvalEnv) (C : Expr → Expr → Prop) (θ : List (FVarId × Expr)) :
    KStack → Expr → Expr → Prop
  | [], ve, v => v = ve
  | (_, b) :: κ, ve, v =>
    ∃ ve', SrcEval σ C ((substF θ 1 b).instantiate1' ve) ve' ∧ Kont σ C θ κ ve' v

/-- Each join point of `κ` is bound in `ρ` to a closure with one parameter whose run, on a value
related to a result `s`, is related to the value reached from `b[s]` through the rest of the
stack. -/
def KOK (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (θ : List (FVarId × Expr)) (ρ : Env) :
    KStack → Prop
  | [] => True
  | (j, b) :: κ =>
    (∃ ρd y body, ρ.find? j = some (.clo ρd [y] body) ∧
      ∀ s w ve v, SimIota.Res σ C s → VRel σ s w →
        SrcEval σ C ((substF θ 1 b).instantiate1' s) ve → Kont σ C θ κ ve v →
        ∃ n w', evalCode P n (bindParams ρd [y] [w]) body = .ok w' ∧ VRel σ v w') ∧
    KOK σ C P θ ρ κ

/-- No variable of `ys` occurs in the continuations of `κ`. -/
def KFresh (κ : KStack) (ys : List FVarId) : Prop := ∀ y ∈ ys, ∀ jb ∈ κ, fvOcc y jb.2 = false

theorem Kont.ext {θ θ' : List (FVarId × Expr)}
    (h : ∀ jb ∈ κ, ∀ q, fvOcc q jb.2 = true → sfind θ q = sfind θ' q) :
    ∀ {ve v : Expr}, Kont σ C θ κ ve v → Kont σ C θ' κ ve v := by
  induction κ with
  | nil => exact id
  | cons jb κ ih =>
    intro ve v hk
    obtain ⟨ve', h1, h2⟩ := hk
    refine ⟨ve', ?_, ih (fun jb' hm => h jb' (List.mem_cons_of_mem _ hm)) h2⟩
    rwa [← substF_ext jb.2 1 (h jb List.mem_cons_self)]

theorem KOK.ext {P : Prog} {θ θ' : List (FVarId × Expr)} {ρ : Env}
    (h : ∀ jb ∈ κ, ∀ q, fvOcc q jb.2 = true → sfind θ q = sfind θ' q) :
    KOK σ C P θ ρ κ → KOK σ C P θ' ρ κ := by
  induction κ with
  | nil => exact id
  | cons jb κ ih =>
    intro hk
    obtain ⟨⟨ρd, y, body, hj, hrun⟩, hrest⟩ := hk
    have h' : ∀ jb' ∈ κ, ∀ q, fvOcc q jb'.2 = true → sfind θ q = sfind θ' q :=
      fun jb' hm => h jb' (List.mem_cons_of_mem _ hm)
    refine ⟨⟨ρd, y, body, hj, fun s w ve v hs hv hb hk => ?_⟩, ih h' hrest⟩
    refine hrun s w ve v hs hv ?_ (Kont.ext (fun jb' hm q hq => (h' jb' hm q hq).symm) hk)
    rwa [substF_ext jb.2 1 (h jb List.mem_cons_self)]

/-- The stack is unchanged by a substitution extended by variables that do not occur in it. -/
theorem kfresh_ext {κ : KStack} {ys : List FVarId} (hf : KFresh κ ys) {θ : List (FVarId × Expr)}
    (es : List Expr) :
    ∀ jb ∈ κ, ∀ q, fvOcc q jb.2 = true → sfind θ q = sfind ((ys.zip es).reverse ++ θ) q := by
  intro jb hm q hq
  have hq' : q ∉ ys := fun hy => by rw [hf q hy jb hm] at hq; cases hq
  exact (lk_bind_notin ys es θ hq').symm

theorem KOK.weaken {P : Prog} {θ : List (FVarId × Expr)} {ρ ρ' : Env}
    (hρ : ∀ j c, ρ.find? j = some c → ρ'.find? j = some c) :
    ∀ {κ : KStack}, KOK σ C P θ ρ κ → KOK σ C P θ ρ' κ
  | [], _ => trivial
  | (_, _) :: _, ⟨⟨ρd, y, body, hj, hrun⟩, hrest⟩ =>
    ⟨⟨ρd, y, body, hρ _ _ hj, hrun⟩, KOK.weaken hρ hrest⟩

theorem KOK.cons {P : Prog} {θ : List (FVarId × Expr)} {ρ : Env} {κ : KStack}
    (h : KOK σ C P θ ρ κ) {x : FVarId} (hx : ρ.find? x = none) (w : Val) :
    KOK σ C P θ ((x, w) :: ρ) κ :=
  KOK.weaken (fun j c hj => by
    have hjx : j ≠ x := by intro e; subst e; rw [hx] at hj; cases hj
    rw [Env.find?_cons_ne hjx]; exact hj) h

theorem KOK.bindParams {P : Prog} {θ : List (FVarId × Expr)} {ρ : Env} {κ : KStack}
    (h : KOK σ C P θ ρ κ) {ps : List FVarId} (hfresh : ∀ y ∈ ps, Env.find? ρ y = none)
    (ws : List Val) : KOK σ C P θ (LcnfProof.bindParams ρ ps ws) κ :=
  KOK.weaken (fun j c hj => by
    have hjx : j ∉ ps := by intro hm; rw [hfresh j hm] at hj; cases hj
    rw [← hj]; exact lk_bind_notin ps ws ρ hjx) h

/-- `SrcEval` on a β-redex: the argument evaluates, and the body at its value. -/
theorem srcEval_app_lam_inv {n : Name} {A b s v : Expr} {bi : BinderInfo}
    (h : SrcEval σ C (.app (.lam n A b bi) s) v) :
    ∃ s', SrcEval σ C s s' ∧ SrcEval σ C (b.instantiate1' s') v := by
  have hhead : ∀ c us, (Expr.app (.lam n A b bi) s).getAppFn ≠ .const c us := by
    intro c us hc; cases hc
  generalize hE : Expr.app (.lam n A b bi) s = E at h
  cases h with
  | beta _ hG ha hbody =>
    cases hE
    have := srcEval_lam_inv hG
    cases this
    exact ⟨_, ha, hbody⟩
  | appCong _ hG hblk =>
    cases hE
    have := srcEval_lam_inv hG
    subst this
    exact absurd (by simp [BlocksCong]) hblk
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne hhead)

end LcnfProof.Keq
