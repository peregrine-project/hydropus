import LcnfProof.Init.CloVar
import LcnfProof.Init.SrcSelf

/-!
# Code with function-typed variables

The simulation of `vcode_sim` (`Keq/SimVar.lean`) relates the variables of the code to kernel values
by `SubstRel`, which asks `VRel` of every substituted variable; `VRel` has no case for a λ and a
closure. Code whose variables include function-typed ones (a parameter `f : Nat → Bool` of
a list filter, a closure created by `fun`) is related here by a semantic relation that keeps
those variables apart, as `Init/CloVar.lean` proposes: the kernel substitution is `phiSubst Φ ++ θ`,
with `θ` related to the run-time environment by `SubstRel` and each `(f, t, lam) ∈ Φ` bound at run
time to a value related to the λ `lam` by `LRel` at the run-time type `t` (`FRel`).

`FSem H Φ N R e c` is the conclusion of `vcode_sim` for such code (no join-point stack), with the
bound `B` of the decreasing argument and the hypothesis `H B` on the calls of a declaration to
itself in place of `RecHyp`. It is closed under the forms of A-normal code:

* `fsem_of_vcode`: code without function-typed variables in its kernel term, by `vcode_sim`;
* `fsem_let`: `let x := v; k` where the kernel term splits at a strict subterm `a` whose value the
  value `v` computes (`Split`, `VSem`);
* `vsem_appVar`: the application of a function-typed variable to data variables (`LRel.appN`);
* `vsem_call`: a call whose arguments are data variables and function-typed variables, from the
  semantics of the callee on related arguments (`CallSem`);
* `fsem_cases`: `cases` on a data variable, with the alternatives related as in `vcode_sim`.

`CallSem` for a declaration with function-typed parameters follows from `FSem` of its body by
induction on the size of the decreasing argument (`Init/FunRec.lean`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunParam

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## The function-typed variables -/

/-- The kernel value is a λ (the value of a `fun`, or of a parameter that received one). -/
def IsLam (e : Expr) : Prop := ∃ n T b bi, e = .lam n T b bi

/-- The variables of `Φ`. -/
def dom (Φ : List (FVarId × FTy × Expr)) : List FVarId := Φ.map (·.1)

/-- The kernel term of a variable of `Φ` at the run-time type `t`: a result at a constructor type
(a constructor spine with function-typed fields), a λ at the other types, at a function type with
at least as many leading binders as `t` has arrows (`arrArity`, as `LamOK` for a constructor
field). -/
def KVal (σ : EvalEnv) (C : Expr → Expr → Prop) : FTy → Expr → Prop
  | .ctor _ _, e => SimIota.Res σ C e
  | .data _, e => IsLam e
  | .arr a r, e => IsLam e ∧ arrArity (.arr a r) ≤ lamArity e

theorem isLam_res {e : Expr} (h : IsLam e) : SimIota.Res σ C e := by
  obtain ⟨n, T, b, bi, rfl⟩ := h
  exact .mk .lam (fun w hw => srcEval_lam_inv hw) (fun c us cv as _ he =>
    absurd he (mkAppN_const_ne (e := .lam n T b bi) (fun _ _ h => by simp [Expr.getAppFn] at h)))

theorem KVal.of_isLam {t : FTy} {e : Expr} (h : IsLam e) (ha : arrArity t ≤ lamArity e) :
    KVal σ C t e := by
  cases t with
  | ctor => exact isLam_res h
  | data => exact h
  | arr => exact ⟨h, ha⟩

theorem KVal.isLam {t : FTy} {e : Expr} (h : KVal σ C t e) (ht : ∀ c fs, t ≠ .ctor c fs) :
    IsLam e := by
  cases t with
  | ctor c fs => exact absurd rfl (ht c fs)
  | data => exact h
  | arr => exact h.1

theorem KVal.arity {t : FTy} {e : Expr} (h : KVal σ C t e) : arrArity t ≤ lamArity e := by
  cases t with
  | ctor => simp [arrArity]
  | data => simp [arrArity]
  | arr => exact h.2

theorem arrArity_arrs : ∀ (as : List FTy) (b : FTy), arrArity (FTy.arrs as b) = as.length + arrArity b
  | [], b => by simp [FTy.arrs]
  | a :: as, b => by simp only [FTy.arrs, arrArity, arrArity_arrs as b, List.length_cons]; omega

/-- The arity of the substituted kernel λ of a closure of `k` parameters with a data result. -/
theorem arity_arrs_substF {as : List FTy} {x : Option Total.RTy} {lam : Expr}
    {θ : List (FVarId × Expr)} (h : as.length ≤ lamArity lam) :
    arrArity (FTy.arrs as (.data x)) ≤ lamArity (substF θ 0 lam) := by
  rw [arrArity_arrs]
  simpa [arrArity] using le_trans h (lamArity_substF θ lam 0)

theorem KVal.isLam_arrs {as : List FTy} {x : Option Total.RTy} {e : Expr}
    (h : KVal σ C (FTy.arrs as (.data x)) e) : IsLam e := by
  cases as with
  | nil => exact h
  | cons => exact h.1

theorem KVal.res {t : FTy} {e : Expr} (h : KVal σ C t e) : SimIota.Res σ C e := by
  cases t with
  | ctor => exact h
  | data => exact isLam_res h
  | arr => exact isLam_res h.1

theorem KVal.fixed {t : FTy} {e : Expr} (h : KVal σ C t e) : SimIota.Fixed σ C e := by
  cases KVal.res h with | mk _ hfx _ => exact hfx

/-- Each function-typed variable of `Φ` is bound at run time to a value related by `LRel` to its
kernel term (`KVal`). -/
def FRel (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (Φ : List (FVarId × FTy × Expr))
    (ρ : Env) : Prop :=
  ∀ f t lam, (f, t, lam) ∈ Φ → KVal σ C t lam ∧ ∃ fv, ρ.find? f = some fv ∧ LRel σ C P t lam fv

theorem FRel.bound {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env} (h : FRel σ C P Φ ρ)
    {x : FVarId} (hx : ρ.find? x = none) : x ∉ dom Φ := by
  intro hm
  simp only [dom, List.mem_map] at hm
  obtain ⟨⟨f, t, lam⟩, hf, rfl⟩ := hm
  obtain ⟨-, fv, hfv, -⟩ := h f t lam hf
  rw [hx] at hfv; cases hfv

theorem FRel.cons {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env} (h : FRel σ C P Φ ρ)
    {x : FVarId} (hx : ρ.find? x = none) (w : Val) : FRel σ C P Φ ((x, w) :: ρ) := by
  intro f t lam hf
  obtain ⟨hl, fv, hfv, hr⟩ := h f t lam hf
  have hfx : f ≠ x := by intro e; subst e; rw [hx] at hfv; cases hfv
  exact ⟨hl, fv, by rw [Env.find?_cons_ne hfx]; exact hfv, hr⟩

theorem FRel.bindParams {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env}
    (h : FRel σ C P Φ ρ) {ps : List FVarId} (hfresh : ∀ y ∈ ps, Env.find? ρ y = none)
    (ws : List Val) : FRel σ C P Φ (LcnfProof.bindParams ρ ps ws) := by
  intro f t lam hf
  obtain ⟨hl, fv, hfv, hr⟩ := h f t lam hf
  have hfx : f ∉ ps := by intro hm; rw [hfresh f hm] at hfv; cases hfv
  exact ⟨hl, fv, by rw [← hfv]; exact lk_bind_notin ps ws ρ hfx, hr⟩

/-- A substitution put after the function-typed variables, extended by a variable that is not one
of them, is the extended substitution. -/
theorem sfind_cons' (x q : FVarId) (a : Expr) (L : List (FVarId × Expr)) :
    sfind ((x, a) :: L) q = if x = q then some a else sfind L q := by
  by_cases h : x = q
  · subst h; simp [sfind]
  · have hb : (x == q) = false := by simpa using h
    simp [sfind, List.find?_cons, hb, h]

theorem sfind_append' (L1 L2 : List (FVarId × Expr)) (q : FVarId) :
    sfind (L1 ++ L2) q = (sfind L1 q).or (sfind L2 q) := by
  unfold sfind
  rw [List.find?_append]
  cases List.find? (fun x => x.1 == q) L1 <;> rfl

theorem sfind_phi_none {Φ : List (FVarId × FTy × Expr)} {x : FVarId} (hx : x ∉ dom Φ) :
    sfind (phiSubst Φ) x = none := by
  have h := sfind_append_notin (θ' := phiSubst Φ) (θ := []) (q := x) (by
    intro y hy he
    apply hx
    simp only [phiSubst, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [dom, List.mem_map]
    exact ⟨z, hz, he⟩)
  rw [List.append_nil] at h
  rw [h]; rfl

/-- A substitution put after the function-typed variables, extended by a variable that is not one
of them, is the extended substitution. -/
theorem sfind_phi_cons {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {x : FVarId}
    {a : Expr} (hx : x ∉ dom Φ) (q : FVarId) :
    sfind (phiSubst Φ ++ (x, a) :: θ) q = sfind ((x, a) :: (phiSubst Φ ++ θ)) q := by
  rw [sfind_append', sfind_cons', sfind_cons', sfind_append']
  by_cases h : x = q
  · subst h; rw [if_pos rfl, if_pos rfl, sfind_phi_none hx]; rfl
  · rw [if_neg h, if_neg h]

theorem substF_phi_cons {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {x : FVarId}
    {a : Expr} (hx : x ∉ dom Φ) (e : Expr) (k : Nat) :
    substF ((x, a) :: (phiSubst Φ ++ θ)) k e = substF (phiSubst Φ ++ (x, a) :: θ) k e :=
  substF_ext e k fun q _ => (sfind_phi_cons hx q).symm

/-- A data variable is looked up in `θ` through `phiSubst Φ`. -/
theorem sfind_phi_data {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {x : FVarId}
    (hx : x ∉ dom Φ) : sfind (phiSubst Φ ++ θ) x = sfind θ x := by
  apply sfind_append_notin
  intro y hy he
  apply hx
  simp only [phiSubst, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [dom, List.mem_map]
  exact ⟨z, hz, he⟩

/-- A function-typed variable is looked up in `phiSubst Φ`. -/
theorem sfind_phi_fun {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {f : FVarId}
    {t : FTy} {lam : Expr} (hnd : (dom Φ).Nodup) (hm : (f, t, lam) ∈ Φ) :
    sfind (phiSubst Φ ++ θ) f = some lam := by
  induction Φ with
  | nil => cases hm
  | cons y Φ ih =>
    simp only [dom, List.map_cons, List.nodup_cons] at hnd
    unfold sfind
    simp only [phiSubst, List.map_cons, List.cons_append, List.find?_cons]
    rcases List.mem_cons.mp hm with he | hm'
    · subst he; simp
    · have hyf : (y.1 == f) = false := by
        have : y.1 ≠ f := by
          intro e; apply hnd.1; rw [e]
          simp only [List.mem_map]; exact ⟨_, hm', rfl⟩
        simpa using this
      rw [hyf]
      have := ih hnd.2 hm'
      unfold sfind at this
      simpa [phiSubst] using this

/-! ## Freshness -/

/-- `LetFresh`, or a `fun` whose name is fresh with a continuation that is. -/
def FunFresh (ρ : Env) : Code .pure → Prop
  | .fun d k _ => ρ.find? d.fvarId = none ∧ (∀ y ∈ funParams d, Env.find? ρ y = none) ∧
      (∀ ws, LetFresh (bindParams ρ (funParams d) ws) d.value) ∧
      ∀ v, LetFresh ((d.fvarId, v) :: ρ) k
  | _ => False

def Fresh (ρ : Env) (c : Code .pure) : Prop := LetFresh ρ c ∨ FunFresh ρ c

theorem Fresh.letFresh {ρ : Env} {c : Code .pure} (h : Fresh ρ c)
    (hc : ∀ d k h, c ≠ .fun d k h) : LetFresh ρ c := by
  rcases h with h | h
  · exact h
  · cases c with
    | «fun» d k h' => exact absurd rfl (hc d k h')
    | _ => exact h.elim

/-! ## The relation -/

/-- The variables of `le` and `lt` are bound to terms of size at most and below `B`. -/
def SzOK (R : RCtx) (θ : List (FVarId × Expr)) (B : Nat) : Prop :=
  (∀ y ∈ R.le, ∃ a, sfind θ y = some a ∧ Total.vsz a ≤ B) ∧
    (∀ y ∈ R.lt, ∃ a, sfind θ y = some a ∧ Total.vsz a < B)

/-- **Code with function-typed variables.** Every value of the kernel term `e` under
`phiSubst Φ ++ θ` is related to a run of `c`. -/
def FSem (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (v : Expr), NatEnv N ρ → Total.TyEnv R.ty ρ →
    SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ → Fresh ρ c →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v → ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ v w

/-- The value of a `let` computes the value of the kernel term `a`. -/
def VSem (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (val : LetValue .pure)
    (a : Expr) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (va : Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 a) va → ∃ n w, evalLet P n ρ val = .ok w ∧ VRel σ va w

/-- The kernel term `e` evaluates through a value of its strict subterm `a`, after which it is
`e'` with `x` bound to that value (A-normal form on the kernel side). -/
def Split (σ : EvalEnv) (C : Expr → Expr → Prop) (x : FVarId) (a e e' : Expr) : Prop :=
  ∀ (θ0 : List (FVarId × Expr)) (v : Expr), SrcEval σ C (substF θ0 0 e) v →
    ∃ va, SrcEval σ C (substF θ0 0 a) va ∧ SrcEval σ C (substF ((x, va) :: θ0) 0 e') v

/-! ## Embedding of `VCode` -/

theorem envVal_nil {P : Prog} (ρ : Env) : EnvVal P [] ρ :=
  .mk fun x w h => by
    have : look [] x = .var x := rfl
    rw [this]; exact .var h

theorem bound_nil (ρ : Env) : Bound [] ρ := fun _ hx => absurd rfl hx

theorem recHyp_of_self {P : Prog} {R : RCtx} (h : R.self = none) (θ : List (FVarId × Expr)) :
    RecHyp σ C P R θ := by
  unfold RecHyp; rw [h]; trivial

/-- Code that `VCode` relates to a kernel term without function-typed variables. -/
theorem fsem_of_vcode {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    (hself : R.self = none) (hc : VCode σ C P N R [] [] e c)
    (hocc : ∀ x ∈ Φ, fvOcc x.1 e = false) (hnf : ∀ d k h, c ≠ .fun d k h) :
    FSem σ C P H Φ N R e c := by
  intro θ ρ B v hne hty hsr _ _ _ hfr hev
  rw [substF_phi hocc] at hev
  exact vcode_sim hwf hN hc θ ρ (envVal_nil ρ) (bound_nil ρ) hne hty hsr
    (recHyp_of_self hself θ) trivial (hfr.letFresh hnf) hev rfl

/-! ## `let` -/

/-- Both sides extended by a related pair. -/
theorem SubstRel.cons2 {θ : List (FVarId × Expr)} {ρ : Env} (h : SubstRel σ C θ ρ) {x : FVarId}
    (hx : ρ.find? x = none) {a : Expr} {w : Val} (ha : SimIota.Res σ C a) (hv : VRel σ a w) :
    SubstRel σ C ((x, a) :: θ) ((x, w) :: ρ) := by
  intro p b hp
  by_cases hpx : p = x
  · subst hpx
    have : sfind ((p, a) :: θ) p = some a := by simp [sfind]
    rw [this] at hp; cases hp
    exact ⟨ha, w, Env.find?_cons_eq, hv⟩
  · have : sfind ((x, a) :: θ) p = sfind θ p := by
      have hb : (x == p) = false := by simpa using (Ne.symm hpx)
      simp [sfind, List.find?_cons, hb]
    rw [this] at hp
    obtain ⟨hr, w', hw', hv'⟩ := h p b hp
    exact ⟨hr, w', by rw [Env.find?_cons_ne hpx]; exact hw', hv'⟩

theorem SzOK.cons {R : RCtx} {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat}
    (h : SzOK R θ B) (hsr : SubstRel σ C θ ρ) {x : FVarId} (hx : ρ.find? x = none) (a : Expr) :
    SzOK R ((x, a) :: θ) B := by
  have key : ∀ y b, sfind θ y = some b → sfind ((x, a) :: θ) y = some b := by
    intro y b hy
    have hyx : y ≠ x := by
      intro e; subst e
      obtain ⟨-, w, hw, -⟩ := hsr y b hy
      rw [hx] at hw; cases hw
    have hb : (x == y) = false := by simpa using (Ne.symm hyx)
    simpa [sfind, List.find?_cons, hb] using hy
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, hs⟩ := h.1 y hy; exact ⟨b, key y b hb, hs⟩
  · obtain ⟨b, hb, hs⟩ := h.2 y hy; exact ⟨b, key y b hb, hs⟩

/-- **`let`.** The value computes the strict subterm `a` of the kernel term, and the continuation
the rest `e'` with the variable bound to its value. -/
theorem fsem_let {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSem σ C P H Φ N R d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : FSem σ C P H Φ N R e' k) : FSem σ C P H Φ N R e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs _ v hev
  obtain ⟨n1, w1, hl, hvr⟩ := hv θ ρ B va hne hty hsr hsz hH hΦ ha
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | let_ hx hfk =>
    have hxΦ := hΦ.bound hx
    rw [substF_phi_cons hxΦ] at he'
    obtain ⟨n2, w, hrun, hvw⟩ := hk ((d.fvarId, va) :: θ) ((d.fvarId, w1) :: ρ) B v
      (hne.cons hx w1) (hty.cons hx w1) (SubstRel.cons2 hsr hx (SimIota.res_of_eval ha) hvr)
      (hsz.cons hsr hx va) hH (hΦ.cons hx w1) (Or.inl (hfk w1)) he'
    refine ⟨max n1 n2 + 1, w, ?_, hvw⟩
    simp only [evalCode]
    rw [evalLet_mono hl (Nat.le_max_left n1 n2)]
    exact evalCode_mono hrun (Nat.le_max_right n1 n2)

/-! ## Values of `let` -/

/-- The arguments of a call, each a variable bound at run time. -/
theorem argVals_fvars {ρ : Env} : ∀ (ys : List FVarId),
    (∀ y ∈ ys, ∃ w, ρ.find? y = some w) →
    ∃ ws : List Val, ws.length = ys.length ∧
      (∀ (i : Nat) y w, ys[i]? = some y → ws[i]? = some w → ρ.find? y = some w) ∧
      (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws
  | [], _ => ⟨[], rfl, fun i y w hy => by simp at hy, rfl⟩
  | y :: ys, h => by
    obtain ⟨w, hw⟩ := h y List.mem_cons_self
    obtain ⟨ws, hl, hi, hm⟩ := argVals_fvars ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨w :: ws, by simp [hl], ?_, ?_⟩
    · intro i z u hz hu
      cases i with
      | zero => simp at hz hu; subst hz hu; exact hw
      | succ i => exact hi i z u (by simpa using hz) (by simpa using hu)
    · simp only [List.map_cons, List.mapM_cons, argVal, hw, Res.ofOption, hm]
      rfl

/-- **The application of a function-typed variable** `let r := f y` to a data variable `y`: the
kernel subterm `f y` (with `f` bound to its λ) and the run of the closure, related by `LRel`. -/
theorem vsem_appVar1 {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f y : FVarId} {lam : Expr}
    (hval : val = .fvar f #[.fvar y]) (hnd : (dom Φ).Nodup)
    (hm : (f, .arr (.data none) (.data none), lam) ∈ Φ) (hy : y ∉ dom Φ) :
    VSem σ C P H Φ N R val (.app (.fvar f) (.fvar y)) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  obtain ⟨⟨⟨n0, T0, b0, bi0, hlam⟩, -⟩, fv, hfv, hlr⟩ := hΦ f _ lam hm
  have hf : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lam := substF_fvar_some (sfind_phi_fun hnd hm)
  change SrcEval σ C (.app (substF (phiSubst Φ ++ θ) 0 (.fvar f))
    (substF (phiSubst Φ ++ θ) 0 (.fvar y))) va at hev
  rw [hf] at hev
  cases hb : sfind θ y with
  | none =>
    rw [substF_fvar_none (by rw [sfind_phi_data hy]; exact hb)] at hev
    subst hlam
    obtain ⟨s', hs, -⟩ := srcEval_app_lam_inv hev
    exact (srcEval_fvar_inv hs).elim
  | some b =>
    rw [substF_fvar_some (by rw [sfind_phi_data hy]; exact hb)] at hev
    obtain ⟨hr, wy, hwy, hvy⟩ := hsr y b hb
    obtain ⟨n, r, hap, hvr⟩ := hlr b wy hr hvy va hev (SimIota.res_of_eval hev)
    refine ⟨n + 1, r, ?_, hvr⟩
    subst hval
    simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hwy,
      Res.ofOption, hfv]
    exact hap

/-- The run-time relation of an argument: data by `VRel`, a function by `LRel` at its type. -/
def ArgOK (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Option FTy → Expr → Val → Prop
  | none, a, w => SimIota.Res σ C a ∧ VRel σ a w
  | some t, a, w => KVal σ C t a ∧ LRel σ C P t a w

/-- **The semantics of a callee on related arguments**: the arguments of kind `Ts` (data, or a
function at an `FTy`) satisfying `Q`. -/
def CallSem (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (g : Name) (us : List Level)
    (Ts : List (Option FTy)) (Q : List Expr → Prop) : Prop :=
  ∀ (as : List Expr) (ws : List Val) (va : Expr), as.length = Ts.length → ws.length = Ts.length →
    (∀ (i : Nat) t a w, Ts[i]? = some t → as[i]? = some a → ws[i]? = some w → ArgOK σ C P t a w) →
    Q as → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
    ∃ n w, constApp P n g ws = .ok w ∧ VRel σ va w

/-- The variable `y` has kind `t` in `Φ`: a data variable for `none`, a function-typed variable at
`t'` for `some t'`. -/
def KindOK (Φ : List (FVarId × FTy × Expr)) (y : FVarId) : Option FTy → Prop
  | none => y ∉ dom Φ
  | some t => ∃ lam, (y, t, lam) ∈ Φ

/-- **A call** `let r := g y₁ … yₖ` of a callee with `CallSem`, on variables of the kinds of the
callee's parameters. The kernel call evaluates its arguments (`hstrict`: δ, a pre-definition, a
constructor). -/
theorem vsem_call {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {g : Name} {us0 us : List Level}
    {args : Array (Arg .pure)} {ys : List FVarId} {Ts : List (Option FTy)}
    {Q : Nat → List Expr → Prop} (hval : val = .const g us0 args rfl)
    (hargs : args.toList = ys.map Arg.fvar) (hnd : (dom Φ).Nodup) (hlen : ys.length = Ts.length)
    (hkind : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t → KindOK Φ y t)
    (hstrict : ∀ (as : List Expr) va, as.length = ys.length →
      SrcEval σ C (mkAppN (.const g us) as.toArray) va → ∀ a ∈ as, ∃ v, SrcEval σ C a v)
    (hcs : ∀ B, H B → CallSem σ C P g us Ts (Q B))
    (hq : ∀ θ B, SzOK R θ B → Q B (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y))) :
    VSem σ C P H Φ N R val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr hsz hH hΦ hev
  rw [substF_mkAppN, substF_const, List.map_map] at hev
  let as := ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)
  have has : (ys.map (substF (phiSubst Φ ++ θ) 0 ∘ Expr.fvar)) = as := rfl
  rw [has] at hev
  -- each argument: its kernel value and its run-time value
  have hkey : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t →
      ∃ w, ρ.find? y = some w ∧ ArgOK σ C P t (substF (phiSubst Φ ++ θ) 0 (.fvar y)) w := by
    intro i y t hy ht
    have hk := hkind i y t hy ht
    cases t with
    | none =>
      have hk : y ∉ dom Φ := hk
      cases hb : sfind θ y with
      | none =>
        have hmem : substF (phiSubst Φ ++ θ) 0 (.fvar y) ∈ as :=
          List.mem_map.mpr ⟨y, List.mem_of_getElem? hy, rfl⟩
        obtain ⟨v, hv⟩ := hstrict as va (by simp [as]) hev _ hmem
        rw [substF_fvar_none (by rw [sfind_phi_data hk]; exact hb)] at hv
        exact (srcEval_fvar_inv hv).elim
      | some b =>
        rw [substF_fvar_some (by rw [sfind_phi_data hk]; exact hb)]
        obtain ⟨hr, w, hw, hv⟩ := hsr y b hb
        exact ⟨w, hw, hr, hv⟩
    | some t =>
      obtain ⟨lam, hm⟩ := hk
      rw [substF_fvar_some (sfind_phi_fun hnd hm)]
      obtain ⟨hl, fv, hfv, hlr⟩ := hΦ y t lam hm
      exact ⟨fv, hfv, hl, hlr⟩
  have hbound : ∀ y ∈ ys, ∃ w, ρ.find? y = some w := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hti : i < Ts.length := by rw [← hlen]; exact hi
    obtain ⟨w, hw, -⟩ := hkey i ys[i] Ts[i] (by simp [hi]) (by simp [hti])
    exact ⟨w, hw⟩
  obtain ⟨ws, hwl, hwi, hmapM⟩ := argVals_fvars ys hbound
  have hrel : ∀ (i : Nat) t a w, Ts[i]? = some t → as[i]? = some a → ws[i]? = some w →
      ArgOK σ C P t a w := by
    intro i t a w ht ha hw
    simp only [as, List.getElem?_map] at ha
    cases hyi : ys[i]? with
    | none => rw [hyi] at ha; cases ha
    | some y =>
      rw [hyi] at ha; cases ha
      obtain ⟨w', hw', hok⟩ := hkey i y t hyi ht
      rw [hwi i y w hyi hw] at hw'; cases hw'
      exact hok
  obtain ⟨n, w, hrun, hvw⟩ := hcs B hH as ws va (by simp [as, hlen]) (by rw [hwl, hlen]) hrel
    (hq θ B hsz) hev
  refine ⟨n + 1, w, ?_, hvw⟩
  subst hval
  rw [evalLet_const]
  simp only [argVals, hargs, hmapM]
  exact hrun

/-! ## `cases` -/

/-- The bounds of `le`/`lt` in the alternative of a constructor whose fields `ps` are bound to the
fields `fs` of the major's value. -/
theorem SzOK.ext {R : RCtx} {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat} (h : SzOK R θ B)
    (hsr : SubstRel σ C θ ρ) {x : FVarId} {ps : List FVarId} {fs : List Expr}
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) (hnd : ps.Nodup) (hl : ps.length = fs.length)
    {b : Expr} (hb : sfind θ x = some b) (hsmall : ∀ f ∈ fs, Total.vsz f < Total.vsz b) :
    SzOK (R.ext (.fvar x) ps) ((ps.zip fs).reverse ++ θ) B := by
  have hnot : ∀ y a, sfind θ y = some a → y ∉ ps := by
    intro y a hy hm
    obtain ⟨-, w, hw, -⟩ := hsr y a hy
    rw [hfresh y hm] at hw; cases hw
  have hθn : ∀ y, y ∉ ps → sfind ((ps.zip fs).reverse ++ θ) y = sfind θ y :=
    fun y hy => lk_bind_notin ps fs θ hy
  have hold : SzOK R ((ps.zip fs).reverse ++ θ) B := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨a, ha, hs⟩ := h.1 y hy
      exact ⟨a, by rw [hθn y (hnot y a ha)]; exact ha, hs⟩
    · obtain ⟨a, ha, hs⟩ := h.2 y hy
      exact ⟨a, by rw [hθn y (hnot y a ha)]; exact ha, hs⟩
  simp only [RCtx.ext]
  by_cases hx : x ∈ R.le ∨ x ∈ R.lt
  · rw [if_pos hx]
    refine ⟨hold.1, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hfj : j < fs.length := by rw [← hl]; exact hj
      refine ⟨fs[j], lk_bind_mem ps fs θ hnd j _ _ (by simp [hj]) (by simp [hfj]), ?_⟩
      have h1 := hsmall fs[j] (List.getElem_mem hfj)
      rcases hx with hx | hx
      · obtain ⟨a, ha, hs⟩ := h.1 x hx
        rw [hb] at ha; cases ha; omega
      · obtain ⟨a, ha, hs⟩ := h.2 x hx
        rw [hb] at ha; cases ha; omega
    · exact hold.2 y hy
  · rw [if_neg hx]; exact hold

/-- **`cases` on a data variable**, whose alternatives are related with the function-typed
variables (the case `cases` of `vcode_sim` with `phiSubst Φ ++ θ`). -/
theorem fsem_cases {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx}
    {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal} {as : List Expr}
    {x : FVarId} {cs : Cases .pure}
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat) (hprop : σ.propInd iv.name = false)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hm : as[casesMajor iv]? = some (.fvar x)) (hdx : cs.discr = x) (hx : x ∉ dom Φ)
    (halts : ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, fvOcc y minor = false))
    (hcode : ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) →
      cv.induct = iv.name → as[casesMajor iv + 1 + cv.cidx]? = some minor →
      altFor cs.alts.toList k = some (ps, code) →
      FSem σ C P H Φ N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code) :
    FSem σ C P H Φ N R (mkAppN (.const c us) as.toArray) (.cases cs) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  let θ0 := phiSubst Φ ++ θ
  rw [substF_mkAppN, substF_const] at hev
  obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
    halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
  rw [List.getElem?_map, hm] at hm'; cases hm'
  have hx0 : substF θ0 0 (.fvar x) = substF θ 0 (.fvar x) :=
    substF_ext _ 0 fun q hq => by
      have : x = q := by simpa [fvOcc] using hq
      subst this; exact sfind_phi_data hx
  rw [hx0] at hmv
  -- the discriminant: bound in `θ`, its value the major's
  obtain ⟨b, hb⟩ : ∃ b, sfind θ x = some b := by
    cases hb : sfind θ x with
    | none => rw [substF_fvar_none hb] at hmv; exact (srcEval_fvar_inv hmv).elim
    | some b => exact ⟨b, rfl⟩
  rw [substF_fvar_some hb] at hmv
  obtain ⟨hrb, w, hw, hvw⟩ := hsr x b hb
  have hmvb : mv = b := by cases hrb with | mk _ hfix _ => exact hfix mv hmv
  subst hmvb
  obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hocc⟩ := halts k cv hk hind
  subst hidx hmvE
  rw [List.getElem?_map, hminor] at halt; cases halt
  obtain ⟨ws, rfl, hvl⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
  have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
    cases hrb with
    | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
  have hvf : VRelL σ fs (ws.drop cv.numParams) := by
    have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
  let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
  let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
  have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
    fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
  have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
  have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | cases hfresh hfa =>
    have hpsΦ : ∀ y ∈ ps, y ∉ dom Φ := fun y hy => hΦ.bound (hfresh k ps code haltf y hy)
    have hsr' : SubstRel σ C θ' ρ' := by
      intro q a hq
      by_cases hqp : q ∈ ps
      · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        have ha : a = fs[j] := by
          rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
          cases hq; rfl
        subst ha
        obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
        refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
        exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
      · rw [hθn q hqp] at hq
        obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
        exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
    have hsz' : SzOK (R.ext (.fvar x) ps) θ' B :=
      hsz.ext hsr (hfresh k ps code haltf) hnd (by rw [hpsl, hfl]) hb
        (fun f hf => Total.vsz_lt_mkAppN _ (List.mem_append_right _ hf))
    -- the kernel side of the alternative
    have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
      intro f hf
      cases hres f (by simp [hf]) with
      | mk _ hfx _ => exact hfx
    have hv1 := srcEval_betaN fs
      (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ0 minor 0)) hfix v hv
    have hθp' : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f →
        sfind (phiSubst Φ ++ θ') q = some f := by
      intro j q f hq hf
      rw [sfind_phi_data (hpsΦ q (List.mem_of_getElem? hq))]
      exact hθp j q f hq hf
    have hext : substF θ0 0 minor = substF (phiSubst Φ ++ θ') 0 minor :=
      substF_ext minor 0 fun q hq => by
        have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
        by_cases hqΦ : q ∈ dom Φ
        · simp only [θ0, θ']
          unfold sfind
          rw [List.find?_append, List.find?_append]
          have : (phiSubst Φ).find? (·.1 == q) ≠ none := by
            intro hn
            rw [List.find?_eq_none] at hn
            simp only [dom, List.mem_map] at hqΦ
            obtain ⟨z, hz, rfl⟩ := hqΦ
            exact hn (z.1, z.2.2) (by simp [phiSubst]; exact ⟨z.2.1, hz⟩) (by simp)
          cases h : (phiSubst Φ).find? (·.1 == q) with
          | none => exact absurd h this
          | some _ => rfl
        · rw [sfind_phi_data hqΦ, sfind_phi_data hqΦ, hθn q hqp]
    rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp']
      at hv1
    obtain ⟨n, w', hrun, hv'⟩ := hcode k cv minor ps code hk hind hminor haltf θ' ρ' B v
      (hne.bindParams (hfresh k ps code haltf) _)
      (by rw [RCtx.ext_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hsz' hH
      (hΦ.bindParams (hfresh k ps code haltf) _) (Or.inl (hfa k ps code haltf _)) hv1
    have hfind : ρ.find? cs.discr = some (.ctor k ws) := by rw [hdx]; exact hw
    refine ⟨n + 1, w', ?_, hv'⟩
    simp only [evalCode, hfind, haltf, hpc]
    rw [evalCode_cases_bind]
    exact hrun

/-! ## `fun` -/

/-- The whole kernel term is the strict subterm: the continuation returns its value. -/
theorem split_self (x : FVarId) (a : Expr) : Split σ C x a a (.fvar x) := by
  intro θ0 v h
  refine ⟨v, h, ?_⟩
  have : substF ((x, v) :: θ0) 0 (.fvar x) = v := substF_fvar_some (by simp [sfind])
  rw [this]
  exact SrcSelf.srcEval_self h

/-- **A closure created by `fun`** `fun f y₁ … yₖ := body; k`: the body computes the kernel λ `lam`
applied to the parameters (`VCode`, without function-typed variables), so the closure is related to
`lam` under the substitution by `LRel` (`lrel_clo_arrs`); the continuation is related with `f`
bound to that λ, against the kernel term `e'` in which `f` stands for `lam`. -/
theorem fsem_fun {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {e e' lam : Expr}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hself : R.self = none) (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hΦl : ∀ x ∈ Φ, fvOcc x.1 lam = false)
    (hbody : VCode σ C P N R [] [] (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, FSem σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), lamθ) :: Φ)
      N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_arrs hwf hN (funParams d) hps hnd har (fun _ _ => rfl) hocc hpf hbody
    (envVal_nil ρ) (bound_nil ρ) hne hty hsr (recHyp_of_self hself θ) hbf
  have hlθ : substF (phiSubst Φ ++ θ) 0 lam = substF θ 0 lam := substF_phi hΦl 0
  have hisl : IsLam (substF θ 0 lam) := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, substF θ 0 T, substF θ 1 b, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), substF θ 0 lam) ::
        Φ) ((d.fvarId, w) :: ρ) := by
    intro f t l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl (arity_arrs_substF (by simpa using har)), w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), substF θ 0 lam) ::
        Φ) ++ θ) 0 e') v := by
    have h := hsub (phiSubst Φ ++ θ)
    rw [hlθ] at h
    simp only [phiSubst, List.map_cons, List.cons_append] at h ⊢
    rw [h]; exact hev
  obtain ⟨n, w', hrun, hvr⟩ := hk (substF θ 0 lam) θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨n + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

end LcnfProof.Init.FunParam
