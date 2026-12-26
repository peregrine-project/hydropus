import LcnfProof.Keq.Frame
import LcnfProof.Keq.SimVar

/-!
# The run of a tail call of a local function

A piece of the design for the `init` stage's local functions: the
LCNF run of `let x := f args; return x`, where `f` holds a closure, is the run of the closure's
body in its environment with the parameters bound to the arguments (`evalCode_tailCall`), and the
body may be run in the environment of the call instead when both agree on its free variables
(`evalCode_tailCall_frame`, from `evalCode_frame`). `LocOK`: the invariant of a local function
`f` with its kernel λ `L`, stated with evaluation only; `tailCall_sim`: under it, the run of a
tail call of `f` at variables simulates the kernel value of `L` applied to their kernel terms;
`LocOK.intro`, `.cons`, `.bindParams`, `.subst`: the invariant at `fun`, and kept by a `let`, by
bound fields and by a substitution that agrees on the variables of `L`; `srcEval_lam_body`: the
kernel side of the body of a local function; `substRel_bind` and `LocOK.of_body`: the invariant
at `fun` from a simulation of the body against the kernel λ.
The rules of `VCode` for local functions and the invariant in `vcode_sim` are not part of this
module.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Total

/-- The run of `let x := f args; return x` with `f` bound to a closure with as many parameters as
arguments: the run of the closure's body, at three more steps of the clock. -/
theorem evalCode_tailCall {P : Prog} {ρ ρ₀ : Env} {f : FVarId} {ps : List FVarId}
    {b : Code .pure} {d : LetDecl .pure} {args : Array (Arg .pure)} {vs : List Val} {n : Nat}
    {w : Val} (hv : d.value = .fvar f args) (hf : ρ.find? f = some (.clo ρ₀ ps b))
    (ha : argVals ρ args = .ok vs) (hl : vs.length = ps.length) (hne : vs ≠ [])
    (hb : evalCode P n (bindParams ρ₀ ps vs) b = .ok w) :
    evalCode P (n + 3) ρ (.let d (.return d.fvarId)) = .ok w := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [evalCode] at hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v0, vs', rfl⟩ : ∃ v0 vs', vs = v0 :: vs' := by
    cases vs with
    | nil => exact absurd rfl hne
    | cons a as => exact ⟨a, as, rfl⟩
  have hlt : ¬ (v0 :: vs').length < ps.length := by omega
  have htake : (v0 :: vs').take ps.length = v0 :: vs' := by rw [← hl]; simp
  have hdrop : (v0 :: vs').drop ps.length = [] := by rw [← hl]; simp
  have happ : applyVal P (m + 2) (.clo ρ₀ ps b) (v0 :: vs') = .ok w := by
    rw [applyVal]
    simp only [hlt, ↓reduceIte]
    rw [htake, hdrop]
    show Res.bind (evalCode P (m + 1) (bindParams ρ₀ ps (v0 :: vs')) b)
      (fun r => applyVal P (m + 1) r []) = .ok w
    rw [hb]
    rfl
  have hlet : evalLet P (m + 3) ρ d.value = .ok w := by
    rw [hv, evalLet]
    show Res.bind (argVals ρ args) (fun vs => match ρ.find? f with
      | some v => applyVal P (m + 2) v vs
      | none => .stuck) = .ok w
    rw [ha]
    show (match ρ.find? f with
      | some v => applyVal P (m + 2) v (v0 :: vs')
      | none => .stuck) = .ok w
    rw [hf]
    exact happ
  show evalCode P (m + 3 + 1) ρ (.let d (.return d.fvarId)) = .ok w
  rw [evalCode]
  show Res.bind (evalLet P (m + 3) ρ d.value)
    (fun v => evalCode P (m + 3) ((d.fvarId, v) :: ρ) (.return d.fvarId)) = .ok w
  rw [hlet]
  show evalCode P (m + 2 + 1) ((d.fvarId, w) :: ρ) (.return d.fvarId) = .ok w
  rw [evalCode]
  simp [Env.find?, Res.ofOption]

/-- `evalCode_tailCall` with the body run in another environment that agrees with the closure's
on the body's free variables, for a first-order result. -/
theorem evalCode_tailCall_frame {P : Prog} (hP : Keq.PrimResp P) {ρ ρ₀ ρ₁ : Env} {f : FVarId}
    {ps : List FVarId} {b : Code .pure} {d : LetDecl .pure} {args : Array (Arg .pure)}
    {vs : List Val} {n : Nat} {w : Val} (hv : d.value = .fvar f args)
    (hf : ρ.find? f = some (.clo ρ₀ ps b)) (ha : argVals ρ args = .ok vs)
    (hl : vs.length = ps.length) (hne : vs ≠ [])
    (heq : Keq.EnvEq (Keq.Occ b) ρ₁ (bindParams ρ₀ ps vs))
    (hb : evalCode P n ρ₁ b = .ok w) (hfo : FirstOrder w) :
    evalCode P (n + 3) ρ (.let d (.return d.fvarId)) = .ok w :=
  evalCode_tailCall hv hf ha hl hne (Keq.evalCode_frame hP heq hb hfo)

open LcnfProof.Keq in
/-- **The invariant of a local function** `f` of arity `k` with the kernel λ `L`: `f` holds a
closure with `k` parameters whose body, for arguments related to kernel results, runs to a value
related to every kernel value of `L` applied to them. -/
def LocOK (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (θ : List (FVarId × Expr))
    (ρ : Env) (f : FVarId) (k : Nat) (L : Expr) : Prop :=
  ∃ ρ₀ ps b, ρ.find? f = some (.clo ρ₀ ps b) ∧ ps.length = k ∧
    ∀ (es : List Expr) (vs : List Val), es.length = k → (∀ e ∈ es, SimIota.Res σ C e) →
      VRelL σ es vs → ∀ v, SrcEval σ C (mkAppN (substF θ 0 L) es.toArray) v →
        ∃ n w, evalCode P n (bindParams ρ₀ ps vs) b = .ok w ∧ VRel σ v w

open LcnfProof.Keq in
/-- The kernel terms and run-time values of variables under `SubstRel`. -/
theorem args_rel {σ : EvalEnv} {C : Expr → Expr → Prop} {θ : List (FVarId × Expr)} {ρ : Env}
    (hsr : SubstRel σ C θ ρ) :
    ∀ xs : List FVarId, (∀ x ∈ xs, ∃ a, sfind θ x = some a) →
      ∃ es ws, xs.map (fun x => substF θ 0 (.fvar x)) = es ∧
        (xs.map Arg.fvar).mapM (argVal ρ) = .ok ws ∧ VRelL σ es ws ∧
        (∀ e ∈ es, SimIota.Res σ C e)
  | [], _ => ⟨[], [], rfl, rfl, .nil, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨a, ha⟩ := h x (List.mem_cons_self ..)
    obtain ⟨hr, w, hw, hv⟩ := hsr x a ha
    obtain ⟨es, ws, hes, hws, hvl, hres⟩ :=
      args_rel hsr xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨a :: es, w :: ws, ?_, ?_, .cons hv hvl, ?_⟩
    · rw [List.map_cons, substF_fvar_some ha, hes]
    · rw [List.map_cons, List.mapM_cons]
      show Res.bind (Res.ofOption (ρ.find? x)) (fun b => Res.bind
        ((xs.map Arg.fvar).mapM (argVal ρ)) (fun bs => pure (b :: bs))) = .ok (w :: ws)
      rw [hw, hws]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hr
      · exact hres e he

open LcnfProof.Keq in
/-- **The tail call of a local function**: under `LocOK`, the run of `let x := f xs; return x` (at
variables with kernel terms) is related to every kernel value of `L` applied to the variables. -/
theorem tailCall_sim {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {f : FVarId} {L : Expr} {xs : List FVarId}
    (hloc : LocOK σ C P θ ρ f xs.length L) (hsr : SubstRel σ C θ ρ)
    (hθ : ∀ x ∈ xs, ∃ a, sfind θ x = some a) (hne : xs ≠ []) {d : LetDecl .pure}
    (hv : d.value = .fvar f (xs.map Arg.fvar).toArray) {v : Expr}
    (hev : SrcEval σ C (substF θ 0 (mkAppN L (xs.map Expr.fvar).toArray)) v) :
    ∃ n w, evalCode P n ρ (.let d (.return d.fvarId)) = .ok w ∧ VRel σ v w := by
  obtain ⟨ρ₀, ps, b, hf, hpl, hrun⟩ := hloc
  obtain ⟨es, ws, hes, hws, hvl, hres⟩ := args_rel hsr xs hθ
  have hesl : es.length = xs.length := by rw [← hes, List.length_map]
  have hwsl : ws.length = xs.length := by rw [← VRelL.length_eq hvl, hesl]
  rw [substF_mkAppN, List.map_map] at hev
  have hev' : SrcEval σ C (mkAppN (substF θ 0 L) es.toArray) v := by
    rw [← hes]; exact hev
  obtain ⟨n, w, hb, hvw⟩ := hrun es ws hesl hres hvl v hev'
  have ha : argVals ρ (xs.map Arg.fvar).toArray = .ok ws := by
    unfold argVals
    rw [List.toList_toArray]
    exact hws
  have hwne : ws ≠ [] := by
    intro h
    rw [h] at hwsl
    exact hne (List.eq_nil_of_length_eq_zero hwsl.symm)
  exact ⟨n + 3, w, evalCode_tailCall hv hf ha (by rw [hwsl, hpl]) hwne hb, hvw⟩

/-! ## `LocOK` under the steps of a run -/

open LcnfProof.Keq in
/-- `LocOK` for the closure that `fun f ps := b` binds, from the simulation of its body. -/
theorem LocOK.intro {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {f : FVarId} {ps : List FVarId} {b : Code .pure}
    {L : Expr}
    (hb : ∀ (es : List Expr) (vs : List Val), es.length = ps.length →
      (∀ e ∈ es, SimIota.Res σ C e) → VRelL σ es vs →
      ∀ v, SrcEval σ C (mkAppN (substF θ 0 L) es.toArray) v →
        ∃ n w, evalCode P n (bindParams ρ ps vs) b = .ok w ∧ VRel σ v w) :
    LocOK σ C P θ ((f, .clo ρ ps b) :: ρ) f ps.length L :=
  ⟨ρ, ps, b, Keq.Env.find?_cons_eq, rfl, hb⟩

open LcnfProof.Keq in
/-- `LocOK` after a `let` of another variable. -/
theorem LocOK.cons {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {f x : FVarId} {k : Nat} {L : Expr} {w : Val}
    (h : LocOK σ C P θ ρ f k L) (hx : f ≠ x) : LocOK σ C P θ ((x, w) :: ρ) f k L := by
  obtain ⟨ρ₀, ps, b, hf, hk, hb⟩ := h
  exact ⟨ρ₀, ps, b, by rw [Keq.Env.find?_cons_ne hx]; exact hf, hk, hb⟩

open LcnfProof.Keq in
/-- `LocOK` after the fields of a `cases` (or parameters) other than `f` are bound. -/
theorem LocOK.bindParams {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {f : FVarId} {k : Nat} {L : Expr} {ps : List FVarId}
    (vs : List Val) (h : LocOK σ C P θ ρ f k L) (hf : f ∉ ps) :
    LocOK σ C P θ (bindParams ρ ps vs) f k L := by
  obtain ⟨ρ₀, qs, b, hfe, hk, hb⟩ := h
  refine ⟨ρ₀, qs, b, ?_, hk, hb⟩
  have := lk_bind_notin ps vs ρ hf
  unfold LcnfProof.bindParams
  exact this.trans hfe

open LcnfProof.Keq in
/-- `LocOK` under a substitution that agrees on the variables of `L`. -/
theorem LocOK.subst {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ θ' : List (FVarId × Expr)} {ρ : Env} {f : FVarId} {k : Nat} {L : Expr}
    (h : LocOK σ C P θ ρ f k L) (hθ : ∀ q, fvOcc q L = true → sfind θ' q = sfind θ q) :
    LocOK σ C P θ' ρ f k L := by
  obtain ⟨ρ₀, ps, b, hf, hk, hb⟩ := h
  refine ⟨ρ₀, ps, b, hf, hk, fun es vs hl hr hv v hev => hb es vs hl hr hv v ?_⟩
  rwa [substF_ext L 0 hθ] at hev

open LcnfProof.Keq in
/-- The kernel side of a local function's body: a value of the kernel λ `L` applied to results
is a value of `L`'s body at the parameters, under the substitution that binds them to the
results (the premise of `LocOK.intro` from a derivation of the body against
`betaN L (ps.map .fvar)`). -/
theorem srcEval_lam_body {σ : EvalEnv} {C : Expr → Expr → Prop} {θ : List (FVarId × Expr)}
    {L : Expr} {ps : List FVarId} {es : List Expr} (hl : es.length = ps.length)
    (hlam : ps.length ≤ lamArity L) (hnd : ps.Nodup) (hocc : ∀ p ∈ ps, fvOcc p L = false)
    (hres : ∀ e ∈ es, SimIota.Res σ C e) {v : Expr}
    (hev : SrcEval σ C (mkAppN (substF θ 0 L) es.toArray) v) :
    SrcEval σ C (substF ((ps.zip es).reverse ++ θ) 0 (betaN L (ps.map .fvar))) v := by
  have hfix : ∀ e ∈ es, SimIota.Fixed σ C e := by
    intro e he
    cases hres e he with
    | mk _ hfx _ => exact hfx
  have hv1 := srcEval_betaN es
    (by rw [hl]; exact Nat.le_trans hlam (lamArity_substF θ L 0)) hfix v hev
  have hext : substF θ 0 L = substF ((ps.zip es).reverse ++ θ) 0 L :=
    substF_ext L 0 fun q hq => by
      have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
      exact (lk_bind_notin ps es θ hqp).symm
  rw [hext, ← substF_betaN L ps es hl.symm hlam
    (fun i p f hp hf => lk_bind_mem ps es θ hnd i p f hp hf)] at hv1
  exact hv1

/-- The run of `fun f ps := b; k`: the run of `k` with `f` bound to the closure. -/
theorem evalCode_fun {P : Prog} {n : Nat} {ρ : Env} {d : FunDecl .pure} {k : Code .pure} {h} :
    evalCode P (n + 1) ρ (.fun d k h) =
      evalCode P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k := by
  rw [evalCode]

/-- The run of the alias `let x := g; k`: the run of `k` with `x` bound to the value of `g`. -/
theorem evalCode_alias {P : Prog} {n : Nat} {ρ : Env} {d : LetDecl .pure} {k : Code .pure}
    {g : FVarId} {w : Val} (hv : d.value = .fvar g #[]) (hg : ρ.find? g = some w) :
    evalCode P (n + 3) ρ (.let d k) = evalCode P (n + 2) ((d.fvarId, w) :: ρ) k := by
  have hlet : evalLet P (n + 2) ρ d.value = .ok w := by
    rw [hv, evalLet]
    show Res.bind (argVals ρ #[]) (fun vs => match ρ.find? g with
      | some v => applyVal P (n + 1) v vs
      | none => .stuck) = .ok w
    show (match ρ.find? g with
      | some v => applyVal P (n + 1) v []
      | none => .stuck) = .ok w
    rw [hg]
    exact LcnfProof.applyVal.eq_2 P w n
  show Res.bind (evalLet P (n + 2) ρ d.value)
    (fun v => evalCode P (n + 2) ((d.fvarId, v) :: ρ) k) = _
  rw [hlet]
  rfl

open LcnfProof.Keq in
/-- `LocOK` for the alias `x` of `g`. -/
theorem LocOK.alias {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {g x : FVarId} {k : Nat} {L : Expr}
    (h : LocOK σ C P θ ρ g k L) :
    ∃ w, ρ.find? g = some w ∧ LocOK σ C P θ ((x, w) :: ρ) x k L := by
  obtain ⟨ρ₀, ps, b, hf, hk, hb⟩ := h
  exact ⟨_, hf, ρ₀, ps, b, Keq.Env.find?_cons_eq, hk, hb⟩

open LcnfProof.Keq in
/-- `SubstRel` with parameters bound to results related to the values bound to them. -/
theorem substRel_bind {σ : EvalEnv} {C : Expr → Expr → Prop} {θ : List (FVarId × Expr)}
    {ρ : Env} (hsr : SubstRel σ C θ ρ) {ps : List FVarId} {es : List Expr} {vs : List Val}
    (hnd : ps.Nodup) (hl : es.length = ps.length) (hres : ∀ e ∈ es, SimIota.Res σ C e)
    (hvl : VRelL σ es vs) :
    SubstRel σ C ((ps.zip es).reverse ++ θ) (bindParams ρ ps vs) := by
  intro q a hq
  by_cases hqp : q ∈ ps
  · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
    have hej : j < es.length := by rw [hl]; exact hj
    have h2 : sfind ((ps.zip es).reverse ++ θ) q = some es[j] :=
      lk_bind_mem ps es θ hnd j q es[j] (by rw [← hjq]; simp [hj]) (by simp [hej])
    rw [h2] at hq
    cases hq
    obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvl (k := j) (a := es[j]) (by simp [hej])
    refine ⟨hres _ (List.getElem_mem hej), wj, ?_, hvj⟩
    exact lk_bind_mem ps vs ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
  · have h1 : sfind ((ps.zip es).reverse ++ θ) q = sfind θ q := lk_bind_notin ps es θ hqp
    rw [h1] at hq
    obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
    have h2 : (bindParams ρ ps vs).find? q = ρ.find? q := lk_bind_notin ps vs ρ hqp
    exact ⟨hr, w', by rw [h2]; exact hw', hv'⟩

open LcnfProof.Keq in
/-- **`LocOK` at `fun f ps := b`** from a simulation of the body against the kernel λ's body at
the parameters, for every substitution and environment that bind the parameters (the
conclusion that `vcode_sim` gives for a derivation of `b` against `betaN L (ps.map .fvar)`). -/
theorem LocOK.of_body {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}
    {θ : List (FVarId × Expr)} {ρ : Env} {f : FVarId} {ps : List FVarId} {b : Code .pure}
    {L : Expr} (hnd : ps.Nodup) (hlam : ps.length ≤ lamArity L)
    (hocc : ∀ p ∈ ps, fvOcc p L = false) (hsr : SubstRel σ C θ ρ)
    (hbody : ∀ (θ' : List (FVarId × Expr)) (ρ' : Env) (v : Expr), SubstRel σ C θ' ρ' →
      (∀ q, q ∉ ps → ρ'.find? q = ρ.find? q) →
      SrcEval σ C (substF θ' 0 (betaN L (ps.map .fvar))) v →
      ∃ n w, evalCode P n ρ' b = .ok w ∧ VRel σ v w) :
    LocOK σ C P θ ((f, .clo ρ ps b) :: ρ) f ps.length L :=
  LocOK.intro fun _ vs hl hres hvl v hev =>
    hbody _ _ v (substRel_bind hsr hnd hl hres hvl) (fun _ hq => lk_bind_notin ps vs ρ hq)
      (srcEval_lam_body hl hlam hnd hocc hres hev)

end LcnfProof.Total
