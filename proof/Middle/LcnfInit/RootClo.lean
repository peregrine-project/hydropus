import LcnfProof.Init.CloRel
import LcnfProof.Init.CloEx
import LcnfProof.Keq.SimJoin

/-!
# Closures as values: a step-indexed value relation

The value relation `VRel` (`LcnfProof/Keq/Target.lean`) relates kernel values to LCNF values that
are data (numbers, constructor trees, erased values); it has no case for a run-time function
value, a closure `.clo ρ ps body` or a partially applied declaration `.fn g vs`. One can relate
such values by a logical relation by recursion on run-time types (`LRel` at `FTy`,
`LcnfProof/Init/CloRel.lean`), which needs a type for every function-typed variable. An untyped
relation for closures has the code relation in a negative position: a closure is related to a
kernel function when, for every related argument, the code of its body is related to the
application, and the argument relation is the value relation again.

`VRelI k e w` resolves the negative occurrence by a step index, as CertiRocq's relation of the
closure-conversion proof does (`cc_approx_val`, `theories/LambdaANF/logical_relations_cc.v:53`, a
`Fixpoint` on the index `k` whose closure case quantifies over every smaller index `j < k`, and the
expression relation `cc_approx_exp'`, `:37`): a data value is
related as by `VRel`; a function value `w` is related at `k` to a λ `e` when, for every `j < k`, every
argument `x` related at `j` to `u`, and every kernel value `v` of `e x`, the run-time application
of `w` to `u` returns a value related at `j` to `v`. `VCodeI` is the code relation at an index
(CertiRocq's `cc_approx_exp`), and the closure case is stated through it (`vrelI_clo`): the two
relations are the mutual pair, by well-founded recursion on `k`.

Deviations from CertiRocq: `cc_approx_exp'` lowers the index by the source's fuel (`k - cin1`);
the kernel semantics `SrcEval` is a big-step relation without a step count, so here the index only
bounds the nesting of applications that the relation unfolds (`VRelI.app` lowers it by one per
application); the relation goes from kernel values to LCNF values (CertiRocq relates the λANF values
before and after closure conversion, both with environments); a constructor value is related as by
`VRel` (CertiRocq relates the fields at the same index), so constructor values with function-typed
fields are not covered here (they keep `LRel` at `FTy.ctor`). `VRelI.mono` is CertiRocq's
`cc_approx_val_monotonic` (`:484`).

What this file proves: the unfolding (`vrelI_iff`), downward closure in the index
(`VRelI.mono`), agreement with `VRel` on values that are not
functions (`vrelI_of_vrel`, `vrel_of_vrelI`), the elimination rule (application, `VRelI.app`), the
introduction rule for a closure of one parameter (`vrelI_clo`), and a witness that the closure case
is satisfiable at every index: the identity λ and the closure `fun p => return p`
(`vrelI_id`). Not proved: the fundamental lemma of the code relation for every construct with
`VRelI` in place of `VRel` (that `VCode` implies `VCodeI` at every index), which needs the
simulation `vcode_sim` restated over `VRelI`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof LcnfProof.Keq

namespace Middle.LcnfInit.RootClo

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- A run-time function value: a closure or a declaration applied to fewer arguments than it has
parameters. -/
def FunVal : Val → Prop
  | .clo .. | .fn .. => True
  | _ => False

/-- `VRel` relates no function value. -/
theorem not_vrel_fun {e : Expr} {w : Val} (hw : FunVal w) : ¬ VRel σ e w := by
  intro h
  cases h <;> simp [FunVal] at hw

/-- **The step-indexed value relation.** Data as by `VRel`; a function value and a λ at `k` when, at
every smaller index `j`, the function value maps arguments related at `j` to results related at `j`
(the λ, as CertiRocq's `Vfun` against a closure: a kernel value that is not a λ is related to no
function value). -/
def VRelI (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (k : Nat) (e : Expr) (w : Val) : Prop :=
  VRel σ e w ∨
    (FunVal w ∧ (∃ nm A b bi, e = .lam nm A b bi) ∧ ∀ j < k, ∀ x u, SimIota.Res σ C x → VRelI σ C P j x u →
      ∀ v, SrcEval σ C (.app e x) v → SimIota.Res σ C v →
        ∃ n r, applyVal P n w [u] = .ok r ∧ VRelI σ C P j v r)
termination_by k

/-- **The step-indexed code relation** (CertiRocq's `cc_approx_exp`): every kernel value of `e`
that is a result is related at `k` to the value of a run of `c` in `ρ`. -/
def VCodeI (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (k : Nat) (ρ : Env) (e : Expr)
    (c : Code .pure) : Prop :=
  ∀ v, SrcEval σ C e v → SimIota.Res σ C v → ∃ n w, evalCode P n ρ c = .ok w ∧ VRelI σ C P k v w

theorem vrelI_iff {P : Prog} {k : Nat} {e : Expr} {w : Val} :
    VRelI σ C P k e w ↔ VRel σ e w ∨
      (FunVal w ∧ (∃ nm A b bi, e = .lam nm A b bi) ∧ ∀ j < k, ∀ x u, SimIota.Res σ C x → VRelI σ C P j x u →
        ∀ v, SrcEval σ C (.app e x) v → SimIota.Res σ C v →
          ∃ n r, applyVal P n w [u] = .ok r ∧ VRelI σ C P j v r) := by
  rw [VRelI]

/-- **Downward closure** in the index. -/
theorem VRelI.mono {P : Prog} {j k : Nat} {e : Expr} {w : Val} (hjk : j ≤ k)
    (h : VRelI σ C P k e w) : VRelI σ C P j e w := by
  rw [vrelI_iff] at h ⊢
  rcases h with h | ⟨hf, hl, h⟩
  · exact .inl h
  · exact .inr ⟨hf, hl, fun i hi => h i (Nat.lt_of_lt_of_le hi hjk)⟩

/-- Data related by `VRel` are related at every index. -/
theorem vrelI_of_vrel {P : Prog} {e : Expr} {w : Val} (h : VRel σ e w) (k : Nat) :
    VRelI σ C P k e w := by
  rw [vrelI_iff]; exact .inl h

/-- A value that is not a function and is related at some index is related by `VRel`. -/
theorem vrel_of_vrelI {P : Prog} {k : Nat} {e : Expr} {w : Val} (hw : ¬ FunVal w)
    (h : VRelI σ C P k e w) : VRel σ e w := by
  rw [vrelI_iff] at h
  rcases h with h | ⟨hf, -, -⟩
  · exact h
  · exact absurd hf hw

/-- **Application** (the elimination rule): a function value related at `k + 1` applied to an
argument related at `k` returns a value related at `k` to every kernel value of the application. -/
theorem VRelI.app {P : Prog} {k : Nat} {f x v : Expr} {w u : Val}
    (hf : VRelI σ C P (k + 1) f w) (hw : FunVal w) (hx : SimIota.Res σ C x)
    (hxu : VRelI σ C P k x u) (hev : SrcEval σ C (.app f x) v) (hv : SimIota.Res σ C v) :
    ∃ n r, applyVal P n w [u] = .ok r ∧ VRelI σ C P k v r := by
  rw [vrelI_iff] at hf
  rcases hf with hf | ⟨-, -, hf⟩
  · exact absurd hf (not_vrel_fun hw)
  · exact hf k (Nat.lt_succ_self k) x u hx hxu v hev hv

/-- The run of a closure of one parameter on one argument is the run of its body. -/
theorem applyVal_clo1 {P : Prog} {n : Nat} {ρ : Env} {p : FVarId} {b : Code .pure} {u r : Val}
    (h : evalCode P n (bindParams ρ [p] [u]) b = .ok r) :
    applyVal P (n + 2) (.clo ρ [p] b) [u] = .ok r := by
  have h' : evalCode P (n + 1) (bindParams ρ [p] [u]) b = .ok r := evalCode_mono h (by omega)
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, ite_false, List.take,
    List.drop]
  rw [h']
  rfl

/-- **A closure of one parameter** (the introduction rule): related at `k` to `e` when, at every
smaller index, its body is related by `VCodeI` to the application of `e` to every argument related
at that index. -/
theorem vrelI_clo {P : Prog} {k : Nat} {e : Expr} {ρ : Env} {p : FVarId} {b : Code .pure}
    (hl : ∃ nm A b bi, e = .lam nm A b bi) (hb : ∀ j < k, ∀ x u, SimIota.Res σ C x → VRelI σ C P j x u →
      VCodeI σ C P j (bindParams ρ [p] [u]) (.app e x) b) :
    VRelI σ C P k e (.clo ρ [p] b) := by
  rw [vrelI_iff]
  refine .inr ⟨trivial, hl, fun j hj x u hx hxu v hev hv => ?_⟩
  obtain ⟨n, r, hr, hrel⟩ := hb j hj x u hx hxu v hev hv
  exact ⟨n + 2, r, applyVal_clo1 hr, hrel⟩

/-- **Witness.** The identity λ and the closure `fun p => return p` are related at every index. -/
theorem vrelI_id {P : Prog} (k : Nat) (nm : Name) (A : Expr) (bi : BinderInfo) (ρ : Env)
    (p : FVarId) :
    VRelI σ C P k (.lam nm A (.bvar 0) bi) (.clo ρ [p] (.return p)) := by
  refine vrelI_clo ⟨_, _, _, _, rfl⟩ fun j _ x u hx hxu v hev hv => ?_
  obtain ⟨s', hs', hb⟩ := srcEval_app_lam_inv hev
  have hsx : s' = x := by cases hx with | mk _ hfix _ => exact hfix s' hs'
  subst hsx
  simp only [Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, Keq.liftLooseBVars'_zero] at hb
  have hvx : v = s' := by cases hx with | mk _ hfix _ => exact hfix v hb
  subst hvx
  refine ⟨1, u, ?_, hxu⟩
  simp [evalCode, bindParams, Res.ofOption, Env.find?_cons_eq]

/-! ## Code rules

The cases of the code relation at an index for a closure stored in the environment and applied, and
for its creation; with them a closure created by `fun` and then applied is related at every index
(`cloEx_vcodeI`), and the run returns a value related to the kernel value (`cloEx_run`). -/

/-- `return x`, with `x` bound to a value related to a result. -/
theorem vcodeI_return {P : Prog} {k : Nat} {ρ : Env} {x : FVarId} {e : Expr} {w : Val}
    (hx : ρ.find? x = some w) (he : SimIota.Res σ C e) (hrel : VRelI σ C P k e w) :
    VCodeI σ C P k ρ e (.return x) := by
  intro v hev _
  have hve : v = e := by cases he with | mk _ hfix _ => exact hfix v hev
  subst hve
  exact ⟨1, w, by simp [evalCode, hx, Res.ofOption], hrel⟩

/-- **A function value applied** (`let r := f y; return r`): `f` bound to a function value related
at `k + 1` to `ef`, `y` to a value related at `k` to the result `ey`. -/
theorem vcodeI_appVar {P : Prog} {k : Nat} {ρ : Env} {f y r : FVarId} {nm : Name} {ty : Expr}
    {ef ey : Expr} {wf wy : Val} (hf : ρ.find? f = some wf) (hy : ρ.find? y = some wy)
    (hfun : FunVal wf) (hrf : VRelI σ C P (k + 1) ef wf) (hey : SimIota.Res σ C ey)
    (hry : VRelI σ C P k ey wy) :
    VCodeI σ C P k ρ (.app ef ey) (.let ⟨r, nm, ty, .fvar f #[.fvar y]⟩ (.return r)) := by
  intro v hev hv
  obtain ⟨n, w, hap, hrel⟩ := VRelI.app hrf hfun hey hry hev hv
  refine ⟨n + 3, w, ?_, hrel⟩
  have hap' : applyVal P (n + 1) wf [wy] = .ok w := applyVal_mono hap (by omega)
  simp [evalCode, evalLet, argVals, argVal, hf, hy, hap', Res.ofOption, bind, Res.bind, pure,
    Env.find?_cons_eq]

/-- **A closure created** (`fun g ps := b; c`): the continuation runs with `g` bound to the
closure of `b` in the current environment. -/
theorem vcodeI_fun {P : Prog} {k : Nat} {ρ : Env} {e : Expr} {d : FunDecl .pure} {c : Code .pure}
    {h : Purity.pure = .pure}
    (hk : VCodeI σ C P k ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) e c) :
    VCodeI σ C P k ρ e (.fun d c h) := by
  intro v hev hv
  obtain ⟨n, w, hrun, hrel⟩ := hk v hev hv
  exact ⟨n + 1, w, by rw [evalCode]; exact hrun, hrel⟩

/-! ## Witness: a closure created, stored and applied -/

/-- The variables of the example. -/
def gV : FVarId := ⟨`g⟩
def yV : FVarId := ⟨`y⟩
def zV : FVarId := ⟨`z⟩
def rV : FVarId := ⟨`r⟩

/-- `fun g y := return y; let r := g z; return r`. -/
def cloCode : Code .pure :=
  .fun ⟨gV, `g, #[⟨yV, `y, .const ``Nat List.nil, false⟩], .const ``Nat List.nil, .return yV⟩
    (.let ⟨rV, `r, .const ``Nat List.nil, .fvar gV #[.fvar zV]⟩ (.return rV)) rfl

/-- **The example is related at every index** to `(fun x => x) 3`, with `z` bound to `3`: the
closure created by `fun` is related to the λ by `vrelI_id`, its application by `vcodeI_appVar`. -/
theorem cloEx_vcodeI {P : Prog} (k : Nat) :
    VCodeI σ C P k [(zV, .nat 3)] (.app LcnfProof.Init.CloEx.idK (.lit (.natVal 3))) cloCode := by
  refine vcodeI_fun ?_
  refine vcodeI_appVar (wf := .clo [(zV, .nat 3)] [yV] (.return yV)) (wy := .nat 3)
    (by rfl) (by rfl) trivial ?_
    (SimIota.res_of_eval (C := C) (σ := σ) (.lit (k := 3))) (vrelI_of_vrel (.lit 3) k)
  exact vrelI_id (k + 1) `x (.const ``Nat []) .default [(zV, .nat 3)] yV

/-- **The run of the example** returns a value related by `VRel` to `3`. -/
theorem cloEx_run (C : Expr → Expr → Prop) (P : Prog) :
    ∃ n w, evalCode P n [(zV, .nat 3)] cloCode = .ok w ∧ VRel σ (.lit (.natVal 3)) w := by
  have hev : SrcEval σ C (.app LcnfProof.Init.CloEx.idK (.lit (.natVal 3))) (.lit (.natVal 3)) := by
    cases (LcnfProof.Init.CloEx.idK_three (σ := σ) (C := C)) with
    | cons h1 _ h2 => cases h2; exact h1
  obtain ⟨n, w, hrun, hrel⟩ := cloEx_vcodeI (σ := σ) (C := C) (P := P) 0 _ hev
    (SimIota.res_of_eval (C := C) (σ := σ) (.lit (k := 3)))
  refine ⟨n, w, hrun, ?_⟩
  rw [vrelI_iff] at hrel
  rcases hrel with hrel | ⟨-, ⟨_, _, _, _, hl⟩, -⟩
  · exact hrel
  · cases hl

end Middle.LcnfInit.RootClo
