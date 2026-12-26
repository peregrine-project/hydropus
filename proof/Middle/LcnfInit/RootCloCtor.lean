import Middle.LcnfInit.RootClo
import LcnfProof.Init.CloData
import LcnfProof.Init.FunAppN

/-!
# Closures stored in constructor values

`VRelI` (`RootClo.lean`) relates a constructor value as `VRel` does, so a constructor value with a
closure among its fields (an instance `Add.mk ◾ f` at the `init` stage) is related only through
the typed `LRel` at `FTy.ctor`. `VRelC` adds CertiRocq's constructor case
(`cc_approx_val`, `theories/LambdaANF/logical_relations_cc.v:53`: the fields related at the same
index): a kernel constructor spine `c ps as` (the parameters results) and an LCNF constructor
value `c ws` are related at `k` when each field of `as` is related at `k` to the corresponding field
of `ws`. The definition is by well-founded recursion on the index and the size of the LCNF value
(the closure case lowers the index, the constructor case the value).

Theorems: downward closure (`VRelC.mono`), data related by `VRel` (`vrelC_of_vrel`), the
application rule (`VRelC.app`), the closure rule (`vrelC_clo`), the fields of a constructor value
related by the constructor case (`VRelC.field`), and a witness: for a constructor with one parameter
and one field, `c T idK` and `.ctor c [◾, fun y => return y]` are related at every index
(`vrelC_inst`), and the field's application to a related argument runs (`vrelC_inst_app`). The
code rule of an instance method call: a projected field applied to a variable
(`let f := x.i; let r := f y; return r`, `vcodeC_projApp`), through the projection of a related
constructor value (`VRelC.proj`), with a witness that its hypotheses hold together on the
instance-shaped value (`instCall_vcodeC`). `VRelI`
does not imply `VRelC` at a function value: the argument position is contravariant, and `VRelC`
relates more arguments.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof LcnfProof.Keq

namespace Middle.LcnfInit.RootClo

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem sizeOf_field_lt {c : Name} {ws : List Val} {np i : Nat} {u : Val}
    (h : (ws.drop np)[i]? = some u) : sizeOf u < sizeOf (Val.ctor c ws) := by
  have hm : u ∈ ws := List.mem_of_mem_drop (List.mem_of_getElem? h)
  have := List.sizeOf_lt_of_mem hm
  simp only [Val.ctor.sizeOf_spec]
  omega

/-- **The step-indexed value relation with constructor values.** Data as by `VRel`; a constructor
value with its fields related at the same index; a function value and a λ as in `VRelI`. -/
def VRelC (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Nat → Expr → Val → Prop
  | k, e, .ctor c ws => VRel σ e (.ctor c ws) ∨
      (∃ (cv : ConstructorVal) (us : List Level) (ps as : List Expr),
        findDecl σ.decls c = some (.ctorInfo cv) ∧ σ.propInd cv.induct = false ∧
        c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧ ps.length = cv.numParams ∧ as.length = cv.numFields ∧
        ws.length = cv.numParams + cv.numFields ∧ e = mkAppN (.const c us) (ps ++ as).toArray ∧
        ∀ (i : Nat) (a : Expr) (u : Val), as[i]? = some a → (ws.drop cv.numParams)[i]? = some u →
          VRelC σ C P k a u)
  | k, e, w => VRel σ e w ∨
      (FunVal w ∧ (∃ nm A b bi, e = .lam nm A b bi) ∧ ∀ j < k, ∀ x u, SimIota.Res σ C x →
        VRelC σ C P j x u → ∀ v, SrcEval σ C (.app e x) v → SimIota.Res σ C v →
          ∃ n r, applyVal P n w [u] = .ok r ∧ VRelC σ C P j v r)
termination_by k _ w => (k, sizeOf w)
decreasing_by
  · exact Prod.Lex.right _ (sizeOf_field_lt ‹_›)
  · exact Prod.Lex.left _ _ ‹_›
  · exact Prod.Lex.left _ _ ‹_›

theorem funVal_clo {ρ : Env} {ps : List FVarId} {b : Code .pure} : FunVal (.clo ρ ps b) := trivial
theorem funVal_fn {g : Name} {vs : List Val} : FunVal (.fn g vs) := trivial

/-- The code relation at an index with `VRelC`. -/
def VCodeC (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (k : Nat) (ρ : Env) (e : Expr)
    (c : Code .pure) : Prop :=
  ∀ v, SrcEval σ C e v → SimIota.Res σ C v → ∃ n w, evalCode P n ρ c = .ok w ∧ VRelC σ C P k v w

theorem vrelC_ctor_iff {P : Prog} {k : Nat} {e : Expr} {c : Name} {ws : List Val} :
    VRelC σ C P k e (.ctor c ws) ↔ VRel σ e (.ctor c ws) ∨
      (∃ (cv : ConstructorVal) (us : List Level) (ps as : List Expr),
        findDecl σ.decls c = some (.ctorInfo cv) ∧ σ.propInd cv.induct = false ∧
        c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧ ps.length = cv.numParams ∧ as.length = cv.numFields ∧
        ws.length = cv.numParams + cv.numFields ∧ e = mkAppN (.const c us) (ps ++ as).toArray ∧
        ∀ (i : Nat) (a : Expr) (u : Val), as[i]? = some a → (ws.drop cv.numParams)[i]? = some u →
          VRelC σ C P k a u) := by
  rw [VRelC]

theorem vrelC_fun_iff {P : Prog} {k : Nat} {e : Expr} {w : Val} (hw : FunVal w) :
    VRelC σ C P k e w ↔ VRel σ e w ∨
      (FunVal w ∧ (∃ nm A b bi, e = .lam nm A b bi) ∧ ∀ j < k, ∀ x u, SimIota.Res σ C x →
        VRelC σ C P j x u → ∀ v, SrcEval σ C (.app e x) v → SimIota.Res σ C v →
          ∃ n r, applyVal P n w [u] = .ok r ∧ VRelC σ C P j v r) := by
  cases w with
  | clo ρ ps b => rw [VRelC]; intro _ _ h; cases h
  | fn g vs => rw [VRelC]; intro _ _ h; cases h
  | _ => simp [FunVal] at hw

/-- A value that is neither a constructor value nor a function: `VRel`. -/
theorem vrelC_other_iff {P : Prog} {k : Nat} {e : Expr} {w : Val} (hw : ¬ FunVal w)
    (hc : ∀ c ws, w ≠ .ctor c ws) : VRelC σ C P k e w ↔ VRel σ e w := by
  cases w with
  | ctor c ws => exact absurd rfl (hc c ws)
  | clo ρ ps b => exact absurd trivial hw
  | fn g vs => exact absurd trivial hw
  | erased => rw [VRelC]; simp [FunVal]; intro _ _ h; cases h
  | nat n => rw [VRelC]; simp [FunVal]; intro _ _ h; cases h
  | str s => rw [VRelC]; simp [FunVal]; intro _ _ h; cases h

/-- **Downward closure** in the index. -/
theorem VRelC.mono {P : Prog} : ∀ (w : Val) {j k : Nat} {e : Expr}, j ≤ k →
    VRelC σ C P k e w → VRelC σ C P j e w
  | .ctor c ws, j, k, e, hjk, h => by
    rw [vrelC_ctor_iff] at h ⊢
    rcases h with h | ⟨cv, us, ps, as, h1, h2, h3, h4, h5, h6, h7, h8, hf⟩
    · exact .inl h
    · exact .inr ⟨cv, us, ps, as, h1, h2, h3, h4, h5, h6, h7, h8,
        fun i a u ha hu => VRelC.mono u hjk (hf i a u ha hu)⟩
  | .clo ρ ps b, j, k, e, hjk, h => by
    rw [vrelC_fun_iff funVal_clo] at h ⊢
    rcases h with h | ⟨hf, hl, h⟩
    · exact .inl h
    · exact .inr ⟨hf, hl, fun i hi => h i (Nat.lt_of_lt_of_le hi hjk)⟩
  | .fn g vs, j, k, e, hjk, h => by
    rw [vrelC_fun_iff funVal_fn] at h ⊢
    rcases h with h | ⟨hf, hl, h⟩
    · exact .inl h
    · exact .inr ⟨hf, hl, fun i hi => h i (Nat.lt_of_lt_of_le hi hjk)⟩
  | .erased, j, k, e, _, h => by
    rw [vrelC_other_iff (by simp [FunVal]) (by simp)] at h ⊢; exact h
  | .nat n, j, k, e, _, h => by
    rw [vrelC_other_iff (by simp [FunVal]) (by simp)] at h ⊢; exact h
  | .str s, j, k, e, _, h => by
    rw [vrelC_other_iff (by simp [FunVal]) (by simp)] at h ⊢; exact h
termination_by w => sizeOf w
decreasing_by exact sizeOf_field_lt ‹_›

/-- Data related by `VRel` are related at every index. -/
theorem vrelC_of_vrel {P : Prog} {e : Expr} {w : Val} (h : VRel σ e w) (k : Nat) :
    VRelC σ C P k e w := by
  cases w with
  | ctor c ws => rw [vrelC_ctor_iff]; exact .inl h
  | clo ρ ps b => rw [vrelC_fun_iff funVal_clo]; exact .inl h
  | fn g vs => rw [vrelC_fun_iff funVal_fn]; exact .inl h
  | erased => rw [vrelC_other_iff (by simp [FunVal]) (by simp)]; exact h
  | nat n => rw [vrelC_other_iff (by simp [FunVal]) (by simp)]; exact h
  | str s => rw [vrelC_other_iff (by simp [FunVal]) (by simp)]; exact h

/-- **Application.** -/
theorem VRelC.app {P : Prog} {k : Nat} {f x v : Expr} {w u : Val}
    (hf : VRelC σ C P (k + 1) f w) (hw : FunVal w) (hx : SimIota.Res σ C x)
    (hxu : VRelC σ C P k x u) (hev : SrcEval σ C (.app f x) v) (hv : SimIota.Res σ C v) :
    ∃ n r, applyVal P n w [u] = .ok r ∧ VRelC σ C P k v r := by
  rw [vrelC_fun_iff hw] at hf
  rcases hf with hf | ⟨-, -, hf⟩
  · exact absurd hf (not_vrel_fun hw)
  · exact hf k (Nat.lt_succ_self k) x u hx hxu v hev hv

/-- **A closure of one parameter.** -/
theorem vrelC_clo {P : Prog} {k : Nat} {e : Expr} {ρ : Env} {p : FVarId} {b : Code .pure}
    (hl : ∃ nm A b bi, e = .lam nm A b bi) (hb : ∀ j < k, ∀ x u, SimIota.Res σ C x →
      VRelC σ C P j x u → VCodeC σ C P j (bindParams ρ [p] [u]) (.app e x) b) :
    VRelC σ C P k e (.clo ρ [p] b) := by
  rw [vrelC_fun_iff funVal_clo]
  refine .inr ⟨trivial, hl, fun j hj x u hx hxu v hev hv => ?_⟩
  obtain ⟨n, r, hr, hrel⟩ := hb j hj x u hx hxu v hev hv
  exact ⟨n + 2, r, applyVal_clo1 hr, hrel⟩

/-- The identity λ and `fun p => return p`, at every index. -/
theorem vrelC_id {P : Prog} (k : Nat) (nm : Name) (A : Expr) (bi : BinderInfo) (ρ : Env)
    (p : FVarId) :
    VRelC σ C P k (.lam nm A (.bvar 0) bi) (.clo ρ [p] (.return p)) := by
  refine vrelC_clo ⟨_, _, _, _, rfl⟩ fun j _ x u hx hxu v hev hv => ?_
  obtain ⟨s', hs', hb⟩ := srcEval_app_lam_inv hev
  have hsx : s' = x := by cases hx with | mk _ hfix _ => exact hfix s' hs'
  subst hsx
  simp only [Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, Keq.liftLooseBVars'_zero] at hb
  have hvx : v = s' := by cases hx with | mk _ hfix _ => exact hfix v hb
  subst hvx
  exact ⟨1, u, by simp [evalCode, bindParams, Res.ofOption, Env.find?_cons_eq], hxu⟩

/-- **The fields of a constructor value** related by the constructor case. -/
theorem VRelC.field {P : Prog} {k : Nat} {c : Name} {cv : ConstructorVal} {us : List Level}
    {ps as : List Expr} {ws : List Val} {i : Nat} {a : Expr} {u : Val}
    (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (h : VRelC σ C P k (mkAppN (.const c us) (ps ++ as).toArray) (.ctor c ws))
    (hps : ps.length = cv.numParams) (hnv : ¬ VRel σ (mkAppN (.const c us) (ps ++ as).toArray) (.ctor c ws))
    (ha : as[i]? = some a) (hu : (ws.drop cv.numParams)[i]? = some u) :
    VRelC σ C P k a u := by
  rw [vrelC_ctor_iff] at h
  rcases h with h | ⟨cv', us', ps', as', h1, -, -, -, h5, -, -, h8, hf⟩
  · exact absurd h hnv
  · rw [hc] at h1
    cases h1
    obtain ⟨-, -, hpa⟩ := SimIota.mkAppN_inj h8
    have hps' : ps = ps' := by
      have := congrArg (List.take cv.numParams) hpa
      rwa [List.take_left' hps, List.take_left' h5] at this
    subst hps'
    have has : as = as' := List.append_cancel_left hpa
    subst has
    exact hf i a u ha hu

/-- **Witness: a closure stored in a constructor value.** For a constructor `c` with one parameter
and one field, the kernel value `c T idK` and the LCNF value `.ctor c [◾, fun y => return y]` (the
shape of an instance `Add.mk ◾ f` at the `init` stage) are related at every index. -/
theorem vrelC_inst {P : Prog} (k : Nat) {c : Name} {cv : ConstructorVal} {us : List Level}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = false)
    (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) (hnp : cv.numParams = 1) (hnf : cv.numFields = 1)
    (T : Expr) (ρ : Env) (y : FVarId) :
    VRelC σ C P k (mkAppN (.const c us) ([T] ++ [LcnfProof.Init.CloEx.idK]).toArray)
      (.ctor c [.erased, .clo ρ [y] (.return y)]) := by
  rw [vrelC_ctor_iff]
  refine .inr ⟨cv, us, [T], [LcnfProof.Init.CloEx.idK], hc, hp, h0, h1, by simp [hnp],
    by simp [hnf], by simp [hnp, hnf], rfl, fun i a u ha hu => ?_⟩
  match i, ha, hu with
  | 0, ha, hu =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    rw [hnp] at hu
    simp only [List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero,
      Option.some.injEq] at hu
    subst ha hu
    exact vrelC_id k `x (.const ``Nat []) .default ρ y

/-- `VRel` relates no constructor value with a closure among its arguments. -/
theorem not_vrel_inst {e : Expr} {c : Name} {ρ : Env} {y : FVarId} :
    ¬ VRel σ e (.ctor c [.erased, .clo ρ [y] (.return y)]) := by
  intro h
  generalize hW : Val.ctor c [.erased, .clo ρ [y] (.return y)] = W at h
  cases h with
  | ctor _ _ _ _ hl _ =>
    cases hW
    cases hl with
    | cons _ hl2 =>
      cases hl2 with
      | cons h2 _ => exact not_vrel_fun funVal_clo h2
  | lit => cases hW
  | zero => cases hW
  | succ => cases hW
  | erased => cases hW

/-- The field of the witness applied to a related argument: a result related at `k` to every kernel
value of the application. -/
theorem vrelC_inst_app {P : Prog} (k : Nat) {c : Name} {cv : ConstructorVal} {us : List Level}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = false)
    (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) (hnp : cv.numParams = 1) (hnf : cv.numFields = 1)
    (T : Expr) (ρ : Env) (y : FVarId) {x v : Expr} {u : Val} (hx : SimIota.Res σ C x) (hxu : VRelC σ C P k x u)
    (hev : SrcEval σ C (.app LcnfProof.Init.CloEx.idK x) v) (hv : SimIota.Res σ C v) :
    ∃ n r, applyVal P n (.clo ρ [y] (.return y)) [u] = .ok r ∧ VRelC σ C P k v r := by
  have hfield := VRelC.field (us := us) hc
    (vrelC_inst (k + 1) hc hp h0 h1 hnp hnf T ρ y (C := C) (P := P) (us := us))
    (by simp [hnp]) not_vrel_inst (i := 0) (by rfl) (by rw [hnp]; rfl)
  exact VRelC.app hfield funVal_clo hx hxu hev hv

/-- **Projection.** The projection of a related constructor value (a result) evaluates to the field,
which is related at the same index to the field of the LCNF value. -/
theorem VRelC.proj {P : Prog} {k : Nat} {c S : Name} {cv : ConstructorVal} {e a : Expr}
    {ws : List Val} {i : Nat} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hres : SimIota.Res σ C e) (h : VRelC σ C P k e (.ctor c ws))
    (hnv : ¬ VRel σ e (.ctor c ws)) (hS : σ.propInd S = false)
    (hev : SrcEval σ C (.proj S i e) a) :
    ∃ u, (ws.drop cv.numParams)[i]? = some u ∧ VRelC σ C P k a u := by
  rw [vrelC_ctor_iff] at h
  rcases h with h | ⟨cv', us, ps, as, h1, -, -, -, h5, h6, h7, h8, hf⟩
  · exact absurd h hnv
  rw [hc] at h1
  cases h1
  obtain ⟨m, fs, hm, hcv, hfi⟩ := srcEval_proj_inv hS hev
  have hme := LcnfProof.Init.CloData.fixed_of_res hres m hm
  subst hme
  obtain ⟨c', us', cv', ps', hc', -, -, hpl', -, he⟩ := hcv
  rw [h8] at he
  obtain ⟨rfl, -, hargs⟩ := SimIota.mkAppN_inj he
  rw [hc] at hc'
  cases hc'
  have hfs : fs = as := by
    have h1 := congrArg (List.drop cv.numParams) hargs
    rw [List.drop_left' h5, List.drop_left' hpl'] at h1
    exact h1.symm
  subst hfs
  have hil : i < (ws.drop cv.numParams).length := by
    rw [List.length_drop, h7]
    have := (List.getElem?_eq_some_iff.mp hfi).1
    omega
  exact ⟨_, List.getElem?_eq_getElem hil, hf i a _ hfi (List.getElem?_eq_getElem hil)⟩

/-- **An instance method call** (`let f := x.i; let r := f y; return r`): `x` bound to a constructor
value related at `k + 1` to the result `ex` (not by `VRel`: a field is a function), `y` to a value
related at `k` to the result `ey`, `y` other than `f`; the field is a function value. -/
theorem vcodeC_projApp {P : Prog} {k : Nat} {ρ : Env} {x y f r : FVarId} {nf nr : Name}
    {tf tr : Expr} {c S : Name} {cv : ConstructorVal} {ws : List Val} {i : Nat} {ex ey : Expr}
    {wy : Val} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hPc : P.ctor? c = some (cv.numParams, cv.numFields))
    (hx : ρ.find? x = some (.ctor c ws)) (hy : ρ.find? y = some wy)
    (hex : SimIota.Res σ C ex) (hrx : VRelC σ C P (k + 1) ex (.ctor c ws))
    (hnv : ¬ VRel σ ex (.ctor c ws)) (hS : σ.propInd S = false)
    (hfun : ∀ u, (ws.drop cv.numParams)[i]? = some u → FunVal u)
    (hey : SimIota.Res σ C ey) (hry : VRelC σ C P k ey wy) (hfy : y ≠ f) :
    VCodeC σ C P k ρ (.app (.proj S i ex) ey)
      (.let ⟨f, nf, tf, .proj S i x⟩ (.let ⟨r, nr, tr, .fvar f #[.fvar y]⟩ (.return r))) := by
  intro v hev hv
  obtain ⟨g, hg, hgv, -⟩ := LcnfProof.Init.FunAppN.srcEval_app_split
    (fun c' us' h => by simp [Expr.getAppFn] at h) hev
  obtain ⟨u, hu, hgu⟩ := VRelC.proj hc hex hrx hnv hS hg
  have hgres : SimIota.Res σ C g := SimIota.res_of_eval hg
  obtain ⟨n, w, hap, hrel⟩ := VRelC.app hgu (hfun u hu) hey hry hgv hv
  have hu' : ws[cv.numParams + i]? = some u := by rw [← List.getElem?_drop]; exact hu
  refine ⟨n + 5, w, ?_, hrel⟩
  have hap' : applyVal P (n + 2) u [wy] = .ok w := applyVal_mono hap (by omega)
  have hy' : Env.find? ((f, u) :: ρ) y = some wy := by rw [Env.find?_cons_ne hfy]; exact hy
  simp [evalCode, evalLet, argVals, argVal, hx, hy', hPc, hu', hap', Res.ofOption, bind, Res.bind,
    pure, Env.find?_cons_eq]

/-- A saturated constructor spine of results is a result. -/
theorem res_ctor {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hlen : as.length = cv.numParams + cv.numFields)
    (hres : ∀ a ∈ as, SimIota.Res σ C a) : SimIota.Res σ C (mkAppN (.const c us) as.toArray) := by
  refine .mk (.ctor hc hlen)
    (SimIota.fixed_ctor hc hlen fun a ha => LcnfProof.Init.CloData.fixed_of_res (hres a ha)) ?_
  intro c' us' cv' as' _ he a ha
  obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj he
  exact hres a ha

/-- **Witness: an instance method call.** With `x` bound to the instance-shaped value of
`vrelC_inst` (a constructor with one parameter and one field, the field `fun y' => return y'`) and
`y` to a value related to the result `ey`, `let f := x.0; let r := f y; return r` is related at every
index to `(c T idK).0 ey`: every hypothesis of `vcodeC_projApp` holds. -/
theorem instCall_vcodeC {P : Prog} (k : Nat) {c S : Name} {cv : ConstructorVal} {us : List Level}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = false)
    (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) (hnp : cv.numParams = 1) (hnf : cv.numFields = 1)
    (hPc : P.ctor? c = some (cv.numParams, cv.numFields)) (hS : σ.propInd S = false)
    {T ey : Expr} (hT : SimIota.Res σ C T) (hey : SimIota.Res σ C ey) {wy : Val}
    (hry : VRelC σ C P k ey wy) {ρ ρ' : Env} {x y y' f r : FVarId} {nf nr : Name} {tf tr : Expr}
    (hx : ρ.find? x = some (.ctor c [.erased, .clo ρ' [y'] (.return y')]))
    (hy : ρ.find? y = some wy) (hfy : y ≠ f) :
    VCodeC σ C P k ρ
      (.app (.proj S 0 (mkAppN (.const c us) ([T] ++ [LcnfProof.Init.CloEx.idK]).toArray)) ey)
      (.let ⟨f, nf, tf, .proj S 0 x⟩ (.let ⟨r, nr, tr, .fvar f #[.fvar y]⟩ (.return r))) := by
  have hid : SimIota.Res σ C LcnfProof.Init.CloEx.idK :=
    SimIota.res_of_eval (C := C) (σ := σ) (.atom (by simp [LcnfProof.Init.CloEx.idK, SrcAtom]))
  have hex : SimIota.Res σ C (mkAppN (.const c us) ([T] ++ [LcnfProof.Init.CloEx.idK]).toArray) :=
    res_ctor hc (by simp [hnp, hnf]) (by
      intro a ha
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hT
      · exact hid)
  refine vcodeC_projApp hc hPc hx hy hex (vrelC_inst (k + 1) hc hp h0 h1 hnp hnf T ρ' y')
    not_vrel_inst hS (fun u hu => ?_) hey hry hfy
  rw [hnp] at hu
  simp only [List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.some.injEq] at hu
  subst hu
  exact funVal_clo

end Middle.LcnfInit.RootClo
