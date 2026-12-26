import LcnfProof.Init.FunRec
import LcnfProof.Init.DeltaFwd

/-!
# Calls of declarations given by their semantics

The rule of `VConv` for calls (`Keq/SimVar.lean`) relates a call to a kernel call when the callee satisfies its
semantic premise; `vconv_callS` discharges that premise from `CallSem` (`Init/FunParam.lean`) on
data arguments, the form that `callSem_delta` and `callSem_rec` (`Init/FunRec.lean`) give for
declarations whose code has function-typed variables (a parameter of function type, a closure
created by `fun`). The premise that the kernel call evaluates its arguments first holds for a
declaration unfolded by δ (`callStrict_delta`, from `srcEval_app_delta` and its converse
`srcEval_unfold_spine`), and the weaker premise of `vsem_call` (the arguments of a call have values)
for a declaration with a pre-definition (`argsEval_deltaRec`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunCall

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.FunParam LcnfProof.Init.FunRec

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **The conversion of a call from `CallSem`** on data arguments. -/
theorem vconv_callS {P : Prog} {N : List FVarId} {R : RCtx} {g : Name} {us : List Level}
    {ds : List Den} {es : List Expr}
    (hcs : CallSem σ C P g us (es.map fun _ => none) (fun _ => True))
    (hstr : ∀ θ v, ResSubst σ C θ → SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      ∃ vs : List Expr, es.length = vs.length ∧
        (∀ (i : Nat) a b, (es.map (substF θ 0))[i]? = some a → vs[i]? = some b →
          SrcEval σ C a b) ∧
        SrcEval σ C (mkAppN (.const g us) vs.toArray) v)
    (hl : VConvL σ C P N R ds es) :
    VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray) := by
  refine .callS (fun vs ws v hvl hvw hres hev => ?_) hstr hl
  refine hcs vs ws v (by simp [hvl]) (by rw [← VRelL.length_eq hvw]; simp [hvl]) ?_ trivial hev
  intro i t a w ht ha hw
  have ht' : t = none := by
    rw [List.getElem?_map] at ht
    cases h : es[i]? with
    | none => rw [h] at ht; cases ht
    | some _ => rw [h] at ht; cases ht; rfl
  subst ht'
  obtain ⟨w', hw', hv⟩ := VRelL.getElem? hvw ha
  rw [hw] at hw'; cases hw'
  exact ⟨hres a (List.mem_of_getElem? ha), hv⟩

/-- A call of a declaration unfolded by δ evaluates its arguments first. -/
theorem callStrict_delta {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {es : List Expr}
    (hlam : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg)) :
    ∀ θ v, ResSubst σ C θ → SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      ∃ vs : List Expr, es.length = vs.length ∧
        (∀ (i : Nat) a b, (es.map (substF θ 0))[i]? = some a → vs[i]? = some b →
          SrcEval σ C a b) ∧
        SrcEval σ C (mkAppN (.const g us) vs.toArray) v := by
  intro θ v _ h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ :=
    srcEval_app_delta hu _ (by rw [List.length_map]; exact hlam) v h
  refine ⟨vs, by simpa using hvl, hargs, ?_⟩
  refine DeltaFwd.srcEval_unfold_spine hu vs vs v
    (by rw [← hvl, List.length_map]; exact hlam) rfl ?_ hv
  intro i a w ha hw
  rw [ha] at hw; cases hw
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ha
  have hi' : i < (es.map (substF θ 0)).length := by rw [hvl]; exact hi
  exact SrcSelf.srcEval_self (hargs i _ a (List.getElem?_eq_getElem hi') ha)

/-- A saturated call of a declaration with a pre-definition evaluates its arguments. -/
theorem argsEval_deltaRec {g : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr}
    (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    {k : Nat} (hk : k = lamArity pre) :
    ∀ (as : List Expr) va, as.length = k → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∀ a ∈ as, ∃ v, SrcEval σ C a v := by
  intro as va hl h a ha
  obtain ⟨vs, hvl, hargs, -⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre (by rw [hl, hk]) h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨vs[i], hargs i _ _ (by simp [hi]) (by simp [show i < vs.length by omega])⟩

/-- A call of a declaration unfolded by δ evaluates its arguments. -/
theorem argsEval_delta {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) {k : Nat}
    (hk : k ≤ lamArity (Pure.instLevels ci.levelParams us eg)) :
    ∀ (as : List Expr) va, as.length = k → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∀ a ∈ as, ∃ v, SrcEval σ C a v := by
  intro as va hl h a ha
  obtain ⟨vs, hvl, hargs, -⟩ := srcEval_app_delta hu as (by rw [hl]; exact hk) va h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨vs[i], hargs i _ _ (by simp [hi]) (by simp [show i < vs.length by omega])⟩

/-! ## A callee checked by `VConv` -/

/-- The run-time values of variables bound by `bindParams`. -/
theorem denValL_vars {P : Prog} {ys : List FVarId} (hnd : ys.Nodup) {ws ws' : List Val}
    (hl : ys.length = ws.length) (h : DenValL P (bindParams [] ys ws) (ys.map Den.var) ws') :
    ws' = ws := by
  apply List.ext_getElem?
  intro j
  cases hy : ys[j]? with
  | none =>
    have h1 : ys.length ≤ j := List.getElem?_eq_none_iff.mp hy
    have h2 := DenValL.length_eq h
    simp only [List.length_map] at h2
    rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]
  | some y =>
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hy
    have hd : (ys.map Den.var)[j]? = some (.var y) := by simp [hy]
    obtain ⟨w', hw', hdv⟩ := DenValL.getElem? h hd
    cases hdv with
    | var hf =>
      have hjw : j < ws.length := by omega
      have : (bindParams [] ys ws).find? y = some ws[j] :=
        lk_bind_mem ys ws [] hnd j y ws[j] hy (by simp [hjw])
      rw [this] at hf; cases hf
      rw [hw']; simp [hjw]

/-- **A callee whose call on variables `VConv` relates to the kernel call** satisfies `CallSem` on
data arguments (`vconv_sim` in the environment that binds the variables to the arguments). -/
theorem callSem_of_vconv {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {g : Name}
    {us : List Level} {ys : List FVarId} (hnd : ys.Nodup)
    (hv : VConv σ C P [] RCtx.none (.const g (ys.map Den.var))
      (mkAppN (.const g us) (ys.map Expr.fvar).toArray)) :
    CallSem σ C P g us (ys.map fun _ => none) (fun _ => True) := by
  intro as ws va hal hwl hrel _ hev
  simp only [List.length_map] at hal hwl
  let θ : List (FVarId × Expr) := (ys.zip as).reverse ++ []
  let ρ : Env := bindParams [] ys ws
  have hθp : ∀ (j : Nat) q a, ys[j]? = some q → as[j]? = some a → sfind θ q = some a :=
    fun j q a hq ha => lk_bind_mem ys as [] hnd j q a hq ha
  have hsr : SubstRel σ C θ ρ := by
    intro q a hq
    by_cases hqy : q ∈ ys
    · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqy
      have hja : j < as.length := by omega
      have hjw : j < ws.length := by omega
      have ha : a = as[j] := by
        rw [hθp j q as[j] (by rw [← hjq]; simp [hj]) (by simp [hja])] at hq
        cases hq; rfl
      subst ha
      have hok := hrel j none as[j] ws[j] (by simp [hj]) (by simp [hja]) (by simp [hjw])
      exact ⟨hok.1, ws[j], lk_bind_mem ys ws [] hnd j q _ (by rw [← hjq]; simp [hj])
        (by simp [hjw]), hok.2⟩
    · have : sfind θ q = none := by
        unfold sfind; rw [lk_bind_notin ys as [] hqy]; rfl
      rw [this] at hq; cases hq
  have hsub : (ys.map Expr.fvar).map (substF θ 0) = as := by
    apply List.ext_getElem?
    intro j
    cases hy : ys[j]? with
    | none =>
      have : ys.length ≤ j := List.getElem?_eq_none_iff.mp hy
      rw [List.getElem?_eq_none_iff.mpr (by simp; omega), List.getElem?_eq_none_iff.mpr (by omega)]
    | some y =>
      obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hy
      have hja : j < as.length := by omega
      simp only [List.map_map, List.getElem?_map, hy, Option.map_some, Function.comp]
      rw [substF_fvar_some (hθp j y as[j] hy (by simp [hja]))]
      simp [hja]
  have hev' : SrcEval σ C (substF θ 0 (mkAppN (.const g us) (ys.map Expr.fvar).toArray)) va := by
    rw [substF_mkAppN, substF_const, hsub]; exact hev
  obtain ⟨w, hdw, hvw⟩ := vconv_sim hwf hN hv θ ρ (fun _ hq => by cases hq)
    (fun _ _ hq => by cases hq) hsr trivial hev'
  cases hdw with
  | const hl hc =>
    rw [denValL_vars hnd (by omega) hl] at hc
    exact ⟨_, w, hc, hvw⟩

end LcnfProof.Init.FunCall
