import LcnfProof.Init.FunParam

/-!
# Declarations with function-typed parameters

`callSem_rec`: a declaration evaluated through its pre-definition (`deltaRec`), some of whose
parameters are function-typed (`Ts`: `none` for data, `some t` for a function at `t`), satisfies
`CallSem` (`Init/FunParam.lean`) on every related argument list when its code satisfies `FSem`
against the pre-definition applied to its parameters, for every binding `Φ` of the function-typed
parameters (`ParamPhi`), under the hypothesis that the calls to itself on a smaller decreasing
argument satisfy `CallSem`. The proof is the induction on the size of the decreasing argument of
the case `appRec` of `vconv_sim` (`Keq/SimVar.lean`), with the arguments split into the data
substitution (`dataSubst`, related by `SubstRel`) and the function-typed ones (`funPhi`, related by
`FRel`).

`callSem_of_vconv`: a callee whose parameters are all data satisfies `CallSem` when `VConv` relates
its call on variables to the kernel call (the obligation that `chk`'s key table discharges), by
`vconv_sim` in the environment of the arguments.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunRec

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Splitting the arguments -/

/-- The data parameters with their arguments. -/
def dataSubst : List FVarId → List (Option FTy) → List Expr → List (FVarId × Expr)
  | p :: ps, none :: Ts, a :: as => (p, a) :: dataSubst ps Ts as
  | _ :: ps, some _ :: Ts, _ :: as => dataSubst ps Ts as
  | _, _, _ => []

/-- The function-typed parameters with their types and arguments. -/
def funPhi : List FVarId → List (Option FTy) → List Expr → List (FVarId × FTy × Expr)
  | _ :: ps, none :: Ts, _ :: as => funPhi ps Ts as
  | p :: ps, some t :: Ts, a :: as => (p, t, a) :: funPhi ps Ts as
  | _, _, _ => []

theorem mem_dataSubst : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr}
    {q : FVarId} {a : Expr}, (q, a) ∈ dataSubst ps Ts as →
    ∃ j : Nat, ps[j]? = some q ∧ Ts[j]? = some none ∧ as[j]? = some a
  | p :: ps, none :: Ts, b :: as, q, a, h => by
    simp only [dataSubst, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, rfl, rfl, rfl⟩
    · obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst h
      exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | p :: ps, some _ :: Ts, b :: as, q, a, h => by
    simp only [dataSubst] at h
    obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst h
    exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h | _ :: _, _ :: _, [], _, _, h => by
    simp [dataSubst] at h

theorem mem_funPhi : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr}
    {q : FVarId} {t : FTy} {a : Expr}, (q, t, a) ∈ funPhi ps Ts as →
    ∃ j : Nat, ps[j]? = some q ∧ Ts[j]? = some (some t) ∧ as[j]? = some a
  | p :: ps, none :: Ts, b :: as, q, t, a, h => by
    simp only [funPhi] at h
    obtain ⟨j, h1, h2, h3⟩ := mem_funPhi h
    exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | p :: ps, some _ :: Ts, b :: as, q, t, a, h => by
    simp only [funPhi, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, rfl, rfl, rfl⟩
    · obtain ⟨j, h1, h2, h3⟩ := mem_funPhi h
      exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | [], _, _, _, _, _, h | _ :: _, [], _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, h => by
    simp [funPhi] at h

theorem funPhi_of : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr} (j : Nat)
    {q : FVarId} {t : FTy} {a : Expr}, ps[j]? = some q → Ts[j]? = some (some t) → as[j]? = some a →
    (q, t, a) ∈ funPhi ps Ts as
  | p :: ps, none :: Ts, b :: as, 0, q, t, a, _, h2, _ => by simp at h2
  | p :: ps, some _ :: Ts, b :: as, 0, q, t, a, h1, h2, h3 => by
    simp at h1 h2 h3; subst h1 h2 h3; simp [funPhi]
  | p :: ps, none :: Ts, b :: as, j + 1, q, t, a, h1, h2, h3 => by
    simp only [funPhi]
    exact funPhi_of j (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | p :: ps, some _ :: Ts, b :: as, j + 1, q, t, a, h1, h2, h3 => by
    simp only [funPhi]
    exact List.mem_cons_of_mem _ (funPhi_of j (by simpa using h1) (by simpa using h2)
      (by simpa using h3))
  | [], _, _, _, _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h3 => by simp at h3

theorem dom_funPhi_sub : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr}
    {q : FVarId}, q ∈ dom (funPhi ps Ts as) →
    ∃ (j : Nat) (t : FTy), ps[j]? = some q ∧ Ts[j]? = some (some t) := by
  intro ps Ts as q h
  simp only [dom, List.mem_map] at h
  obtain ⟨⟨q', t, a⟩, hm, rfl⟩ := h
  obtain ⟨j, h1, h2, -⟩ := mem_funPhi hm
  exact ⟨j, t, h1, h2⟩

/-- A data parameter is not function-typed. -/
theorem not_dom_funPhi {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr}
    (hnd : ps.Nodup) {j : Nat} {q : FVarId} (hq : ps[j]? = some q) (ht : Ts[j]? = some none) :
    q ∉ dom (funPhi ps Ts as) := by
  intro h
  obtain ⟨j', t, h1, h2⟩ := dom_funPhi_sub h
  have : j' = j := by
    obtain ⟨hj', e1⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.mp hq
    exact (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
  subst this
  rw [ht] at h2; cases h2

theorem dom_funPhi_nodup : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr},
    ps.Nodup → (dom (funPhi ps Ts as)).Nodup
  | p :: ps, none :: Ts, b :: as, hnd => by
    simp only [funPhi]; exact dom_funPhi_nodup (List.nodup_cons.mp hnd).2
  | p :: ps, some t :: Ts, b :: as, hnd => by
    simp only [funPhi, dom, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, dom_funPhi_nodup (List.nodup_cons.mp hnd).2⟩
    obtain ⟨j, t', h1, -⟩ := dom_funPhi_sub (ps := ps) (Ts := Ts) (as := as) hm
    exact (List.nodup_cons.mp hnd).1 (List.mem_of_getElem? h1)
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [funPhi, dom]

theorem sfind_dataSubst : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr},
    ps.Nodup → ∀ (j : Nat) {q : FVarId} {a : Expr}, ps[j]? = some q → Ts[j]? = some none →
    as[j]? = some a → sfind (dataSubst ps Ts as) q = some a
  | p :: ps, none :: Ts, b :: as, hnd, 0, q, a, h1, _, h3 => by
    simp at h1 h3; subst h1 h3; simp [dataSubst, sfind]
  | p :: ps, some _ :: Ts, b :: as, _, 0, q, a, _, h2, _ => by simp at h2
  | p :: ps, none :: Ts, b :: as, hnd, j + 1, q, a, h1, h2, h3 => by
    have hq : q ∈ ps := List.mem_of_getElem? (by simpa using h1)
    have hpq : p ≠ q := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hq)
    have ih := sfind_dataSubst (List.nodup_cons.mp hnd).2 j (by simpa using h1)
      (by simpa using h2) (by simpa using h3)
    have hb : (p == q) = false := by simpa using hpq
    unfold sfind at ih ⊢
    simp only [dataSubst, List.find?_cons, hb]
    exact ih
  | p :: ps, some _ :: Ts, b :: as, hnd, j + 1, q, a, h1, h2, h3 => by
    simp only [dataSubst]
    exact sfind_dataSubst (List.nodup_cons.mp hnd).2 j (by simpa using h1) (by simpa using h2)
      (by simpa using h3)
  | [], _, _, _, _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h3 => by simp at h3

theorem sfind_dataSubst_mem {ps : List FVarId} {Ts : List (Option FTy)} {as : List Expr}
    {q : FVarId} {a : Expr} (h : sfind (dataSubst ps Ts as) q = some a) :
    (q, a) ∈ dataSubst ps Ts as := by
  unfold sfind at h
  cases hf : (dataSubst ps Ts as).find? (·.1 == q) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h; cases h
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp at he
    rw [← he]; exact hm

/-! ## The recursion -/

/-- **A declaration with function-typed parameters, evaluated through its pre-definition.** -/
theorem callSem_rec {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure}
    {ci : ConstantInfo} {pre : Expr} {Ts : List (Option FTy)} {i : Nat} {p : FVarId}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    (hlen : Ts.length = dg.params.size) (hpos : 0 < dg.params.size)
    (hlamp : Ts.length = lamArity pre)
    (hlam : Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us pre))
    (hnd : (declParams dg).Nodup)
    (hocc : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us pre) = false)
    (hfr : ∀ ws, LetFresh (bindParams [] (declParams dg) ws) body)
    (hpi : (declParams dg)[i]? = some p) (hTi : Ts[i]? = some none)
    (hbody : ∀ as : List Expr, as.length = Ts.length →
      FSem σ C P
        (fun B => CallSem σ C P g us Ts (fun as => ∃ a, as[i]? = some a ∧ Total.vsz a < B))
        (funPhi (declParams dg) Ts as) [] ⟨none, [p], [], [], []⟩
        (betaN (Pure.instLevels ci.levelParams us pre) ((declParams dg).map .fvar)) body) :
    CallSem σ C P g us Ts (fun _ => True) := by
  let ps := declParams dg
  let E := Pure.instLevels ci.levelParams us pre
  have hpsl : ps.length = Ts.length := by simp [ps, declParams, hlen]
  have key : ∀ (B : Nat) (as : List Expr) (ws : List Val) (va : Expr), as.length = Ts.length →
      ws.length = Ts.length →
      (∀ (j : Nat) t a w, Ts[j]? = some t → as[j]? = some a → ws[j]? = some w →
        ArgOK σ C P t a w) →
      (∃ a, as[i]? = some a ∧ Total.vsz a < B) →
      SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∃ n w, constApp P n g ws = .ok w ∧ VRel σ va w := by
    intro B
    induction B with
    | zero => intro _ _ _ _ _ _ ⟨a, _, h0⟩; omega
    | succ B ih =>
      intro as ws va hal hwl hrel ⟨a, ha, hsz⟩ hev
      -- the arguments are values
      have hfixA : ∀ (j : Nat) b, as[j]? = some b → SimIota.Fixed σ C b := by
        intro j b hb
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
        have hjT : j < Ts.length := by rw [← hal]; exact hj
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j Ts[j] as[j] ws[j] (by simp [hjT]) (by simp [hj]) (by simp [hjw])
        cases ht : Ts[j] with
        | none =>
          rw [ht] at hok
          cases hok.1 with | mk _ hfx _ => exact hfx
        | some t =>
          rw [ht] at hok
          exact KVal.fixed hok.1
      obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
        (by rw [hal, hlamp]) hev
      have hvs : vs = as := by
        apply List.ext_getElem?
        intro j
        cases hj : as[j]? with
        | none =>
          have : as.length ≤ j := List.getElem?_eq_none_iff.mp hj
          exact List.getElem?_eq_none_iff.mpr (by omega)
        | some b =>
          obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.mp hj
          have hjv : j < vs.length := by omega
          have h1 := hargs j b vs[j] hj (by simp [hjv])
          have he := hfixA j b hj _ h1
          simp [hjv, he]
      subst hvs
      have hfixL : ∀ f ∈ vs, SimIota.Fixed σ C f := by
        intro f hfm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
        exact hfixA j _ (by simp [hj])
      have hv1 := srcEval_betaN vs (by rw [hal]; exact hlam) hfixL va hv
      -- the substitutions of the data and the function-typed parameters
      let Φ := funPhi ps Ts vs
      let θ := dataSubst ps Ts vs
      let ρ' : Env := bindParams [] ps ws
      have hdnd : (dom Φ).Nodup := dom_funPhi_nodup hnd
      have hρj : ∀ (j : Nat) q w, ps[j]? = some q → ws[j]? = some w → ρ'.find? q = some w :=
        fun j q w hq hw => lk_bind_mem ps ws [] hnd j q w hq hw
      have hsr : SubstRel σ C θ ρ' := by
        intro q b hq
        obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst (sfind_dataSubst_mem hq)
        obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j none b ws[j] h2 h3 (by simp [hjw])
        exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
      have hΦ : FRel σ C P Φ ρ' := by
        intro q t b hm
        obtain ⟨j, h1, h2, h3⟩ := mem_funPhi hm
        obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j (some t) b ws[j] h2 h3 (by simp [hjw])
        exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
      have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f →
          sfind (phiSubst Φ ++ θ) q = some f := by
        intro j q f hq hfj
        obtain ⟨hjp, -⟩ := List.getElem?_eq_some_iff.mp hq
        have hjT : j < Ts.length := by rw [← hpsl]; exact hjp
        cases ht : Ts[j] with
        | none =>
          have ht' : Ts[j]? = some none := by simp [hjT, ht]
          rw [sfind_phi_data (not_dom_funPhi hnd hq ht')]
          exact sfind_dataSubst hnd j hq ht' hfj
        | some t =>
          have ht' : Ts[j]? = some (some t) := by simp [hjT, ht]
          exact sfind_phi_fun hdnd (funPhi_of j hq ht' hfj)
      have hsubE : substF (phiSubst Φ ++ θ) 0 E = E :=
        (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
      have hv' : SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (betaN E (ps.map .fvar))) va := by
        rw [substF_betaN E ps vs (by rw [hpsl, hal]) (by rw [hpsl]; exact hlam) hθp, hsubE]
        exact hv1
      have hsz' : SzOK ⟨none, [p], [], [], []⟩ θ (Total.vsz a) := by
        refine ⟨fun y hy => ?_, fun y hy => by cases hy⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨a, sfind_dataSubst hnd i hpi hTi ha, Nat.le_refl _⟩
      have hH : CallSem σ C P g us Ts
          (fun as => ∃ b, as[i]? = some b ∧ Total.vsz b < Total.vsz a) := by
        intro as2 ws2 va2 hal2 hwl2 hrel2 ⟨b, hb2, hs2⟩ hev2
        exact ih as2 ws2 va2 hal2 hwl2 hrel2 ⟨b, hb2, by omega⟩ hev2
      obtain ⟨n, w, hrun, hvr⟩ := hbody vs hal θ ρ' (Total.vsz a) va
        (fun _ hq => by cases hq) (fun _ _ hq => by cases hq) hsr hsz' hH hΦ
        (Or.inl (hfr ws)) hv'
      exact ⟨n + 2, w, constApp_of_body hpc hd hb hpos (by rw [hwl, hlen]) hrun, hvr⟩
  intro as ws va hal hwl hrel _ hev
  have hidx : i < as.length := by
    have := (List.getElem?_eq_some_iff.mp hTi).1; omega
  exact key (Total.vsz as[i] + 1) as ws va hal hwl hrel ⟨as[i], by simp [hidx], by omega⟩ hev

/-! ## Declarations unfolded by δ -/

/-- **A declaration with function-typed parameters, unfolded by δ** (no recursion): the case `app`
of `vconv_sim` with the arguments split as in `callSem_rec`. -/
theorem callSem_delta {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {eg : Expr} {Ts : List (Option FTy)} {H : Nat → Prop}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hu : σ.unfold? g = some (ci, eg)) (hlen : Ts.length = dg.params.size)
    (hpos : 0 < dg.params.size)
    (hlam : Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hnd : (declParams dg).Nodup)
    (hocc : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hfr : ∀ ws, Fresh (bindParams [] (declParams dg) ws) body) (hH : H 0)
    (hbody : ∀ as : List Expr, as.length = Ts.length →
      FSem σ C P H (funPhi (declParams dg) Ts as) [] ⟨none, [], [], [], []⟩
        (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body) :
    CallSem σ C P g us Ts (fun _ => True) := by
  let ps := declParams dg
  let E := Pure.instLevels ci.levelParams us eg
  have hpsl : ps.length = Ts.length := by simp [ps, declParams, hlen]
  intro as ws va hal hwl hrel _ hev
  have hfixA : ∀ (j : Nat) b, as[j]? = some b → SimIota.Fixed σ C b := by
    intro j b hb
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have hjT : j < Ts.length := by rw [← hal]; exact hj
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j Ts[j] as[j] ws[j] (by simp [hjT]) (by simp [hj]) (by simp [hjw])
    cases ht : Ts[j] with
    | none =>
      rw [ht] at hok
      cases hok.1 with | mk _ hfx _ => exact hfx
    | some t =>
      rw [ht] at hok
      exact KVal.fixed hok.1
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu as (by rw [hal]; exact hlam) va hev
  have hvs : vs = as := by
    apply List.ext_getElem?
    intro j
    cases hj : as[j]? with
    | none =>
      have : as.length ≤ j := List.getElem?_eq_none_iff.mp hj
      exact List.getElem?_eq_none_iff.mpr (by omega)
    | some b =>
      obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.mp hj
      have hjv : j < vs.length := by omega
      have h1 := hargs j b vs[j] hj (by simp [hjv])
      have he := hfixA j b hj _ h1
      simp [hjv, he]
  subst hvs
  let Φ := funPhi ps Ts vs
  let θ := dataSubst ps Ts vs
  let ρ' : Env := bindParams [] ps ws
  have hdnd : (dom Φ).Nodup := dom_funPhi_nodup hnd
  have hρj : ∀ (j : Nat) q w, ps[j]? = some q → ws[j]? = some w → ρ'.find? q = some w :=
    fun j q w hq hw => lk_bind_mem ps ws [] hnd j q w hq hw
  have hsr : SubstRel σ C θ ρ' := by
    intro q b hq
    obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst (sfind_dataSubst_mem hq)
    obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j none b ws[j] h2 h3 (by simp [hjw])
    exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
  have hΦ : FRel σ C P Φ ρ' := by
    intro q t b hm
    obtain ⟨j, h1, h2, h3⟩ := mem_funPhi hm
    obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j (some t) b ws[j] h2 h3 (by simp [hjw])
    exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
  have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f →
      sfind (phiSubst Φ ++ θ) q = some f := by
    intro j q f hq hfj
    obtain ⟨hjp, -⟩ := List.getElem?_eq_some_iff.mp hq
    have hjT : j < Ts.length := by rw [← hpsl]; exact hjp
    cases ht : Ts[j] with
    | none =>
      have ht' : Ts[j]? = some none := by simp [hjT, ht]
      rw [sfind_phi_data (not_dom_funPhi hnd hq ht')]
      exact sfind_dataSubst hnd j hq ht' hfj
    | some t =>
      have ht' : Ts[j]? = some (some t) := by simp [hjT, ht]
      exact sfind_phi_fun hdnd (funPhi_of j hq ht' hfj)
  have hsubE : substF (phiSubst Φ ++ θ) 0 E = E :=
    (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
  have hv' : SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (betaN E (ps.map .fvar))) va := by
    rw [substF_betaN E ps vs (by rw [hpsl, hal]) (by rw [hpsl]; exact hlam) hθp, hsubE]
    exact hv
  obtain ⟨n, w, hrun, hvr⟩ := hbody vs hal θ ρ' 0 va (fun _ hq => by cases hq)
    (fun _ _ hq => by cases hq) hsr (show SzOK ⟨none, [], [], [], []⟩ θ 0 from
      ⟨fun _ hy => (by cases hy), fun _ hy => (by cases hy)⟩) hH hΦ
    (hfr ws) hv'
  exact ⟨n + 2, w, constApp_of_body hpc hd hb hpos (by rw [hwl, hlen]) hrun, hvr⟩

end LcnfProof.Init.FunRec
