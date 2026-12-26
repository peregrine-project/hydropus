import LcnfProof.Init.CloData

/-!
# Closures returned

A declaration may return a closure or a constructor value with closure fields (an instance
`instHAdd ◾ inst := fun f x y := …; HAdd.mk ◾ ◾ ◾ f`, `Function.comp` partially applied). `FSemT`
is `FSem` (`Init/FunParam.lean`) with the result related at a run-time type `t` by `LRel`, its
kernel value a term of the kind of `t` (`KVal`); `CallSemT` is the semantics of a callee whose
result is related at `t`.

* `fsemT_ret`: `return x` of a variable of `Φ`;
* `fsemT_let`, `fsemT_letF`: `let` of data and at a run-time type (`VSem`, `VSemF`);
* `fsemT_fun`: a closure created by `fun`;
* `vsemF_call`: a call of a callee with `CallSemT`, its result bound at `t` (with `fsem_letF`);
* `callSemT_delta`: `CallSemT` of a declaration unfolded by δ from `FSemT` of its body.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.CloRet

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar
open LcnfProof.Init.FunParam LcnfProof.Init.FunRec LcnfProof.Init.CloData

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **Code returning a value at the run-time type `t`.** Every value of the kernel term `e` under
`phiSubst Φ ++ θ` is a term of the kind of `t` related at `t` to a run of `c`. -/
def FSemT (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (t : FTy) (e : Expr)
    (c : Code .pure) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (v : Expr), NatEnv N ρ → Total.TyEnv R.ty ρ →
    SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ → Fresh ρ c →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v →
      ∃ n w, evalCode P n ρ c = .ok w ∧ KVal σ C t v ∧ LRel σ C P t v w

/-- **The semantics of a callee returning a value at `t`**, on arguments of the kinds `Ts`. -/
def CallSemT (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (g : Name) (us : List Level)
    (Ts : List (Option FTy)) (t : FTy) : Prop :=
  ∀ (as : List Expr) (ws : List Val) (va : Expr), as.length = Ts.length → ws.length = Ts.length →
    (∀ (i : Nat) t a w, Ts[i]? = some t → as[i]? = some a → ws[i]? = some w → ArgOK σ C P t a w) →
    SrcEval σ C (mkAppN (.const g us) as.toArray) va →
    ∃ n w, constApp P n g ws = .ok w ∧ KVal σ C t va ∧ LRel σ C P t va w

/-! ## Code -/

/-- **`return x`** of a variable of `Φ` at `t`. -/
theorem fsemT_ret {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {x : FVarId} {t : FTy} {ex : Expr} (hnd : (dom Φ).Nodup) (hm : (x, t, ex) ∈ Φ) :
    FSemT σ C P H Φ N R t (.fvar x) (.return x) := by
  intro θ ρ B v _ _ _ _ _ hΦ _ hev
  obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ x t ex hm
  rw [substF_fvar_some (sfind_phi_fun hnd hm)] at hev
  have hve := KVal.fixed hkv v hev
  subst hve
  exact ⟨1, fv, by simp [evalCode, hfv, Res.ofOption], hkv, hlr⟩

/-- **`let` of data** with a continuation returning at `t`. -/
theorem fsemT_let {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t : FTy} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSem σ C P H Φ N R d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : FSemT σ C P H Φ N R t e' k) : FSemT σ C P H Φ N R t e (.let d k) := by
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

/-- **`let` at a run-time type `t'`** with a continuation returning at `t`. -/
theorem fsemT_letF {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t t' : FTy} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSemF σ C P H Φ N R t' d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : ∀ va, FSemT σ C P H ((d.fvarId, t', va) :: Φ) N R t e' k) :
    FSemT σ C P H Φ N R t e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs _ v hev
  obtain ⟨n1, w1, hl, hkv, hlr⟩ := hv θ ρ B va hne hty hsr hsz hH hΦ ha
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | let_ hx hfk =>
    have hΦ' : FRel σ C P ((d.fvarId, t', va) :: Φ) ((d.fvarId, w1) :: ρ) := by
      intro f t'' l hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        exact ⟨hkv, w1, Env.find?_cons_eq, hlr⟩
      · exact hΦ.cons hx w1 f t'' l hm
    have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, t', va) :: Φ) ++ θ) 0 e') v := he'
    obtain ⟨n2, w, hrun, hvw⟩ := hk va θ ((d.fvarId, w1) :: ρ) B v (hne.cons hx w1)
      (hty.cons hx w1) (hsr.cons hx w1) hsz hH hΦ' (Or.inl (hfk w1)) hev'
    refine ⟨max n1 n2 + 1, w, ?_, hvw⟩
    simp only [evalCode]
    rw [evalLet_mono hl (Nat.le_max_left n1 n2)]
    exact evalCode_mono hrun (Nat.le_max_right n1 n2)

/-- **A closure created by `fun`** with a continuation returning at `t` (`fsem_fun`). -/
theorem fsemT_fun {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {t : FTy} {e e' lam : Expr}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hself : R.self = none) (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hΦl : ∀ x ∈ Φ, fvOcc x.1 lam = false)
    (hbody : VCode σ C P N R [] [] (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, FSemT σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), lamθ) :: Φ)
      N R t e' k) :
    FSemT σ C P H Φ N R t e (.fun d k hp) := by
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

/-! ## Calls returning at a run-time type -/

/-- **A call returning at `t`** `let r := g y₁ … yₖ` of a callee with `CallSemT`, on variables of
the kinds of the callee's parameters (`vsem_call` at a run-time type). -/
theorem vsemF_call {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {g : Name} {us0 us : List Level}
    {args : Array (Arg .pure)} {ys : List FVarId} {Ts : List (Option FTy)}
    {t : FTy} (hval : val = .const g us0 args rfl)
    (hargs : args.toList = ys.map Arg.fvar) (hnd : (dom Φ).Nodup) (hlen : ys.length = Ts.length)
    (hkind : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t → KindOK Φ y t)
    (hstrict : ∀ (as : List Expr) va, as.length = ys.length →
      SrcEval σ C (mkAppN (.const g us) as.toArray) va → ∀ a ∈ as, ∃ v, SrcEval σ C a v)
    (hcs : CallSemT σ C P g us Ts t) :
    VSemF σ C P H Φ N R t val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  rw [substF_mkAppN, substF_const, List.map_map] at hev
  let as := ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)
  have has : (ys.map (substF (phiSubst Φ ++ θ) 0 ∘ Expr.fvar)) = as := rfl
  rw [has] at hev
  -- each argument: its kernel value and its run-time value
  have hkey : ∀ (i : Nat) y t0, ys[i]? = some y → Ts[i]? = some t0 →
      ∃ w, ρ.find? y = some w ∧ ArgOK σ C P t0 (substF (phiSubst Φ ++ θ) 0 (.fvar y)) w := by
    intro i y t0 hy ht
    have hk := hkind i y t0 hy ht
    cases t0 with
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
    | some t1 =>
      obtain ⟨lam, hm⟩ := hk
      rw [substF_fvar_some (sfind_phi_fun hnd hm)]
      obtain ⟨hl, fv, hfv, hlr⟩ := hΦ y t1 lam hm
      exact ⟨fv, hfv, hl, hlr⟩
  have hbound : ∀ y ∈ ys, ∃ w, ρ.find? y = some w := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hti : i < Ts.length := by rw [← hlen]; exact hi
    obtain ⟨w, hw, -⟩ := hkey i ys[i] Ts[i] (by simp [hi]) (by simp [hti])
    exact ⟨w, hw⟩
  obtain ⟨ws, hwl, hwi, hmapM⟩ := argVals_fvars ys hbound
  have hrel : ∀ (i : Nat) t0 a w, Ts[i]? = some t0 → as[i]? = some a → ws[i]? = some w →
      ArgOK σ C P t0 a w := by
    intro i t0 a w ht ha hw
    simp only [as, List.getElem?_map] at ha
    cases hyi : ys[i]? with
    | none => rw [hyi] at ha; cases ha
    | some y =>
      rw [hyi] at ha; cases ha
      obtain ⟨w', hw', hok⟩ := hkey i y t0 hyi ht
      rw [hwi i y w hyi hw] at hw'; cases hw'
      exact hok
  obtain ⟨n, w, hrun, hvw⟩ := hcs as ws va (by simp [as, hlen]) (by rw [hwl, hlen]) hrel hev
  refine ⟨n + 1, w, ?_, hvw⟩
  subst hval
  rw [evalLet_const]
  simp only [argVals, hargs, hmapM]
  exact hrun

/-! ## δ -/

/-- `callSem_delta` (`Init/FunRec.lean`) for a callee returning at `t`. -/
theorem callSemT_delta {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {eg : Expr} {Ts : List (Option FTy)} {t : FTy} {H : Nat → Prop}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hu : σ.unfold? g = some (ci, eg)) (hlen : Ts.length = dg.params.size)
    (hpos : 0 < dg.params.size)
    (hlam : Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hnd : (declParams dg).Nodup)
    (hocc : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hfr : ∀ ws, Fresh (bindParams [] (declParams dg) ws) body) (hH : H 0)
    (hbody : ∀ as : List Expr, as.length = Ts.length →
      FSemT σ C P H (funPhi (declParams dg) Ts as) [] ⟨none, [], [], [], []⟩ t
        (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body) :
    CallSemT σ C P g us Ts t := by
  let ps := declParams dg
  let E := Pure.instLevels ci.levelParams us eg
  have hpsl : ps.length = Ts.length := by simp [ps, declParams, hlen]
  intro as ws va hal hwl hrel hev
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
    | some t1 =>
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
    intro q t1 b hm
    obtain ⟨j, h1, h2, h3⟩ := mem_funPhi hm
    obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j (some t1) b ws[j] h2 h3 (by simp [hjw])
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
    | some t1 =>
      have ht' : Ts[j]? = some (some t1) := by simp [hjT, ht]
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

/-- **A parameterless declaration** (`instAddNat`) returning at `t`: `CallSemT` of its call on no
arguments, from `FSemT` of its body against the δ-unfolding of the constant. -/
theorem callSemT_const0 {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {eg : Expr} {t : FTy} {H : Nat → Prop}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hp0 : dg.params.isEmpty = true) (hu : σ.unfold? g = some (ci, eg)) (hfr : Fresh [] body)
    (hH : H 0)
    (hbody : FSemT σ C P H [] [] ⟨none, [], [], [], []⟩ t (Pure.instLevels ci.levelParams us eg)
      body) :
    CallSemT σ C P g us [] t := by
  intro as ws va hal hwl _ hev
  match as, ws, hal, hwl with
  | [], [], _, _ =>
    obtain ⟨vs, hl, -, hv⟩ := DeltaInv.srcEval_unfold_spine_inv hu [] va (by simp) hev
    match vs, hl with
    | [], _ =>
      rw [DeltaInv.betaN_nil'] at hv
      have hv' : SrcEval σ C (substF (phiSubst [] ++ []) 0 (Pure.instLevels ci.levelParams us eg))
          va := by
        rw [show phiSubst ([] : List (FVarId × FTy × Expr)) ++ [] = [] from rfl, substF_nil]
        exact hv
      obtain ⟨n, w, hrun, hkv, hlr⟩ := hbody [] [] 0 va (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by simp [sfind] at h)
        (show SzOK ⟨none, [], [], [], []⟩ [] 0 from ⟨fun _ hy => (by cases hy), fun _ hy => (by cases hy)⟩)
        hH (fun _ _ _ h => by cases h) hfr hv'
      refine ⟨n + 1, w, ?_, hkv, hlr⟩
      simp only [constApp, hpc, hd, hb, hp0, if_true]
      rw [evalCode_mono hrun (Nat.le_succ n)]
      cases n with
      | zero => simp [evalCode] at hrun
      | succ n => rfl

end LcnfProof.Init.CloRet
