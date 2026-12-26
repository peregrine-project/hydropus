import LcnfProof.Init.FunSplit
import LcnfProof.Init.FunAppN

/-!
# Closures stored in data

An instance such as `instHAdd ◾ inst` is a constructor value whose field is a closure
(`HAdd.mk ◾ ◾ ◾ f`); its use projects the closure (`let g := h.HAdd.0`) and applies it. The run-time
type `FTy.ctor c fs` (`Init/CloRel.lean`) relates a kernel constructor spine `c ps as` to an LCNF
constructor value `c (◾ … ◾ ++ ws)` when the fields are related type by type (`LRelF`). A variable
bound to such a value is a function-typed variable of `Φ` in the sense of `FSem`
(`Init/FunParam.lean`): its kernel term is a result (`KVal`).

* `fsem_letF`: a `let` whose value is related at a run-time type `t` (`VSemF`), the continuation
  related with the variable in `Φ` at `t`, for every kernel value;
* `vsemF_proj`: the projection of a field of function or constructor type out of a variable of
  constructor type; `vsem_projData`: the projection of a data field;
* `vsemF_ctor`: the creation of a constructor value whose fields are variables of `Φ` or data
  variables (the fundamental lemma of `LRel` at `ctor` for creation);
* `lrel_proj` and `lrel_ctor_res`: the projection and the kernel side of `LRel` at `ctor`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.CloData

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar
open LcnfProof.Init.FunParam

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Fields -/

theorem LRelF.length {P : Prog} : ∀ {fs : List FTy} {as : List Expr} {ws : List Val},
    LRelF σ C P fs as ws → as.length = fs.length ∧ ws.length = fs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    obtain ⟨-, -, -, h⟩ := h
    obtain ⟨h1, h2⟩ := LRelF.length h
    exact ⟨by simp [h1], by simp [h2]⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem LRelF.get {P : Prog} : ∀ {fs : List FTy} {as : List Expr} {ws : List Val},
    LRelF σ C P fs as ws → ∀ {i : Nat} {t : FTy}, fs[i]? = some t →
      ∃ a w, as[i]? = some a ∧ ws[i]? = some w ∧ SimIota.Res σ C a ∧ LamOK t a ∧ LRel σ C P t a w
  | [], _, _, _, _, _, ht => by simp at ht
  | _ :: _, a :: _, w :: _, h, 0, _, ht => by
    simp at ht; subst ht
    exact ⟨a, w, rfl, rfl, h.1, h.2.1, h.2.2.1⟩
  | _ :: _, _ :: _, _ :: _, h, i + 1, _, ht => by
    simpa using LRelF.get h.2.2.2 (by simpa using ht)
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => h.elim

theorem LRelF.res {P : Prog} : ∀ {fs : List FTy} {as : List Expr} {ws : List Val},
    LRelF σ C P fs as ws → ∀ a ∈ as, SimIota.Res σ C a
  | [], [], [], _, _, ha => by cases ha
  | _ :: _, _ :: _, _ :: _, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact LRelF.res h.2.2.2 a ha
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => h.elim

theorem KVal.lamOK {t : FTy} {e : Expr} (h : KVal σ C t e) : LamOK t e := by
  cases t with
  | ctor => trivial
  | data => trivial
  | arr => exact h

theorem KVal.of_lamOK {t : FTy} {e : Expr} (hr : SimIota.Res σ C e) (hl : LamOK t e)
    (ht : ∀ x, t ≠ .data x) : KVal σ C t e := by
  cases t with
  | ctor => exact hr
  | data x => exact absurd rfl (ht x)
  | arr => exact hl

theorem fixed_of_res {e : Expr} (h : SimIota.Res σ C e) : SimIota.Fixed σ C e := by
  cases h with | mk _ hfx _ => exact hfx

/-- The kernel side of `LRel` at a constructor type is a result. -/
theorem lrel_ctor_res {P : Prog} {c : Name} {fs : List FTy} {e : Expr} {w : Val}
    (h : LRel σ C P (.ctor c fs) e w) : SimIota.Res σ C e := by
  obtain ⟨cv, us, ps, as, ws, hc, -, -, -, -, hpl, hal, hpr, rfl, -, hf⟩ := h
  have hres : ∀ a ∈ ps ++ as, SimIota.Res σ C a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpr a ha
    · exact LRelF.res hf a ha
  have hlen : (ps ++ as).length = cv.numParams + cv.numFields := by simp [hpl, hal]
  refine .mk (.ctor hc hlen) (SimIota.fixed_ctor hc hlen fun a ha => fixed_of_res (hres a ha)) ?_
  intro c' us' cv' as' _ he a ha
  obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj he
  exact hres a ha

/-- **Projection.** A projection of a kernel value related at `ctor c fs` evaluates to the field,
which is related at its type to the field of the LCNF value. -/
theorem lrel_proj {P : Prog} {c S : Name} {fs : List FTy} {i : Nat} {t : FTy} {e a : Expr}
    {w : Val} (h : LRel σ C P (.ctor c fs) e w) (ht : fs[i]? = some t) (hS : σ.propInd S = false)
    (hev : SrcEval σ C (.proj S i e) a) :
    SimIota.Res σ C a ∧ LamOK t a ∧ ∃ np nf args u, w = .ctor c args ∧ P.ctor? c = some (np, nf) ∧
      args[np + i]? = some u ∧ LRel σ C P t a u := by
  have hres := lrel_ctor_res h
  obtain ⟨cv, us, ps, as, ws, hc, hp, hPc, -, -, hpl, hal, hpr, rfl, rfl, hf⟩ := h
  obtain ⟨b, u, hb, hu, hbr, hbk, hbu⟩ := LRelF.get hf ht
  obtain ⟨m, fs', hm, hcv, hfi⟩ := srcEval_proj_inv hS hev
  have hme := fixed_of_res hres m hm
  subst hme
  obtain ⟨c', us', cv', ps', hc', hind, hidx, hpl', hfl', he⟩ := hcv
  obtain ⟨rfl, -, hargs⟩ := SimIota.mkAppN_inj he
  rw [hc] at hc'; cases hc'
  have hfs : fs' = as := by
    have h1 := congrArg (List.drop cv.numParams) hargs
    rw [List.drop_left' hpl, List.drop_left' hpl'] at h1
    exact h1.symm
  subst hfs
  rw [hb] at hfi; cases hfi
  refine ⟨hbr, hbk, cv.numParams, cv.numFields, _, u, rfl, hPc, ?_, hbu⟩
  rw [List.getElem?_append_right (by simp)]
  simpa using hu


/-! ## A `let` bound at a run-time type -/

/-- The value of a `let` computes the value of the kernel term `a`, related at the run-time type
`t` (as `VSem` at data). -/
def VSemF (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (t : FTy) (val : LetValue .pure)
    (a : Expr) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (va : Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 a) va →
      ∃ n w, evalLet P n ρ val = .ok w ∧ KVal σ C t va ∧ LRel σ C P t va w

/-- **`let` at a run-time type.** The value computes the strict subterm `a` of the kernel term at
`t`; the continuation is related with the variable in `Φ` at `t`, bound to the kernel value of `a`,
for every such value. -/
theorem fsem_letF {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t : FTy} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSemF σ C P H Φ N R t d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : ∀ va, FSem σ C P H ((d.fvarId, t, va) :: Φ) N R e' k) :
    FSem σ C P H Φ N R e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs _ v hev
  obtain ⟨n1, w1, hl, hkv, hlr⟩ := hv θ ρ B va hne hty hsr hsz hH hΦ ha
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | let_ hx hfk =>
    have hΦ' : FRel σ C P ((d.fvarId, t, va) :: Φ) ((d.fvarId, w1) :: ρ) := by
      intro f t' l hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        exact ⟨hkv, w1, Env.find?_cons_eq, hlr⟩
      · exact hΦ.cons hx w1 f t' l hm
    have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, t, va) :: Φ) ++ θ) 0 e') v := he'
    obtain ⟨n2, w, hrun, hvw⟩ := hk va θ ((d.fvarId, w1) :: ρ) B v (hne.cons hx w1)
      (hty.cons hx w1) (hsr.cons hx w1) hsz hH hΦ' (Or.inl (hfk w1)) hev'
    refine ⟨max n1 n2 + 1, w, ?_, hvw⟩
    simp only [evalCode]
    rw [evalLet_mono hl (Nat.le_max_left n1 n2)]
    exact evalCode_mono hrun (Nat.le_max_right n1 n2)

/-- **The projection of a field of function or constructor type** `let g := x.i` out of a
variable `x` of `Φ` at a constructor type. -/
theorem vsemF_proj {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {val : LetValue .pure} {S S' : Name} {i : Nat} {x : FVarId} {c : Name}
    {fs : List FTy} {ex : Expr} {t : FTy} (hval : val = .proj S' i x)
    (hnd : (dom Φ).Nodup) (hm : (x, .ctor c fs, ex) ∈ Φ) (ht : fs[i]? = some t)
    (hS : σ.propInd S = false) (htd : ∀ x, t ≠ .data x) :
    VSemF σ C P H Φ N R t val (.proj S i (.fvar x)) := by
  intro θ ρ B va _ _ _ _ _ hΦ hev
  obtain ⟨-, fv, hfv, hlr⟩ := hΦ x _ ex hm
  have hx : substF (phiSubst Φ ++ θ) 0 (.fvar x) = ex := substF_fvar_some (sfind_phi_fun hnd hm)
  change SrcEval σ C (.proj S i (substF (phiSubst Φ ++ θ) 0 (.fvar x))) va at hev
  rw [hx] at hev
  obtain ⟨hres, hlam, np, nf, args, u, rfl, hPc, hu, hlu⟩ := lrel_proj hlr ht hS hev
  refine ⟨1, u, ?_, KVal.of_lamOK hres hlam htd, hlu⟩
  subst hval
  simp [evalLet, hfv, hPc, hu, Res.ofOption]

/-- **The projection of a data field** `let y := x.i` out of a variable of `Φ` at a constructor
type: a `let` of data (`fsem_let`). -/
theorem vsem_projData {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {S S' : Name} {i : Nat} {x : FVarId}
    {c : Name} {fs : List FTy} {ex : Expr} (hval : val = .proj S' i x)
    (hnd : (dom Φ).Nodup) (hm : (x, .ctor c fs, ex) ∈ Φ) (ht : fs[i]? = some (.data none))
    (hS : σ.propInd S = false) :
    VSem σ C P H Φ N R val (.proj S i (.fvar x)) := by
  intro θ ρ B va _ _ _ _ _ hΦ hev
  obtain ⟨-, fv, hfv, hlr⟩ := hΦ x _ ex hm
  have hx : substF (phiSubst Φ ++ θ) 0 (.fvar x) = ex := substF_fvar_some (sfind_phi_fun hnd hm)
  change SrcEval σ C (.proj S i (substF (phiSubst Φ ++ θ) 0 (.fvar x))) va at hev
  rw [hx] at hev
  obtain ⟨-, -, np, nf, args, u, rfl, hPc, hu, hlu⟩ := lrel_proj hlr ht hS hev
  refine ⟨1, u, ?_, hlu⟩
  subst hval
  simp [evalLet, hfv, hPc, hu, Res.ofOption]

/-! ## Creation -/

/-- Fields related index by index, with lists of the same length, are related. -/
theorem LRelF.of_get {P : Prog} : ∀ {fs : List FTy} {as : List Expr} {ws : List Val},
    as.length = fs.length → ws.length = fs.length →
    (∀ (i : Nat) t a w, fs[i]? = some t → as[i]? = some a → ws[i]? = some w →
      SimIota.Res σ C a ∧ LamOK t a ∧ LRel σ C P t a w) → LRelF σ C P fs as ws
  | [], [], [], _, _, _ => trivial
  | t :: fs, a :: as, w :: ws, h1, h2, h => by
    obtain ⟨hr, hk, hl⟩ := h 0 t a w rfl rfl rfl
    exact ⟨hr, hk, hl, LRelF.of_get (by simpa using h1) (by simpa using h2)
      (fun i t' a' w' ht ha hw => h (i + 1) t' a' w' (by simpa using ht) (by simpa using ha)
        (by simpa using hw))⟩
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

theorem argVals_erased_append {ρ : Env} (ys : List FVarId) {ws : List Val}
    (hm : (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws) :
    ∀ pe : List Expr, (pe.map (fun _ => (Arg.erased : Arg .pure)) ++ ys.map Arg.fvar).mapM (argVal ρ) =
      .ok (List.replicate pe.length Val.erased ++ ws)
  | [] => by simpa using hm
  | _ :: pe => by
    simp only [List.map_cons, List.cons_append, List.mapM_cons, argVal,
      argVals_erased_append ys hm pe, List.length_cons, List.replicate_succ]
    rfl

/-- The type of the fields of a constructor value created from variables of the kinds `Ts`. -/
def fieldTys (Ts : List (Option FTy)) : List FTy := Ts.map fun t => t.getD (.data none)

/-- **Creation of a constructor value** `let x := c ◾ … ◾ y₁ … yₖ` whose fields are variables of
`Φ` (at their types) or data variables: the value is related at `ctor c (fieldTys Ts)` to the
kernel value of the constructor spine (the fundamental lemma of `LRel` at `ctor`, creation). -/
theorem vsemF_ctor {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {c : Name} {us0 us : List Level}
    {args : Array (Arg .pure)} {cv : ConstructorVal} {pe : List Expr} {ys : List FVarId}
    {Ts : List (Option FTy)} (hval : val = .const c us0 args)
    (hargs : args.toList = pe.map (fun _ => Arg.erased) ++ ys.map Arg.fvar)
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hp : σ.propInd cv.induct = false)
    (hPc : P.ctor? c = some (cv.numParams, cv.numFields)) (h0 : c ≠ ``Nat.zero)
    (h1 : c ≠ ``Nat.succ) (hpl : pe.length = cv.numParams) (hyl : ys.length = cv.numFields)
    (hTl : Ts.length = ys.length) (hnd : (dom Φ).Nodup)
    (hkind : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t → KindOK Φ y t) :
    VSemF σ C P H Φ N R (.ctor c (fieldTys Ts)) val
      (mkAppN (.const c us) (pe ++ ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  rw [substF_mkAppN, substF_const] at hev
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  have hLl : (List.map (substF (phiSubst Φ ++ θ) 0) (pe ++ List.map Expr.fvar ys)).length =
      cv.numParams + cv.numFields := by simp [hpl, hyl]
  rcases SimIota.eval_spine_inv hev har hLl.le with he | ⟨cv', vs, hc', hlen, hl, hargs', rfl⟩ |
    ⟨iv, hiv, -⟩ | ⟨qv, hqv, -⟩ | ⟨rv, hrv, -⟩
  · obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; omega
  rotate_left
  · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
    rw [hc] at hd; cases hd
  · rw [hc] at hqv; cases hqv
  · rw [hc] at hrv; cases hrv
  rw [hc] at hc'; cases hc'
  -- each field variable: its kernel term, a result, and its run-time value, related
  have hkey : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t →
      ∃ b w, substF (phiSubst Φ ++ θ) 0 (.fvar y) = b ∧ ρ.find? y = some w ∧
        SimIota.Res σ C b ∧ LamOK (t.getD (.data none)) b ∧
          LRel σ C P (t.getD (.data none)) b w := by
    intro i y t hy ht
    have hk := hkind i y t hy ht
    cases t with
    | none =>
      have hk : y ∉ dom Φ := hk
      cases hb : sfind θ y with
      | none =>
        exfalso
        have hi : pe.length + i < vs.length := by
          have := (List.getElem?_eq_some_iff.mp hy).1; have h2 := hl; simp at h2; omega
        have hL : (List.map (substF (phiSubst Φ ++ θ) 0) (pe ++ List.map Expr.fvar ys))[pe.length + i]? =
            some (.fvar y) := by
          rw [List.getElem?_map, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
            List.getElem?_map, hy]
          simp only [Option.map_some]
          rw [substF_fvar_none (by rw [sfind_phi_data hk]; exact hb)]
        exact srcEval_fvar_inv (hargs' _ _ _ hL (List.getElem?_eq_getElem hi))
      | some b =>
        obtain ⟨hr, w, hw, hv⟩ := hsr y b hb
        exact ⟨b, w, substF_fvar_some (by rw [sfind_phi_data hk]; exact hb), hw, hr, trivial, hv⟩
    | some t =>
      obtain ⟨lam, hm⟩ := hk
      obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ y t lam hm
      exact ⟨lam, fv, substF_fvar_some (sfind_phi_fun hnd hm), hfv, hkv.res, KVal.lamOK hkv, hlr⟩
  have hbound : ∀ y ∈ ys, ∃ w, ρ.find? y = some w := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hti : i < Ts.length := by rw [hTl]; exact hi
    obtain ⟨b, w, -, hw, -⟩ := hkey i ys[i] Ts[i] (by simp [hi]) (by simp [hti])
    exact ⟨w, hw⟩
  obtain ⟨ws, hwl, hwi, hmapM⟩ := argVals_fvars ys hbound
  have hvl : vs.length = cv.numParams + cv.numFields := by have h2 := hl; simp at h2; omega
  have hvres : ∀ a ∈ vs, SimIota.Res σ C a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < (List.map (substF (phiSubst Φ ++ θ) 0) (pe ++ List.map Expr.fvar ys)).length := by
      rw [hl]; exact hi
    exact SimIota.res_of_eval (hargs' i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi))
  refine ⟨1, .ctor c (List.replicate cv.numParams .erased ++ ws), ?_, SimIota.res_of_eval hev, ?_⟩
  · subst hval
    have hA : argVals ρ args = .ok (List.replicate cv.numParams .erased ++ ws) := by
      unfold argVals; rw [hargs, argVals_erased_append ys hmapM pe, hpl]
    simp only [evalLet]
    rw [hA]
    simp [bind, Res.bind, hPc, mkCtor, h0, h1, hwl, hyl]
  refine ⟨cv, us, vs.take cv.numParams, vs.drop cv.numParams, ws, hc, hp, hPc, h0, h1,
    by simp [hvl], by simp [hvl], fun a ha => hvres a (List.mem_of_mem_take ha),
    by rw [List.take_append_drop], rfl, ?_⟩
  apply LRelF.of_get (by simp [fieldTys, hvl, hTl, hyl]) (by simp [fieldTys, hwl, hTl])
  intro j t a w ht ha hw
  simp only [fieldTys, List.getElem?_map] at ht
  cases hTj : Ts[j]? with
  | none => rw [hTj] at ht; cases ht
  | some t0 =>
    rw [hTj] at ht; simp only [Option.map_some, Option.some.injEq] at ht; subst ht
    have hjT := (List.getElem?_eq_some_iff.mp hTj).1
    have hjy : j < ys.length := by rw [← hTl]; exact hjT
    obtain ⟨b, w', hsub, hw', hres, hlo, hlr⟩ := hkey j ys[j] t0 (by simp [hjy]) hTj
    have hL : (List.map (substF (phiSubst Φ ++ θ) 0) (pe ++ List.map Expr.fvar ys))[pe.length + j]? =
        some b := by
      rw [List.getElem?_map, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hjy]
      simp only [Option.map_some]
      rw [hsub]
    rw [List.getElem?_drop, ← hpl] at ha
    have hab := fixed_of_res hres a (hargs' _ _ _ hL ha)
    subst hab
    rw [hwi j ys[j] w (by simp [hjy]) hw] at hw'
    cases hw'
    exact ⟨hres, hlo, hlr⟩


/-! ## Nested strict subterms -/

theorem substF_app (θ : List (FVarId × Expr)) (k : Nat) (F b : Expr) :
    substF θ k (.app F b) = .app (substF θ k F) (substF θ k b) := rfl

theorem substF_proj (θ : List (FVarId × Expr)) (k : Nat) (S : Name) (i : Nat) (a : Expr) :
    substF θ k (.proj S i a) = .proj S i (substF θ k a) := rfl

theorem substF_cons_notin {x : FVarId} {b : Expr} (hb : fvOcc x b = false) (va : Expr)
    (θ0 : List (FVarId × Expr)) : substF ((x, va) :: θ0) 0 b = substF θ0 0 b :=
  substF_ext b 0 fun q hq => by
    rw [sfind_cons']
    have : x ≠ q := by intro h; subst h; rw [hb] at hq; cases hq
    rw [if_neg this]

/-- **The function part of an application** whose head is no constant: the application evaluates
through a value of `F`. -/
theorem split_app_fn {x : FVarId} {F b : Expr} (hb : fvOcc x b = false)
    (hh : ∀ (θ0 : List (FVarId × Expr)) c us,
      (Expr.app (substF θ0 0 F) (substF θ0 0 b)).getAppFn ≠ .const c us) :
    Split σ C x F (.app F b) (.app (.fvar x) b) := by
  intro θ0 v h
  rw [substF_app] at h
  obtain ⟨g, hF, hg, -⟩ := FunAppN.srcEval_app_split (hh θ0) h
  refine ⟨g, hF, ?_⟩
  rw [substF_app, substF_cons_notin hb,
    substF_fvar_some (show sfind ((x, g) :: θ0) x = some g by simp [sfind])]
  exact hg

/-- **The structure of a projection in function position**: `(a.i) b` evaluates through a value of
`a`. -/
theorem split_app_proj {x : FVarId} {S : Name} {i : Nat} {a b : Expr} (hS : σ.propInd S = false)
    (hb : fvOcc x b = false) :
    Split σ C x a (.app (.proj S i a) b) (.app (.proj S i (.fvar x)) b) := by
  intro θ0 v h
  rw [substF_app, substF_proj] at h
  have hx : ∀ va, substF ((x, va) :: θ0) 0 (.app (.proj S i (.fvar x)) b) =
      .app (.proj S i va) (substF θ0 0 b) := by
    intro va
    rw [substF_app, substF_proj, substF_cons_notin hb,
      substF_fvar_some (show sfind ((x, va) :: θ0) x = some va by simp [sfind])]
  generalize hE : Expr.app (.proj S i (substF θ0 0 a)) (substF θ0 0 b) = E at h
  cases h with
  | beta hns hG ha hbd =>
    cases hE
    obtain ⟨m, fs, hm, hcv, hfi⟩ := srcEval_proj_inv hS hG
    refine ⟨m, hm, ?_⟩
    rw [hx]
    refine .beta ?_ (.proj (SrcSelf.srcEval_self hm) hcv hfi) ha hbd
    rintro ⟨c, us, ar, hfn, -, -⟩
    simp [Expr.getAppFn] at hfn
  | appCong hns hG hnb ha =>
    cases hE
    obtain ⟨m, fs, hm, hcv, hfi⟩ := srcEval_proj_inv hS hG
    refine ⟨m, hm, ?_⟩
    rw [hx]
    refine .appCong ?_ (.proj (SrcSelf.srcEval_self hm) hcv hfi) hnb ha
    rintro ⟨c, us, ar, hfn, -, -⟩
    simp [Expr.getAppFn] at hfn
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by simp [Expr.getAppFn] at h))

/-- **An argument of a saturated constructor spine as a strict subterm.** -/
theorem split_ctor_arg {c : Name} {us : List Level} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) {es : List Expr} {i : Nat} {a : Expr}
    {x : FVarId} (hlen : es.length = cv.numParams + cv.numFields) (ha : es[i]? = some a)
    (hx : ∀ b ∈ es, fvOcc x b = false) :
    Split σ C x a (mkAppN (.const c us) es.toArray)
      (mkAppN (.const c us) (es.set i (.fvar x)).toArray) := by
  intro θ0 v h
  rw [substF_mkAppN, substF_const] at h
  have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  rcases SimIota.eval_spine_inv h har (by simp [hlen]) with he | ⟨cv', vs, hc', hl1, hvl, hargs, rfl⟩ |
    ⟨iv, hiv, -⟩ | ⟨qv, hqv, -⟩ | ⟨rv, hrv, -⟩
  · obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; simp [hlen] at hlt
  rotate_left
  · obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hiv
    rw [hc] at hd; cases hd
  · rw [hc] at hqv; cases hqv
  · rw [hc] at hrv; cases hrv
  rw [hc] at hc'; cases hc'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have hiv : i < vs.length := by rw [← hvl, List.length_map]; exact hi
  have hai := hargs i (substF θ0 0 es[i]) vs[i] (by simp [hi]) (by simp [hiv])
  refine ⟨vs[i], hai, ?_⟩
  rw [substF_mkAppN, substF_const]
  have hmap : (es.set i (.fvar x)).map (substF ((x, vs[i]) :: θ0) 0) =
      (es.map (substF θ0 0)).set i vs[i] := by
    rw [List.map_set]
    congr 1
    · apply List.map_congr_left
      intro b hb
      exact substF_cons_notin (hx b hb) vs[i] θ0
    · exact substF_fvar_some (by simp [sfind])
  rw [hmap]
  exact .ctor hc (by simp [hlen]) (by rw [List.length_set, hvl])
    (FunSplit.args_set hargs (by simp [hiv]) (SrcSelf.srcEval_self hai))

/-- **A strict subterm of the function part of an application** whose head is no constant (under
every substitution, before and after the split): `F b` evaluates through a value of `F`, hence
through a value of the subterm of `F`. Iterated, this splits `(inst.0) a b` at `inst`. -/
theorem split_app_congr {x : FVarId} {a F F' b : Expr} (hs : Split σ C x a F F')
    (hb : fvOcc x b = false)
    (hh : ∀ (θ0 : List (FVarId × Expr)) c us,
      (Expr.app (substF θ0 0 F) (substF θ0 0 b)).getAppFn ≠ .const c us)
    (hh' : ∀ (θ0 : List (FVarId × Expr)) c us,
      (Expr.app (substF θ0 0 F') (substF θ0 0 b)).getAppFn ≠ .const c us) :
    Split σ C x a (.app F b) (.app F' b) := by
  intro θ0 v h
  rw [substF_app] at h
  have hx : ∀ va, substF ((x, va) :: θ0) 0 (.app F' b) =
      .app (substF ((x, va) :: θ0) 0 F') (substF θ0 0 b) := by
    intro va
    rw [substF_app, substF_cons_notin hb]
  have hns' : ∀ va, ¬ ShortSpine σ (.app (substF ((x, va) :: θ0) 0 F') (substF θ0 0 b)) := by
    rintro va ⟨c, us, ar, hfn, -, -⟩
    have := hh' ((x, va) :: θ0) c us
    rw [substF_cons_notin hb] at this
    exact this hfn
  generalize hE : Expr.app (substF θ0 0 F) (substF θ0 0 b) = E at h
  cases h with
  | beta hns hG ha hbd =>
    cases hE
    obtain ⟨va, hva, hF'⟩ := hs θ0 _ hG
    refine ⟨va, hva, ?_⟩
    rw [hx]
    exact .beta (hns' va) hF' ha hbd
  | appCong hns hG hnb ha =>
    cases hE
    obtain ⟨va, hva, hF'⟩ := hs θ0 _ hG
    refine ⟨va, hva, ?_⟩
    rw [hx]
    exact .appCong (hns' va) hF' hnb ha
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (hh θ0))

/-! ## Application at typed data arguments -/

theorem LRel.vrel_data {P : Prog} {r : Option Total.RTy} {e : Expr} {w : Val}
    (h : LRel σ C P (.data r) e w) : VRel σ e w := by
  cases r with
  | none => exact h
  | some _ => exact h.1

/-- The arguments of an application, data variables of the run-time type `τ` (`R.ty`). -/
theorem argRelT {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {ρ : Env}
    {Γ : List (FVarId × Total.RTy)} {τ : Total.RTy} (hsr : SubstRel σ C θ ρ)
    (hty : Total.TyEnv Γ ρ) : ∀ (ys : List FVarId), (∀ y ∈ ys, y ∉ dom Φ) →
      (∀ y ∈ ys, (y, τ) ∈ Γ) → (∀ y ∈ ys, ∃ b, sfind θ y = some b) →
      ∃ ws, (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws ∧
        LRelL σ C P (ys.map fun _ => FTy.data (some τ))
          (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)) ws
  | [], _, _, _ => ⟨[], rfl, .nil⟩
  | y :: ys, hd, ht, hb => by
    obtain ⟨b, hyb⟩ := hb y List.mem_cons_self
    obtain ⟨hr, w, hw, hv⟩ := hsr y b hyb
    obtain ⟨w', hw', hwt⟩ := hty y τ (ht y List.mem_cons_self)
    rw [hw] at hw'; cases hw'
    obtain ⟨ws, hm, hl⟩ := argRelT hsr hty ys (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      (fun z hz => ht z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    have hs : substF (phiSubst Φ ++ θ) 0 (.fvar y) = b :=
      substF_fvar_some (by rw [sfind_phi_data (hd y List.mem_cons_self)]; exact hyb)
    refine ⟨w :: ws, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, argVal, hw, Res.ofOption, hm]
      rfl
    · simp only [List.map_cons]
      rw [hs]
      exact .cons hr (show LRel σ C P (.data (some τ)) b w from ⟨hv, hwt⟩) hl

/-- **The application of a function-typed variable to data variables of a run-time type**
`let r := f y₁ … yₖ` with `f` at `τ ⇒ … ⇒ τ ⇒ r` (an instance's `+` at `nat ⇒ nat ⇒ nat`) and the
arguments of type `τ` in `R.ty` (`vsem_appVar` at typed arguments). -/
theorem vsem_appVarT {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f : FVarId} {ys : List FVarId} {lam : Expr}
    {τ : Total.RTy} {r : Option Total.RTy}
    (hval : val = .fvar f (ys.map Arg.fvar).toArray) (hnd : (dom Φ).Nodup)
    (hm : (f, FTy.arrs (ys.map fun _ => FTy.data (some τ)) (.data r), lam) ∈ Φ)
    (hy : ∀ y ∈ ys, y ∉ dom Φ) (hyt : ∀ y ∈ ys, (y, τ) ∈ R.ty) :
    VSem σ C P H Φ N R val (mkAppN (.fvar f) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ hty hsr _ _ hΦ hev
  obtain ⟨hkv, fv, hfv, hlr⟩ := hΦ f _ lam hm
  obtain ⟨n0, T0, b0, bi0, hlam⟩ := KVal.isLam_arrs hkv
  have hf : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lam := substF_fvar_some (sfind_phi_fun hnd hm)
  rw [substF_mkAppN, hf, mkAppN_eq_foldl, List.map_map] at hev
  subst hlam
  obtain ⟨hsp, hargs⟩ := FunAppN.spineEval_of_eval (fun g h => srcEval_lam_inv h)
    (fun c us h => by cases h) _ va hev
  have hb : ∀ y ∈ ys, ∃ b, sfind θ y = some b := by
    intro y hyy
    obtain ⟨a', ha'⟩ := hargs _ (List.mem_map.mpr ⟨y, hyy, rfl⟩)
    change SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (.fvar y)) a' at ha'
    cases hs : sfind θ y with
    | some b => exact ⟨b, rfl⟩
    | none =>
      rw [substF_fvar_none (by rw [sfind_phi_data (hy y hyy)]; exact hs)] at ha'
      exact (srcEval_fvar_inv ha').elim
  obtain ⟨ws, hmw, hl⟩ := argRelT (P := P) (Φ := Φ) hsr hty ys hy hyt hb
  obtain ⟨n, w, hap, hvr⟩ := LRel.appN hlr hl hsp
  refine ⟨n + 1, w, ?_, LRel.vrel_data hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

/-! ## Splits under the substitution of `Φ` -/

/-- `Split` for the substitutions that bind the variables of `Φ` to their kernel terms (the only
ones `FSem` uses): `(f a)` with `f` a variable of `Φ` evaluates through a value of `a`, which does
not hold for every substitution (a substitution may bind `f` to a constant spine). -/
def SplitP (σ : EvalEnv) (C : Expr → Expr → Prop) (Φ : List (FVarId × FTy × Expr)) (x : FVarId)
    (a e e' : Expr) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (v : Expr), SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v →
    ∃ va, SrcEval σ C (substF (phiSubst Φ ++ θ) 0 a) va ∧
      SrcEval σ C (substF ((x, va) :: (phiSubst Φ ++ θ)) 0 e') v

theorem SplitP.of_split {Φ : List (FVarId × FTy × Expr)} {x : FVarId} {a e e' : Expr}
    (h : Split σ C x a e e') : SplitP σ C Φ x a e e' :=
  fun _ v hv => h _ v hv

/-- **`let`** with a split under the substitution of `Φ` (`fsem_let`). -/
theorem fsem_letP {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSem σ C P H Φ N R d.value a) (hs : SplitP σ C Φ d.fvarId a e e')
    (hk : FSem σ C P H Φ N R e' k) : FSem σ C P H Φ N R e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs θ v hev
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

/-- **The argument of a function-typed variable** `f (… a …)`: under the substitution of `Φ`, `f`
is a λ, and `f b` evaluates by β through a value of `b` (`Function.comp`'s body `f (g x)`). -/
theorem splitP_app_arg {Φ : List (FVarId × FTy × Expr)} {x f : FVarId} {t : FTy} {lam b : Expr}
    (hnd : (dom Φ).Nodup) (hm : (f, t, lam) ∈ Φ) (hlam : IsLam lam) (hxf : x ≠ f) :
    SplitP σ C Φ x b (.app (.fvar f) b) (.app (.fvar f) (.fvar x)) := by
  intro θ v h
  have hf : ∀ θ' : List (FVarId × Expr), sfind (phiSubst Φ ++ θ') f = some lam :=
    fun θ' => sfind_phi_fun hnd hm
  obtain ⟨n, T, body, bi, rfl⟩ := hlam
  rw [substF_app, substF_fvar_some (hf θ)] at h
  obtain ⟨va, hva, hb⟩ := srcEval_app_lam_inv h
  refine ⟨va, hva, ?_⟩
  have hfx : sfind ((x, va) :: (phiSubst Φ ++ θ)) f = some (.lam n T body bi) := by
    rw [sfind_cons', if_neg hxf]; exact hf θ
  rw [substF_app, substF_fvar_some hfx, substF_fvar_some (show sfind ((x, va) :: (phiSubst Φ ++ θ)) x = some va by simp [sfind])]
  refine .beta ?_ (.atom trivial) (SrcSelf.srcEval_self hva) hb
  rintro ⟨c, us, ar, hfn, -, -⟩
  simp [Expr.getAppFn] at hfn

/-- **A `let` at the argument of a function-typed variable** `h (… b …)` (`Function.comp`'s body
`f (g x)`): the value computes `b`, and the continuation the application of `h` to the variable. -/
theorem fsem_let_appArg {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {hv : FVarId} {a r : FTy} {lam b : Expr} {d : LetDecl .pure}
    {k : Code .pure} (hnd : (dom Φ).Nodup) (hm : (hv, .arr a r, lam) ∈ Φ) (hxh : d.fvarId ≠ hv)
    (hval : VSem σ C P H Φ N R d.value b)
    (hk : FSem σ C P H Φ N R (.app (.fvar hv) (.fvar d.fvarId)) k) :
    FSem σ C P H Φ N R (.app (.fvar hv) b) (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  have hl : IsLam lam := (hΦ hv _ lam hm).1.1
  exact fsem_letP hval (splitP_app_arg hnd hm hl hxh) hk θ ρ B v hne hty hsr hsz hH hΦ hfr hev

end LcnfProof.Init.CloData
