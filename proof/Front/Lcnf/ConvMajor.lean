import LcnfProof.Keq.SimConv

/-!
# δ of a matcher on a discriminant that is not fixed

`conv_delta` unfolds a definition applied to fixed arguments (variables, λs, atoms). A `match` on
the result of a call (`match ltb x y with …`) applies the matcher to a call, which is not fixed.
Call-by-value evaluates the call first in both terms when the unfolding uses the discriminant
only as the major premise of its `casesOn`: `srcEval_cases_major` replaces the major premise of a
saturated `casesOn` by a term with the same values, and `conv_delta_major` is the conversion.
-/

open Lean EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **The major premise of a saturated `casesOn` replaced by a term with the same values.** -/
theorem srcEval_cases_major {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as : List Expr} {v m' : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm' : ∀ m w, as[casesMajor iv]? = some m → SrcEval σ C m w → SrcEval σ C m' w)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    SrcEval σ C (mkAppN (.const c us) (as.set (casesMajor iv) m').toArray) v := by
  have hpos : 0 < as.length := by rw [hlen, casesArity]; omega
  have hmaj : casesMajor iv < as.length := by rw [hlen, casesArity]; omega
  have hlen' : (as.set (casesMajor iv) m').length = casesArity iv := by rw [List.length_set, hlen]
  have hm2 : (as.set (casesMajor iv) m')[casesMajor iv]? = some m' :=
    List.getElem?_set_self hmaj
  have hsh : ShortSpine σ (mkAppN (.const c us) as.toArray) :=
    ⟨c, us, casesArity iv, SrcDefeq.getAppFn_mkAppN_const c us as,
      by simp [specialArity, hdef, hcs], by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩
  generalize hE : mkAppN (.const c us) as.toArray = E at h hsh
  cases h with
  | beta hs => exact absurd hsh hs
  | appCong hs => exact absurd hsh hs
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | constAtom =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | deltaRec _ _ hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he
  | ctor hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' _ hm hmv hcv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    refine .casesIota hcs hlen' hm2 (hm' _ _ hm hmv) hcv ?_ hv
    rw [List.getElem?_set_ne (by omega)]; exact halt
  | casesLitZero hcs' hn _ hm hmv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    refine .casesLitZero hcs hn hlen' hm2 (hm' _ _ hm hmv) ?_ hv
    rw [List.getElem?_set_ne (by omega)]; exact halt
  | casesLitSucc hcs' hn _ hm hmv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    refine .casesLitSucc hcs hn hlen' hm2 (hm' _ _ hm hmv) ?_ hv
    rw [List.getElem?_set_ne (by omega)]; exact halt
  | casesProof hcs' _ hm hmv hat hl hz hct hcn hcv0 hst hps hpi halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    refine .casesProof hcs hlen' hm2 (hm' _ _ hm hmv) hat hl hz hct hcn hcv0 hst hps hpi ?_ hv
    rw [List.getElem?_set_ne (by omega)]; exact halt
  | quotMk hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

theorem sfind_cons_self (θ : List (FVarId × Expr)) (x : FVarId) (t : Expr) :
    sfind ((x, t) :: θ) x = some t := by
  simp [sfind]

theorem sfind_cons_ne (θ : List (FVarId × Expr)) {x q : FVarId} (t : Expr) (h : q ≠ x) :
    sfind ((x, t) :: θ) q = sfind θ q := by
  have : (x == q) = false := by
    cases hb : x == q
    · rfl
    · exact absurd (beq_iff_eq.mp hb).symm h
  simp [sfind, this]

/-- Substituting a variable that does not occur. -/
theorem substF_cons_fresh (θ : List (FVarId × Expr)) {x : FVarId} (t : Expr) {a : Expr}
    (h : fvOcc x a = false) : substF ((x, t) :: θ) 0 a = substF θ 0 a :=
  substF_ext a 0 fun q hq => sfind_cons_ne θ t (fun hqx => by rw [hqx, h] at hq; cases hq)

/-- **δ of a definition whose unfolding uses one argument only as the major premise of a
`casesOn`**: the other arguments fixed, the unfolding at a fresh variable `x` in place of that
argument a saturated `casesOn` with `x` exactly at its major premise; the term has the values of
the `casesOn` with the argument as its major premise, under every substitution of results. -/
theorem conv_delta_major {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    {es : List Expr} {j : Nat} {ej : Expr} {x : FVarId} {c : Name} {us' : List Level}
    {as' : List Expr} {dv : DefinitionVal} {iv : InductiveVal}
    (hu : σ.unfold? g = some (ci, eg))
    (hl : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hj : es[j]? = some ej)
    (hfix : ∀ i a, es[i]? = some a → i ≠ j → FixedArg σ C a)
    (hxe : ∀ a ∈ es, fvOcc x a = false)
    (hb : betaN (Pure.instLevels ci.levelParams us eg) (es.set j (.fvar x)) =
      mkAppN (.const c us') as'.toArray)
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hlen : as'.length = casesArity iv)
    (hmaj : as'[casesMajor iv]? = some (.fvar x))
    (hocc : ∀ i a, as'[i]? = some a → i ≠ casesMajor iv → fvOcc x a = false) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      SrcEval σ C (substF θ 0 (mkAppN (.const c us') (as'.set (casesMajor iv) ej).toArray)) v := by
  intro θ hθ v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu (es.map (substF θ 0)) (by simpa using hl) v h
  have hjl : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := by rw [← hvl, List.length_map]; exact hjl
  -- the value of the argument
  have hvj : SrcEval σ C (substF θ 0 ej) vs[j] :=
    hargs j _ _ (by rw [List.getElem?_map, hj]; rfl) (List.getElem?_eq_getElem hjv)
  -- the other arguments evaluate to themselves
  have hvs : vs = (es.map (substF θ 0)).set j vs[j] := by
    apply List.ext_getElem?
    intro i
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self (by simp; exact hjl), List.getElem?_eq_getElem hjv]
    · rw [List.getElem?_set_ne (Ne.symm hij)]
      cases hai : es[i]? with
      | none =>
        have : vs[i]? = none := by
          rw [List.getElem?_eq_none_iff] at hai ⊢; rw [← hvl, List.length_map]; exact hai
        rw [this, List.getElem?_map, hai]; rfl
      | some a =>
        have hil : i < vs.length := by
          rw [← hvl, List.length_map]; exact (List.getElem?_eq_some_iff.mp hai).1
        have hev := hargs i _ vs[i] (by rw [List.getElem?_map, hai]; rfl)
          (List.getElem?_eq_getElem hil)
        have := hfix i a hai hij θ hθ vs[i] hev
        rw [List.getElem?_eq_getElem hil, this, List.getElem?_map, hai]; rfl
  -- the unfolding at `t` in place of the argument
  have hkey : ∀ t, betaN (Pure.instLevels ci.levelParams us eg) ((es.map (substF θ 0)).set j t) =
      mkAppN (.const c us') ((as'.map (substF θ 0)).set (casesMajor iv) t).toArray := by
    intro t
    have h1 := congrArg (substF ((x, t) :: θ) 0) hb
    rw [substF_betaN_gen _ _ _ (by rw [List.length_set]; exact hl), substF_closed hcl,
      substF_mkAppN, substF_const, List.map_set, substF_fvar_some (sfind_cons_self θ x t)] at h1
    have hes : es.map (substF ((x, t) :: θ) 0) = es.map (substF θ 0) :=
      List.map_congr_left fun a ha => substF_cons_fresh θ t (hxe a ha)
    have has : as'.map (substF ((x, t) :: θ) 0) = (as'.map (substF θ 0)).set (casesMajor iv) t := by
      apply List.ext_getElem?
      intro i
      by_cases him : i = casesMajor iv
      · subst him
        have hml : casesMajor iv < as'.length := (List.getElem?_eq_some_iff.mp hmaj).1
        rw [List.getElem?_set_self (by simp; exact hml), List.getElem?_map, hmaj]
        simp only [Option.map_some]
        rw [substF_fvar_some (sfind_cons_self θ x t)]
      · rw [List.getElem?_set_ne (Ne.symm him), List.getElem?_map, List.getElem?_map]
        cases hai : as'[i]? with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.some.injEq]
          exact substF_cons_fresh θ t (hocc i a hai him)
    rw [hes, has] at h1
    exact h1
  rw [hvs, hkey] at hv
  have hlen' : ((as'.map (substF θ 0)).set (casesMajor iv) vs[j]).length = casesArity iv := by
    simp [hlen]
  have hres := SimIota.res_of_eval hvj
  have hc := srcEval_cases_major (m' := substF θ 0 ej) hdef hcs hlen' (fun m w hm hw => by
      have hml : casesMajor iv < (as'.map (substF θ 0)).length := by
        simp only [List.length_map]; rw [hlen, casesArity]; omega
      rw [List.getElem?_set_self hml] at hm
      cases hm
      cases hres with
      | mk _ hfx _ => rw [hfx w hw]; exact hvj) hv
  rw [List.set_set] at hc
  rw [substF_mkAppN, substF_const, List.map_set]
  exact hc

/-- **δ of a definition at an argument that its unfolding does not use**: the other
arguments fixed, the β-reduct of the unfolding at a fresh variable `x` in place of that argument
has no occurrence of `x`; the term has the values of that β-reduct, under every substitution of
results. Call by value evaluates the argument and discards its value; `toLCNF` drops such an
argument when it inlines the definition. -/
theorem conv_delta_unused {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    {es : List Expr} {j : Nat} {ej : Expr} {x : FVarId}
    (hu : σ.unfold? g = some (ci, eg))
    (hl : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hj : es[j]? = some ej)
    (hfix : ∀ i a, es[i]? = some a → i ≠ j → FixedArg σ C a)
    (hxe : ∀ a ∈ es, fvOcc x a = false)
    (hx : fvOcc x (betaN (Pure.instLevels ci.levelParams us eg) (es.set j (.fvar x))) = false) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      SrcEval σ C
        (substF θ 0 (betaN (Pure.instLevels ci.levelParams us eg) (es.set j (.fvar x)))) v := by
  intro θ hθ v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu (es.map (substF θ 0)) (by simpa using hl) v h
  have hjl : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := by rw [← hvl, List.length_map]; exact hjl
  -- the other arguments evaluate to themselves
  have hvs : vs = (es.map (substF θ 0)).set j vs[j] := by
    apply List.ext_getElem?
    intro i
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self (by simp; exact hjl), List.getElem?_eq_getElem hjv]
    · rw [List.getElem?_set_ne (Ne.symm hij)]
      cases hai : es[i]? with
      | none =>
        have : vs[i]? = none := by
          rw [List.getElem?_eq_none_iff] at hai ⊢; rw [← hvl, List.length_map]; exact hai
        rw [this, List.getElem?_map, hai]; rfl
      | some a =>
        have hil : i < vs.length := by
          rw [← hvl, List.length_map]; exact (List.getElem?_eq_some_iff.mp hai).1
        have hev := hargs i _ vs[i] (by rw [List.getElem?_map, hai]; rfl)
          (List.getElem?_eq_getElem hil)
        have := hfix i a hai hij θ hθ vs[i] hev
        rw [List.getElem?_eq_getElem hil, this, List.getElem?_map, hai]; rfl
  -- the β-reduct does not depend on the argument at `j`
  have hkey : ∀ t, betaN (Pure.instLevels ci.levelParams us eg) ((es.map (substF θ 0)).set j t) =
      substF θ 0 (betaN (Pure.instLevels ci.levelParams us eg) (es.set j (.fvar x))) := by
    intro t
    have h1 := substF_betaN_gen ((x, t) :: θ) (Pure.instLevels ci.levelParams us eg)
      (es.set j (.fvar x)) (by rw [List.length_set]; exact hl)
    rw [substF_closed hcl, List.map_set, substF_fvar_some (sfind_cons_self θ x t),
      substF_cons_fresh θ t hx] at h1
    have hes : es.map (substF ((x, t) :: θ) 0) = es.map (substF θ 0) :=
      List.map_congr_left fun a ha => substF_cons_fresh θ t (hxe a ha)
    rw [hes] at h1
    exact h1.symm
  rw [hvs, hkey] at hv
  exact hv

end LcnfProof.Keq
