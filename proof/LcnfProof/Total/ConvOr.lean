import Front.Lcnf.ConvMajor

/-!
# δ of a definition whose second argument is an alternative of its `casesOn`

`isSorted (x :: y :: rest) = andb (leb x y) (isSorted (y :: rest))`: LCNF inlines `andb`
into a `cases` on `leb x y` whose alternative for `true` computes `isSorted (y :: rest)`, while the
kernel calls `andb` and, by call by value, evaluates both arguments first. A value of the call is
then a value of the `casesOn` that `andb` unfolds to, with the first argument at its major premise
and the second at the alternatives that return it (`conv_delta_or`): call by value evaluates the
second argument to a value `b'` in the call, and the alternative returning it evaluates to `b'`.
`srcEval_cases_enum` replaces, in a saturated `casesOn` of an inductive whose constructors have no
fields, the major premise and the alternatives by terms with their values (and the arguments
before the major premise by any terms).
-/

open Lean EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **A saturated `casesOn` of an inductive without fields, with its major premise and its
alternatives replaced by terms with their values.** -/
theorem srcEval_cases_enum {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as as' : List Expr} {v : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hlen' : as'.length = as.length) (hnat : iv.name ≠ ``Nat)
    (hnf : ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      cv.numFields = 0)
    (hm : ∀ m m' w, as[casesMajor iv]? = some m → as'[casesMajor iv]? = some m' →
      SrcEval σ C m w → SrcEval σ C m' w)
    (halt : ∀ (i : Nat) a a' w, casesMajor iv < i → as[i]? = some a → as'[i]? = some a' →
      SrcEval σ C a w → SrcEval σ C a' w)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    SrcEval σ C (mkAppN (.const c us) as'.toArray) v := by
  have hpos : 0 < as.length := by rw [hlen, casesArity]; omega
  have hmaj : casesMajor iv < as.length := by rw [hlen, casesArity]; omega
  have hlen2 : as'.length = casesArity iv := by rw [hlen', hlen]
  have hmaj' : casesMajor iv < as'.length := by rw [hlen']; exact hmaj
  have hm2 : as'[casesMajor iv]? = some as'[casesMajor iv] := List.getElem?_eq_getElem hmaj'
  have hsh : ShortSpine σ (mkAppN (.const c us) as.toArray) :=
    ⟨c, us, casesArity iv, SrcDefeq.getAppFn_mkAppN_const c us as,
      by simp [specialArity, hdef, hcs], by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩
  have halt' : ∀ (i : Nat) a w, casesMajor iv < i → as[i]? = some a → SrcEval σ C a w →
      ∃ a', as'[i]? = some a' ∧ SrcEval σ C a' w := by
    intro i a w hi ha hw
    have hil : i < as'.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.mp ha).1
    exact ⟨as'[i], List.getElem?_eq_getElem hil,
      halt i a _ w hi ha (List.getElem?_eq_getElem hil) hw⟩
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
  | casesIota hcs' _ hm0 hmv hcv halt0 hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    obtain ⟨K, Kus, cv, ps, hK, hind, hidx, hpl, hfl, hmvE⟩ := hcv
    have hfs : _ = 0 := (hnf K cv hK hind) ▸ hfl
    rw [List.length_eq_zero_iff] at hfs
    subst hfs
    obtain ⟨a', ha', hv'⟩ := halt' _ _ _ (by omega) halt0 (by exact hv)
    exact .casesIota hcs hlen2 hm2 (hm _ _ _ hm0 hm2 hmv)
      ⟨K, Kus, cv, ps, hK, hind, hidx, hpl, hfl, hmvE⟩ ha' (by exact hv')
  | casesLitZero hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    exact absurd hn hnat
  | casesLitSucc hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    exact absurd hn hnat
  | casesProof hcs' _ hm0 hmv hat hl hz hct hcn hcv0 hst hps hpi halt0 hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    obtain ⟨a', ha', hv'⟩ := halt' _ _ _ (by omega) halt0 hv
    exact .casesProof hcs hlen2 hm2 (hm _ _ _ hm0 hm2 hmv) hat hl hz hct hcn hcv0 hst hps hpi ha' hv'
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

/-- The term is the variable `y`. -/
def isFVarOf (y : FVarId) : Expr → Bool
  | .fvar z => z == y
  | _ => false

theorem isFVarOf_iff {y : FVarId} {a : Expr} : isFVarOf y a = true ↔ a = .fvar y := by
  cases a <;> simp [isFVarOf]

/-- The arguments of the `casesOn` of `conv_delta_or`: `A` at the major premise, `B` at the
alternatives that are the variable `y`. -/
def orArgs (iv : InductiveVal) (as : List Expr) (A B : Expr) (y : FVarId) : List Expr :=
  (List.range as.length).zipWith (fun i a =>
    if i = casesMajor iv then A
    else if casesMajor iv < i ∧ isFVarOf y a = true then B else a) as

theorem orArgs_length (iv : InductiveVal) (as : List Expr) (A B : Expr) (y : FVarId) :
    (orArgs iv as A B y).length = as.length := by
  simp [orArgs]

theorem orArgs_getElem? (iv : InductiveVal) (as : List Expr) (A B : Expr) (y : FVarId) (i : Nat) :
    (orArgs iv as A B y)[i]? = as[i]?.map (fun a =>
      if i = casesMajor iv then A else if casesMajor iv < i ∧ isFVarOf y a = true then B else a) := by
  unfold orArgs
  rw [List.getElem?_zipWith]
  by_cases hi : i < as.length
  · simp [hi, List.getElem?_range]
  · simp [List.getElem?_eq_none (by omega : as.length ≤ i)]

theorem resSubst_cons {θ : List (FVarId × Expr)} (h : ResSubst σ C θ) {x : FVarId} {a : Expr}
    (ha : SimIota.Res σ C a) : ResSubst σ C ((x, a) :: θ) := by
  intro q b hq
  by_cases hqx : q = x
  · subst hqx; rw [sfind_cons_self] at hq; cases hq; exact ha
  · rw [sfind_cons_ne θ a hqx] at hq; exact h q b hq

/-- **δ of a definition at two arguments that are not fixed, the first the major premise of the
`casesOn` it unfolds to, the second an alternative of it.** The other arguments are fixed; the
unfolding at fresh variables `x`, `y` in their places has the values of (`hU`) a saturated
`casesOn` of an inductive without fields, with `x` exactly at its major premise and with
alternatives that are `y` or mention neither variable. Under every substitution of results, a
value of the call is a value of the `casesOn` with the first argument at its major premise and the
second in place of `y` (`orArgs`). -/
theorem conv_delta_or {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    {es : List Expr} {j k : Nat} {A B : Expr} {x y : FVarId} {c : Name} {us' : List Level}
    {as' : List Expr} {dv : DefinitionVal} {iv : InductiveVal}
    (hu : σ.unfold? g = some (ci, eg))
    (hl : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hj : es[j]? = some A) (hk : es[k]? = some B) (hjk : j ≠ k) (hxy : x ≠ y)
    (hfix : ∀ i a, es[i]? = some a → i ≠ j → i ≠ k → FixedArg σ C a)
    (hxe : ∀ a ∈ es, fvOcc x a = false ∧ fvOcc y a = false)
    (hU : ∀ θ, ResSubst σ C θ → ∀ v,
      SrcEval σ C (substF θ 0 (betaN (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar x)).set k (.fvar y)))) v →
      SrcEval σ C (substF θ 0 (mkAppN (.const c us') as'.toArray)) v)
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hlen : as'.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hnf : ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      cv.numFields = 0)
    (hmaj : as'[casesMajor iv]? = some (.fvar x))
    (halts : ∀ i a, casesMajor iv < i → as'[i]? = some a →
      a = .fvar y ∨ (fvOcc x a = false ∧ fvOcc y a = false)) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      SrcEval σ C (substF θ 0 (mkAppN (.const c us') (orArgs iv as' A B y).toArray)) v := by
  intro θ hθ v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu (es.map (substF θ 0)) (by simpa using hl) v h
  have hjl : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  have hkl : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  have hjv : j < vs.length := by rw [← hvl, List.length_map]; exact hjl
  have hkv : k < vs.length := by rw [← hvl, List.length_map]; exact hkl
  have hvj : SrcEval σ C (substF θ 0 A) vs[j] :=
    hargs j _ _ (by rw [List.getElem?_map, hj]; rfl) (List.getElem?_eq_getElem hjv)
  have hvk : SrcEval σ C (substF θ 0 B) vs[k] :=
    hargs k _ _ (by rw [List.getElem?_map, hk]; rfl) (List.getElem?_eq_getElem hkv)
  have hrj := SimIota.res_of_eval hvj
  have hrk := SimIota.res_of_eval hvk
  -- the other arguments evaluate to themselves
  have hvs : vs = ((es.map (substF θ 0)).set j vs[j]).set k vs[k] := by
    apply List.ext_getElem?
    intro i
    by_cases hik : i = k
    · subst hik
      rw [List.getElem?_set_self (by simp; exact hkl), List.getElem?_eq_getElem hkv]
    · rw [List.getElem?_set_ne (Ne.symm hik)]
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
          have := hfix i a hai hij hik θ hθ vs[i] hev
          rw [List.getElem?_eq_getElem hil, this, List.getElem?_map, hai]; rfl
  -- the unfolding at the values is the unfolding at the variables under the extended substitution
  let θ' : List (FVarId × Expr) := (x, vs[j]) :: (y, vs[k]) :: θ
  have hθ' : ResSubst σ C θ' := resSubst_cons (resSubst_cons hθ hrk) hrj
  have hsx : sfind θ' x = some vs[j] := sfind_cons_self _ x _
  have hsy : sfind θ' y = some vs[k] := by
    rw [sfind_cons_ne _ _ (Ne.symm hxy)]; exact sfind_cons_self _ y _
  have hfresh : ∀ a, fvOcc x a = false → fvOcc y a = false → substF θ' 0 a = substF θ 0 a := by
    intro a hx hy
    rw [substF_cons_fresh _ _ hx, substF_cons_fresh _ _ hy]
  have hkey : betaN (Pure.instLevels ci.levelParams us eg) vs =
      substF θ' 0 (betaN (Pure.instLevels ci.levelParams us eg)
        ((es.set j (.fvar x)).set k (.fvar y))) := by
    have hmap : es.map (substF θ' 0) = es.map (substF θ 0) :=
      List.map_congr_left fun a ha => hfresh a (hxe a ha).1 (hxe a ha).2
    rw [substF_betaN_gen _ _ _ (by simp only [List.length_set]; exact hl), substF_closed hcl,
      List.map_set, List.map_set, substF_fvar_some hsx, substF_fvar_some hsy, hmap]
    exact congrArg _ hvs
  rw [hkey] at hv
  have hc := hU θ' hθ' v hv
  rw [substF_mkAppN, substF_const] at hc ⊢
  refine srcEval_cases_enum hdef hcs (by simpa using hlen) (by simp [orArgs_length]) hnat hnf
    ?_ ?_ hc
  · intro m m' w hm hm' hw
    rw [List.getElem?_map, hmaj] at hm
    cases hm
    rw [substF_fvar_some hsx] at hw
    rw [List.getElem?_map, orArgs_getElem?, hmaj] at hm'
    simp only [Option.map_some, if_true, Option.some.injEq] at hm'
    subst hm'
    cases hrj with
    | mk _ hfx _ => rw [hfx w hw]; exact hvj
  · intro i a a' w hi ha ha' hw
    rw [List.getElem?_map] at ha ha'
    rw [orArgs_getElem?] at ha'
    cases hai : as'[i]? with
    | none => rw [hai] at ha; cases ha
    | some a0 =>
      rw [hai] at ha ha'
      simp only [Option.map_some, Option.some.injEq] at ha ha'
      subst ha ha'
      have hne : i ≠ casesMajor iv := by omega
      rcases halts i a0 hi hai with rfl | ⟨hx, hy⟩
      · simp only [hne, if_false, hi, true_and, isFVarOf, beq_self_eq_true, if_true]
        rw [substF_fvar_some hsy] at hw
        cases hrk with
        | mk _ hfx _ => rw [hfx w hw]; exact hvk
      · have hny : ¬ (casesMajor iv < i ∧ isFVarOf y a0 = true) := by
          rintro ⟨-, h⟩; rw [isFVarOf_iff] at h; subst h; simp [fvOcc] at hy
        simp only [hne, if_false, hny]
        rw [← hfresh a0 hx hy]; exact hw

end LcnfProof.Keq
