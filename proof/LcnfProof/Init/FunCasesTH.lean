import LcnfProof.Init.FunH

/-!
# `cases` under `FRelH`, concluding `FSemTH`

`fchkH` (`Init/FunChkH.lean`) checks code under `FRelH` (`Init/FunH.lean`) and concludes `FSemTH`.
Its `cases` case needs `fsem_casesRT` (`Init/FunCasesT.lean`) with `FRelH` in place of `FRel` and
`FSemTH` in place of `FSemT`: `fsem_casesRTH`. The alternatives may use variables of `Φ` (the
parameters of a local function, or the function-typed parameters of a recursive callee checked
at its call site); the discriminant is a data variable. `⊥` against a kernel term without a value
satisfies `FSemTH` at every type (`fsemTH_noVal`). `casesRT_soundH` is the soundness of the check
`casesRT` (`Init/FunChkRT.lean`, the guards of `fchkR`'s `cases`, the alternatives agreeing on
the synthesised type) under `FRelH`, given the soundness of the check of the alternatives.

Counterpart: CertiRocq's `Ecase_correct` (`LambdaANF/closure_conversion_correct.v:590`), the
alternatives related at the result's relation, with the environment relation of
`cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:64`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunCasesTH

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.CloData LcnfProof.Init.CloCap LcnfProof.Init.CloRet
  LcnfProof.Init.FunChkX LcnfProof.Init.FunPap LcnfProof.Init.FunGT LcnfProof.Init.FunChkRT
  LcnfProof.Init.FunH

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem frelH_bound {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env}
    (h : FRelH σ C P Φ ρ) {x : FVarId} (hx : ρ.find? x = none) : x ∉ dom Φ := by
  intro hm
  simp only [dom, List.mem_map] at hm
  obtain ⟨⟨f, t, lam⟩, hf, rfl⟩ := hm
  obtain ⟨-, fv, hfv, -⟩ := h f t lam hf
  rw [hx] at hfv; cases hfv

theorem frelH_bindParams {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env}
    (h : FRelH σ C P Φ ρ) {ps : List FVarId} (hfresh : ∀ y ∈ ps, Env.find? ρ y = none)
    (ws : List Val) : FRelH σ C P Φ (LcnfProof.bindParams ρ ps ws) := by
  intro f t lam hf
  obtain ⟨hl, fv, hfv, hr⟩ := h f t lam hf
  have hfx : f ∉ ps := by intro hm; rw [hfresh f hm] at hfv; cases hfv
  exact ⟨hl, fv, by rw [← hfv]; exact lk_bind_notin ps ws ρ hfx, hr⟩

/-- **`⊥` at every type under `FRelH`**: a kernel term without a value (`noValHead`) is related to
every code. -/
theorem fsemTH_noVal {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {e : Expr} {c : Code .pure}
    (h : noValHead σ 4 e = true) : FSemTH σ C P H Φ N R t e c := by
  intro θ ρ B v _ _ _ _ _ _ _ hev
  exact absurd hev (noValHead_sound h _ v)

/-- **`cases` concluding `FSemTH`, with alternatives returning the discriminant** (`fsem_casesRT`
under `FRelH`, and `fsem_casesR`'s `NullaryVal` alternative at `t = data none`): every
alternative related at the type `t` the alternatives agree on, the variables of `Φ` usable in the
alternatives, or, at `data none`, the alternative of a constructor without fields returning the
discriminant (`FSemTH` asks of the value a result related by `LRel`, which at `data none` is
`VRel`, so the discriminant's value qualifies; `FSemT` asks `KVal`, a λ at `data`). -/
theorem fsem_casesRTH' {P : Prog} (hwf : CtorsWF σ) (_hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {t : FTy}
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
      FunH.FSemTH σ C P H Φ N (R.ext (.fvar x) ps) t (betaN minor (ps.map .fvar)) code ∨
        (t = .data none ∧ code = .return x ∧ ps = [] ∧ valParams σ iv.name = false ∧
          NullaryVal σ C k cv.numParams minor)) :
    FunH.FSemTH σ C P H Φ N R t (mkAppN (.const c us) as.toArray) (.cases cs) := by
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
  rcases hcode k cv minor ps code hk hind hminor haltf with hcode1 | ⟨rfl, rfl, rfl, hvp, hnull⟩
  rotate_left
  · -- the discriminant returned in the alternative of a constructor without fields
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [hfl, ← hpsl]; rfl)
    subst hfs
    have hv0 : SrcEval σ C (substF θ0 0 minor) v := hv
    have hresv := SimIota.res_of_eval hv0
    obtain ⟨us'', ps', rfl, hpl', hbox⟩ := hnull θ0 _ hv0
    obtain ⟨ws, rfl, hvl, hpar⟩ := vrel_ctor_inv' hwf hk h0 h1 (hind ▸ hprop) hvw
    have hwl : ws.length = cv.numParams := by
      rw [← VRelL.length_eq hvl]; simpa using hpl
    have herased : ∀ w' ∈ ws, w' = .erased := by
      rcases hpar with hp | hp
      · rw [hind] at hp; rw [hvp] at hp; cases hp
      · intro w' hw'
        exact hp w' (by rw [List.take_of_length_le (by omega)]; exact hw')
    have hrel : VRel σ (mkAppN (.const k us'') ps'.toArray) (.ctor k ws) := by
      rw [mkAppN_eq_foldl]
      exact .ctor hk h0 h1 (hind ▸ hprop) (vrelL_erased ps' ws (by omega) herased hbox)
        (.inr fun w' hw' => herased w' (List.mem_of_mem_take hw'))
    have hfind : ρ.find? cs.discr = some (.ctor k ws) := by rw [hdx]; exact hw
    refine ⟨2, .ctor k ws, ?_, hresv, hrel⟩
    simp only [evalCode, hfind, haltf, hpc]
    simp [hw]
    rfl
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
    have hpsΦ : ∀ y ∈ ps, y ∉ dom Φ := fun y hy => frelH_bound hΦ (hfresh k ps code haltf y hy)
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
    obtain ⟨n, w', hrun, hkv, hv'⟩ := hcode1 θ' ρ' B v
      (hne.bindParams (hfresh k ps code haltf) _)
      (by rw [RCtx.ext_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hsz' hH
      (frelH_bindParams hΦ (hfresh k ps code haltf) _) (Or.inl (hfa k ps code haltf _)) hv1
    have hfind : ρ.find? cs.discr = some (.ctor k ws) := by rw [hdx]; exact hw
    refine ⟨n + 1, w', ?_, hkv, hv'⟩
    simp only [evalCode, hfind, haltf, hpc]
    rw [evalCode_cases_bind]
    exact hrun


/-- **`cases` concluding `FSemTH`** (`fsem_casesRT` under `FRelH`): every alternative related at
the type `t` the alternatives agree on, the variables of `Φ` usable in the alternatives. -/
theorem fsem_casesRTH {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {t : FTy}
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
      FunH.FSemTH σ C P H Φ N (R.ext (.fvar x) ps) t (betaN minor (ps.map .fvar)) code) :
    FunH.FSemTH σ C P H Φ N R t (mkAppN (.const c us) as.toArray) (.cases cs) :=
  fsem_casesRTH' hwf hN hdef hcs hlen hnat hprop hsort hm hdx hx halts
    (fun k cv minor ps code h1 h2 h3 h4 => .inl (hcode k cv minor ps code h1 h2 h3 h4))

/-- **Soundness of `casesRT` under `FRelH`**, given the soundness of the check `go` of the
alternatives (`FSemTH` at the type it synthesises). -/
theorem casesRT_soundH {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {cs : Cases .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (h : casesRT σ P go Ft N R e cs = some t)
    (ih : ∀ (R' : RCtx) (e' : Expr) (k : Code .pure) (t' : FTy), go Ft N R' e' k = some t' →
      FSemTH σ C P H Φ N R' t' e' k) :
    FSemTH σ C P H Φ N R t e (.cases cs) := by
  unfold casesRT at h
  split at h
  swap; · cases h
  rename_i c0 us hh
  split at h
  swap; · cases h
  rename_i dv iv hdef hcs
  split at h
  swap; · cases h
  rename_i hg
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hg
  obtain ⟨⟨⟨⟨⟨hlen, hsort⟩, hnat⟩, hprop⟩, hn⟩, hside⟩ := hg
  split at h
  swap; · cases h
  rename_i x hm
  split at h
  swap; · cases h
  rename_i hx
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
  obtain ⟨hdx, hxF⟩ := hx
  split at h
  · rename_i t0 hj
    cases h
    have he := headOf_spec hh
    rw [he]
    refine fsem_casesRTH hwf hN hdef hcs hlen hnat hprop (Front.Lcnf.Check.sort_of hsort)
      hm hdx.symm (not_dom_of hsh hxF) ?_ ?_
    · intro k cv hk hi
      obtain ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, -, a7, -⟩ :=
        Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
      exact ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, a7⟩
    · intro k cv minor ps code hk hi hminor halt'
      have hkm := Front.Lcnf.Ex3.ctor_mem hn hk hi
      have hr := joinTy_spec hj _ (List.mem_map_of_mem hkm)
      unfold altTyRT at hr
      rw [hk] at hr
      simp only [hminor, halt'] at hr
      split at hr
      · rename_i ty
        split at hr
        · rename_i hnv
          exact fsemTH_noVal hnv
        · simp at hr
      · rcases hr with hr | hr
        · simp at hr
        · simp only [Option.map_eq_some_iff, Option.some.injEq] at hr
          obtain ⟨t1, ht1, rfl⟩ := hr
          exact ih _ _ code t1 ht1
  · cases h

/-! ## The alternative returning the discriminant -/

/-- The type of an alternative of a `cases` under `FRelH`: `data none` for the alternative of a
constructor without fields that returns the discriminant (`retB`, `nullaryB`: LCNF's form of
`| c => c`), otherwise `altTyRT`. -/
def altTyRH (σ : EvalEnv)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (x : FVarId) (e : Expr)
    (cs : Cases .pure) (iv : InductiveVal) (k : Name) : Option (Option FTy) :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    match (argsOf e)[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
    | some minor, some (ps, code) =>
      if retB code x && ps.isEmpty && cv.numFields == 0 && !valParams σ iv.name &&
          nullaryB σ k cv.numParams minor then some (some (.data none))
      else altTyRT σ go Ft N R x e cs iv k
    | _, _ => altTyRT σ go Ft N R x e cs iv k
  | _ => altTyRT σ go Ft N R x e cs iv k

/-- **The `cases` case under `FRelH` with the alternative returning the discriminant**: `casesRT`
with `altTyRH`. -/
def casesRH (σ : EvalEnv) (P : Prog)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (cs : Cases .pure) :
    Option FTy :=
  match headOf e with
  | some (c0, us) =>
    match findDecl σ.decls c0, σ.casesOn? c0 with
    | some (.defnInfo _), some iv =>
      if (argsOf e).length == casesArity iv &&
          (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
          iv.name != ``Nat && !σ.propInd iv.name &&
          Front.Lcnf.Ex3.ctorsInB σ.decls iv.name iv.ctors &&
          iv.ctors.all (Front.Lcnf.Ex9.casesSideB σ P iv (argsOf e) cs [] false) then
        match (argsOf e)[casesMajor iv]? with
        | some (.fvar x) =>
          if x == cs.discr && !inFt Ft x then
            match joinTy (iv.ctors.map (altTyRH σ go Ft N R x e cs iv)) with
            | some (some t) => some t
            | _ => none
          else none
        | _ => none
      else none
    | _, _ => none
  | none => none

/-- **Soundness of `casesRH` under `FRelH`**, given the soundness of the check `go` of the
alternatives (`fsem_casesRTH'`). -/
theorem casesRH_soundH {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {cs : Cases .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (h : casesRH σ P go Ft N R e cs = some t)
    (ih : ∀ (R' : RCtx) (e' : Expr) (k : Code .pure) (t' : FTy), go Ft N R' e' k = some t' →
      FSemTH σ C P H Φ N R' t' e' k) :
    FSemTH σ C P H Φ N R t e (.cases cs) := by
  unfold casesRH at h
  split at h
  swap; · cases h
  rename_i c0 us hh
  split at h
  swap; · cases h
  rename_i dv iv hdef hcs
  split at h
  swap; · cases h
  rename_i hg
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hg
  obtain ⟨⟨⟨⟨⟨hlen, hsort⟩, hnat⟩, hprop⟩, hn⟩, hside⟩ := hg
  split at h
  swap; · cases h
  rename_i x hm
  split at h
  swap; · cases h
  rename_i hx
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
  obtain ⟨hdx, hxF⟩ := hx
  split at h
  · rename_i t0 hj
    cases h
    have he := headOf_spec hh
    rw [he]
    refine fsem_casesRTH' hwf hN hdef hcs hlen hnat hprop (Front.Lcnf.Check.sort_of hsort)
      hm hdx.symm (not_dom_of hsh hxF) ?_ ?_
    · intro k cv hk hi
      obtain ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, -, a7, -⟩ :=
        Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
      exact ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, a7⟩
    · intro k cv minor ps code hk hi hminor halt'
      have hkm := Front.Lcnf.Ex3.ctor_mem hn hk hi
      have hr := joinTy_spec hj _ (List.mem_map_of_mem hkm)
      unfold altTyRH at hr
      rw [hk] at hr
      simp only [hminor, halt'] at hr
      split at hr
      · rename_i hd
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hd
        obtain ⟨⟨⟨⟨hret, hps⟩, hnf⟩, hvp⟩, hnull⟩ := hd
        rcases hr with hr | hr
        · cases hr
        · simp only [Option.some.injEq] at hr
          subst hr
          exact .inr ⟨rfl, retB_eq hret, hps, hvp, nullaryVal_of hk hnf hnull⟩
      · refine .inl ?_
        unfold altTyRT at hr
        rw [hk] at hr
        simp only [hminor, halt'] at hr
        split at hr
        · rename_i ty
          split at hr
          · rename_i hnv
            exact fsemTH_noVal hnv
          · simp at hr
        · rcases hr with hr | hr
          · simp at hr
          · simp only [Option.map_eq_some_iff, Option.some.injEq] at hr
            obtain ⟨t1, ht1, rfl⟩ := hr
            exact ih _ _ code t1 ht1
  · cases h

end LcnfProof.Init.FunCasesTH
