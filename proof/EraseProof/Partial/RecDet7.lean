import EraseProof.Partial.RecDet6

/-!
# Determinism of source evaluation at recursor heads

The determinism within and between the recursor rules of the source evaluation, in the form an
induction on runs uses: the first run is fixed, by `recIota` or by `recIotaMut`, with the
determinism of each of its premises' runs given for that run's value (an induction on the first
run provides exactly that); the second run is any run of the same spine. At a saturated recursor
spine every run is a recursor rule (`srcEval_rec_inv`, `RecDet6.lean`).

* `srcEval_recIota_det7`: the first run by `recIota`. A second run by `recIota` reads the same
  declaration, block and shapes; the premises' values agree by the hypotheses, the constructor's
  index and fields by `ctorValue_idx_det7`, `ctorValue_fields_det7`. A second run by `recIotaMut`
  reads the same block (`rv.all = [T]`, so the position of `T` is `0` and the offsets vanish), and
  its recursive calls are calls of `c` itself: their member index is below `rv.all.length = 1`.
* `srcEval_recIotaMut_det7`: the first run by `recIotaMut`. Against `recIota` as above, swapped;
  against `recIotaMut` the type of the major is the same (`mkRecName` is injective), so is its
  position in the block.
* `recIotaNested` does not apply when no inductive of `σ` is nested (`NoNested7`, decidable on the
  declarations; `noNested7_of_progEnv`: it holds for a `ProgEnv` closure, by `numNested_eq_zero`).
  With a nested inductive the rule's choice of the rule index and of the recursor's position is
  not unique for every recursor value; that case is not covered here.

Counterpart: the `eval_iota` case of MetaRocq's `eval_deterministic` (`MR E/EWcbvEval.v`); none
for recursors (MetaRocq has no recursor nodes).
-/

open Lean Erasure

namespace EraseProof.Partial

/-- No inductive of the evaluation environment is nested (decidable on the declarations). -/
def NoNested7 (σ : EvalEnv) : Prop :=
  ∀ (T : Name) (iv : InductiveVal), σ.indOf? T = some iv → iv.numNested = 0

/-- **`NoNested7` holds for a `ProgEnv` closure** (`SrcDefeq.numNested_eq_zero`). -/
theorem noNested7_of_progEnv {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) :
    NoNested7 σ :=
  fun _ _ h => SrcDefeq.numNested_eq_zero henv hsub h

/-- The constructor index of a constructor value is determined by the value. -/
theorem ctorValue_idx_det7 {σ : EvalEnv} {S : Name} {m : Lean.Expr} {j j' : Nat}
    {fs fs' : List Lean.Expr} (h : CtorValue σ S m j fs) (h' : CtorValue σ S m j' fs') :
    j = j' := by
  obtain ⟨K, us, cv, ps, hK, -, hj, -, -, rfl⟩ := h
  obtain ⟨K', us', cv', ps', hK', -, hj', -, -, heq⟩ := h'
  obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj heq
  rw [hK] at hK'
  cases hK'
  rw [← hj, ← hj']

/-- The fields of a constructor value are determined by the value. -/
theorem ctorValue_fields_det7 {σ : EvalEnv} {S : Name} {m : Lean.Expr} {j j' : Nat}
    {fs fs' : List Lean.Expr} (h : CtorValue σ S m j fs) (h' : CtorValue σ S m j' fs') :
    fs = fs' := by
  obtain ⟨K, us, cv, ps, hK, -, -, hpl, -, rfl⟩ := h
  obtain ⟨K', us', cv', ps', hK', -, -, hpl', -, heq⟩ := h'
  obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj heq
  rw [hK] at hK'
  cases hK'
  exact (List.append_inj hl.symm (by rw [hpl, hpl'])).2.symm

/-- The four parts of a recursor's arguments at the same lengths. -/
theorem rec_args_inj {α : Type} {ps ms mins ps' ms' mins' : List α} {maj maj' : α}
    (h : ps ++ ms ++ mins ++ [maj] = ps' ++ ms' ++ mins' ++ [maj']) (h1 : ps.length = ps'.length)
    (h2 : ms.length = ms'.length) (h3 : mins.length = mins'.length) :
    ps = ps' ∧ ms = ms' ∧ mins = mins' ∧ maj = maj' := by
  have hA := List.append_inj h (by simp [h1, h2, h3])
  have hB := List.append_inj hA.1 (by simp [h1, h2])
  have hC := List.append_inj hB.1 h1
  exact ⟨hC.1, hC.2, hB.2, by simpa using hA.2⟩

/-- Two lists of the same length that agree at every index are equal. -/
theorem list_eq_of_pointwise7 {α : Type} {l l' : List α} (hlen : l.length = l'.length)
    (h : ∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → x = y) : l = l' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    exact congrArg some (h i _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem (hlen ▸ hi)))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- An `Option`-valued `mapM` that succeeds keeps the length. -/
theorem mapM_option_length7 {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length := by
  grind only [OracleInfer.mapM_length]

/-- **The determinism of a `recIota` run** (one run fixed): the first run by `recIota`, with its
premises' runs deterministic at their values; the second run any run of the spine. -/
theorem srcEval_recIota_det7 {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {c : Name}
    {us : List Level} {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {v v' : Lean.Expr}
    (hnn : NoNested7 σ)
    (hr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hc : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hmv : mins.length = mvs.length)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      ∀ w, SrcEval σ C m w → w = mv)
    (ihmaj : ∀ w, SrcEval σ C maj w → w = mj)
    (hcv : CtorValue σ T (natLitCtor mj) k fs) (hmi : minors[k]? = some mi)
    (hmk : mvs[k]? = some mk) (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hih : rfs.length = ihvs.length)
    (ihrec : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      ∀ w', SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w' → w' = w)
    (ihbody : ∀ w, SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) w → w = v)
    (h2 : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v') :
    v' = v := by
  have hlen : (ps ++ ms ++ mins ++ [maj]).length =
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 := by
    simp [hps, hms, hmins, hni]; omega
  have hrun := srcEval_rec_inv hr hlen h2
  generalize hx : ps ++ ms ++ mins ++ [maj] = as at hrun
  cases hrun with
  | recIota hr' hall' hc' hblk' hni' hsh' _ hps' hms' hmins' hmv' hm' _ hmaj' hcv' hmi' hmk' hrfs'
      hih' hrec' hbody' =>
    rw [hr] at hr'; cases hr'
    rw [hall] at hall'; cases hall'
    rw [hblk] at hblk'; cases hblk'
    rw [hsh] at hsh'; cases hsh'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rec_args_inj hx (by omega) (by omega) (by omega)
    obtain rfl := list_eq_of_pointwise7 (hmv'.symm.trans hmv) fun i x y hx hy => by
      have hi : i < mins.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      exact ihm i _ y (List.getElem?_eq_getElem hi) hy x
        (hm' i _ x (List.getElem?_eq_getElem hi) hx)
    obtain rfl := ihmaj _ hmaj'
    obtain rfl := ctorValue_idx_det7 hcv' hcv
    obtain rfl := ctorValue_fields_det7 hcv' hcv
    rw [hmi] at hmi'; cases hmi'
    rw [hmk] at hmk'; cases hmk'
    rw [hrfs] at hrfs'; cases hrfs'
    obtain rfl := list_eq_of_pointwise7 (hih'.symm.trans hih) fun i x y hx hy => by
      have hi : i < rfs.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      exact ihrec i _ y (List.getElem?_eq_getElem hi) hy x
        (hrec' i _ x (List.getElem?_eq_getElem hi) hx)
    exact ihbody _ hbody'
  | recIotaMut hr' hmem' hc' hblk' hni' _ hj' hsh' _ hmem2' _ _ hps' hms' hmins' hmv' hm' hmaj'
      hcv' hmi' hmk' hrfs' hih' hrec' hbody' =>
    rw [hr] at hr'; cases hr'
    rw [hall] at hmem' hj'
    simp at hmem'
    subst hmem'
    rw [hblk] at hblk'; cases hblk'
    rw [hsh] at hsh'; cases hsh'
    simp at hj'
    subst hj'
    simp at hmi' hmk'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rec_args_inj hx (by omega) (by omega) (by omega)
    obtain rfl := list_eq_of_pointwise7 (hmv'.symm.trans hmv) fun i x y hx hy => by
      have hi : i < mins.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      exact ihm i _ y (List.getElem?_eq_getElem hi) hy x
        (hm' i _ x (List.getElem?_eq_getElem hi) hx)
    obtain rfl := ihmaj _ hmaj'
    obtain rfl := ctorValue_idx_det7 hcv' hcv
    obtain rfl := ctorValue_fields_det7 hcv' hcv
    rw [hmi] at hmi'; cases hmi'
    rw [hmk] at hmk'; cases hmk'
    rw [hrfs] at hrfs'; cases hrfs'
    have hmimem : mi ∈ minors := List.mem_of_getElem? hmi
    have hrl := mapM_option_length7 hrfs
    obtain rfl := list_eq_of_pointwise7 (hih'.symm.trans hih) fun i x y hx hy => by
      have hi : i < rfs.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      have hi' : i < mi.ihs.length := by omega
      have hh : mi.ihs[i]? = some (mi.ihs[i]'hi') := List.getElem?_eq_getElem hi'
      have hmb := hmem2' mi hmimem _ (List.getElem_mem hi')
      rw [hall] at hmb
      have hm0 : (mi.ihs[i]'hi').member = 0 := by simp at hmb; omega
      have hrun := hrec' i _ _ x hh (List.getElem?_eq_getElem hi) hx
      rw [hm0, hall] at hrun
      simp only [List.getD_cons_zero] at hrun
      rw [← hc'] at hrun
      exact ihrec i _ y (List.getElem?_eq_getElem hi) hy x hrun
    exact ihbody _ hbody'
  | recIotaNested _ _ hind hnn' => exact absurd (hnn _ _ hind) hnn'

/-- `mkRecName` is injective. -/
theorem mkRecName_inj7 {T T' : Name} (h : mkRecName T = mkRecName T') : T = T' := by
  simp only [mkRecName, Name.mkStr] at h
  injection h

/-- **The determinism of a `recIotaMut` run** (one run fixed): the first run by `recIotaMut`, with
its premises' runs deterministic at their values; the second run any run of the spine. -/
theorem srcEval_recIotaMut_det7 {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {c : Name}
    {us : List Level} {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal}
    {j : Nat} {v v' : Lean.Expr}
    (hnn : NoNested7 σ)
    (hr : findDecl σ.decls c = some (.recInfo rv)) (hmem : T ∈ rv.all) (hc : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : rv.numIndices = 0)
    (hj : rv.all.idxOf? T = some j)
    (hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hmem2 : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hmv : mins.length = mvs.length)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      ∀ w, SrcEval σ C m w → w = mv)
    (ihmaj : ∀ w, SrcEval σ C maj w → w = mj)
    (hcv : CtorValue σ T (natLitCtor mj) k fs)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs) (hih : rfs.length = ihvs.length)
    (ihrec : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      ∀ w', SrcEval σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w' → w' = w)
    (ihbody : ∀ w, SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) w → w = v)
    (h2 : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v') :
    v' = v := by
  have hlen : (ps ++ ms ++ mins ++ [maj]).length =
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 := by
    simp [hps, hms, hmins, hni]; omega
  have hrun := srcEval_rec_inv hr hlen h2
  generalize hx : ps ++ ms ++ mins ++ [maj] = as at hrun
  cases hrun with
  | recIota hr' hall' hc' hblk' hni' hsh' _ hps' hms' hmins' hmv' hm' _ hmaj' hcv' hmi' hmk' hrfs'
      hih' hrec' hbody' =>
    rw [hr] at hr'; cases hr'
    rw [hall'] at hmem hj
    simp at hmem
    subst hmem
    rw [hblk] at hblk'; cases hblk'
    rw [hsh] at hsh'; cases hsh'
    simp at hj
    subst hj
    simp at hmi hmk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rec_args_inj hx (by omega) (by omega) (by omega)
    obtain rfl := list_eq_of_pointwise7 (hmv'.symm.trans hmv) fun i x y hx hy => by
      have hi : i < mins.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      exact ihm i _ y (List.getElem?_eq_getElem hi) hy x
        (hm' i _ x (List.getElem?_eq_getElem hi) hx)
    obtain rfl := ihmaj _ hmaj'
    obtain rfl := ctorValue_idx_det7 hcv' hcv
    obtain rfl := ctorValue_fields_det7 hcv' hcv
    rw [hmi] at hmi'; cases hmi'
    rw [hmk] at hmk'; cases hmk'
    rw [hrfs] at hrfs'; cases hrfs'
    have hmimem : mi ∈ minors := List.mem_of_getElem? hmi
    have hrl := mapM_option_length7 hrfs
    obtain rfl := list_eq_of_pointwise7 (hih'.symm.trans hih) fun i x y hx hy => by
      have hi : i < rfs.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      have hi' : i < mi.ihs.length := by omega
      have hh : mi.ihs[i]? = some (mi.ihs[i]'hi') := List.getElem?_eq_getElem hi'
      have hmb := hmem2 mi hmimem _ (List.getElem_mem hi')
      rw [hall'] at hmb
      have hm0 : (mi.ihs[i]'hi').member = 0 := by simp at hmb; omega
      refine ihrec i _ _ y hh (List.getElem?_eq_getElem hi) hy x ?_
      rw [hm0, hall']
      simp only [List.getD_cons_zero]
      rw [← hc']
      exact hrec' i _ x (List.getElem?_eq_getElem hi) hx
    exact ihbody _ hbody'
  | recIotaMut hr' hmem' hc' hblk' hni' _ hj' hsh' _ hmem2' _ _ hps' hms' hmins' hmv' hm' hmaj'
      hcv' hmi' hmk' hrfs' hih' hrec' hbody' =>
    rw [hr] at hr'; cases hr'
    obtain rfl := mkRecName_inj7 (hc.symm.trans hc')
    rw [hblk] at hblk'; cases hblk'
    rw [hj] at hj'; cases hj'
    rw [hsh] at hsh'; cases hsh'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rec_args_inj hx (by omega) (by omega) (by omega)
    obtain rfl := list_eq_of_pointwise7 (hmv'.symm.trans hmv) fun i x y hx hy => by
      have hi : i < mins.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      exact ihm i _ y (List.getElem?_eq_getElem hi) hy x
        (hm' i _ x (List.getElem?_eq_getElem hi) hx)
    obtain rfl := ihmaj _ hmaj'
    obtain rfl := ctorValue_idx_det7 hcv' hcv
    obtain rfl := ctorValue_fields_det7 hcv' hcv
    rw [hmi] at hmi'; cases hmi'
    rw [hmk] at hmk'; cases hmk'
    rw [hrfs] at hrfs'; cases hrfs'
    obtain rfl := list_eq_of_pointwise7 (hih'.symm.trans hih) fun i x y hx hy => by
      have hi : i < rfs.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1; omega
      have hrl := mapM_option_length7 hrfs
      have hi' : i < mi.ihs.length := by omega
      have hh : mi.ihs[i]? = some (mi.ihs[i]'hi') := List.getElem?_eq_getElem hi'
      exact ihrec i _ _ y hh (List.getElem?_eq_getElem hi) hy x
        (hrec' i _ _ x hh (List.getElem?_eq_getElem hi) hx)
    exact ihbody _ hbody'
  | recIotaNested _ _ hind hnn' => exact absurd (hnn _ _ hind) hnn'

end EraseProof.Partial
