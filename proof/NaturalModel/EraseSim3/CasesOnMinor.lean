import NaturalModel.EraseSim3.CasesOnTr
import NaturalModel.EraseSim3.CasesRec

/-!
# The minors of a recognized `casesOn` (third step)

`casesInfo?` checks that the `i`-th own minor of the recursor spine is
`fun fs ihs => mᵢ fs` (`isMinorBody`). `casesInfo_minors` extracts this; `isMinorBody_eq` gives
the term; `erG_minor`: its translation in a λ-context erases to `wrapMinor L nf (#k)`, the
wrapped minor of `cr_wrapMinor`.
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **The minors of a recognized `casesOn`.** -/
theorem casesInfo_minors {decls : List ConstantInfo} {n : Name} {ci : Lean.CasesInfo}
    (h : casesInfo? decls n = some ci) :
    ∃ T d I R body alts before, n = .str T "casesOn" ∧ findConst decls n = some (.defnInfo d) ∧
      findConst decls T = some (.inductInfo I) ∧ findConst decls (mkRecName T) = some (.recInfo R) ∧
      peelLams (I.numParams + 1 + I.numIndices + 1 + I.ctors.length) d.value = some body ∧
      ctorAlts decls I.ctors = some alts ∧
      blockCtorCount decls (R.all.take (R.all.idxOf T)) = some before ∧
      ∀ i, i < alts.length → ∃ x mb,
        (spine body).2[I.numParams + R.numMotives + before + i]? = some x ∧
        peelLams (minorArity R.type (I.numParams + R.numMotives + before + i)) x = some mb ∧
        isMinorBody mb (minorArity R.type (I.numParams + R.numMotives + before + i) +
          (I.numParams + 1 + I.numIndices + 1 + I.ctors.length - 1 -
            (I.numParams + 1 + I.numIndices + 1 + i)))
          (minorArity R.type (I.numParams + R.numMotives + before + i)) (altFields alts i) = true := by
  unfold casesInfo? at h
  split at h
  · rename_i T
    split at h
    · rename_i d I R hd hI hR
      dsimp only at h
      split at h
      · rename_i j body alts before hj hb ha hbf
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          refine ⟨T, d, I, R, body, alts, before, rfl, hd, hI, hR, hb, ha, hbf, fun i hi => ?_⟩
          have hm := List.all_eq_true.mp hok.1.1.2 i (List.mem_range.mpr hi)
          revert hm
          split
          · rename_i x mb hx hmb
            intro hm
            refine ⟨x, mb, hx, ?_, hm⟩
            rw [hx] at hmb
            exact hmb
          · intro hm; cases hm
        · cases h
      · cases h
    · cases h
  · cases h

/-- The body of a minor: a bound variable applied to the first `nf` binders. -/
theorem isMinorBody_eq {e : Expr} {m L nf : Nat} (h : isMinorBody e m L nf = true) :
    e = mkAppN (.bvar m) ((List.range nf).map fun f => Expr.bvar (L - 1 - f)).toArray := by
  unfold isMinorBody at h
  split at h
  · rename_i hd as hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hall⟩ := h
    have has : as = (List.range nf).map fun f => Expr.bvar (L - 1 - f) := by
      apply List.ext_getElem (by simp [hl])
      intro q h1 h2
      have := (isBVarAt_iff _ _ _).mp (List.all_eq_true.mp hall q (List.mem_range.mpr (by omega)))
      rw [List.getElem?_eq_getElem h1] at this
      simp only [Option.some.injEq] at this
      simp [this]
    rw [← has]
    have := CasesShape.spine_mkAppN e
    rw [hs] at this
    exact this.symm
  · cases h

/-- A bound variable applied to bound variables, translated in a λ-context, erases to itself. -/
theorem erG_bvarApps (Ep : ErParams ζ) {k : Nat} {Γ : Metalean.Ctx ζ lps.length 0 k} (m : Nat) :
    ∀ (is : List Nat) {t : Metalean.Expr ζ lps.length k},
      TrM E B lps Γ (lamCtx lps.length k) (mkAppN (.bvar m) (is.map Expr.bvar).toArray) t →
      erG Ep t = mkApps (.bvar m) (is.map LBTerm.bvar) := by
  intro is
  induction is using List.reverseRecOn with
  | nil =>
    intro t ht
    exact (trM_bvar_lamCtx Ep ht).2
  | append_singleton is x ih =>
    intro t ht
    rw [List.map_append, mkAppN_eq_foldl, List.foldl_append] at ht
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at ht
    have hns : ¬ SpecialHead B ((is.map Expr.bvar).foldl Expr.app (.bvar m)) := by
      rintro ⟨c, us, b, hfn, -, -⟩
      rw [foldl_app_getAppFn] at hfn
      cases hfn
    obtain ⟨f', a', rfl, hf, ha⟩ := trM_app_inv hns ht
    rw [← mkAppN_eq_foldl] at hf
    show LBTerm.app (erG Ep f') (erG Ep a') = _
    rw [ih hf, (trM_bvar_lamCtx Ep ha).2, List.map_append, List.map_singleton, mkApps_snoc_]

/-- **The erasure of a minor `fun fs ihs => m fs`.** -/
theorem erG_minor (Ep : ErParams ζ) {k : Nat} {Γ : Metalean.Ctx ζ lps.length 0 k}
    {x mb : Expr} {L M nf : Nat} {t : Metalean.Expr ζ lps.length k}
    (hp : peelLams L x = some mb) (hm : isMinorBody mb M L nf = true)
    (ht : TrM E B lps Γ (lamCtx lps.length k) x t) :
    erG Ep t = wrapMinor L nf (.bvar M) := by
  obtain ⟨k', hk', Γ', b', hb', he⟩ := trM_peelLams Ep L k hp ht
  rw [isMinorBody_eq hm] at hb'
  rw [he, wrapMinor]
  congr 1
  have := erG_bvarApps Ep M ((List.range nf).map fun f => L - 1 - f) (by
    rw [List.map_map]; exact hb')
  rw [this, List.map_map]
  rfl

theorem ctorAlts_length {decls : List ConstantInfo} :
    ∀ {cs : List Name} {alts : List Lean.CasesAltInfo}, ctorAlts decls cs = some alts →
      alts.length = cs.length
  | [], alts, h => by simp [ctorAlts] at h; subst h; rfl
  | c :: cs, alts, h => by
    unfold ctorAlts at h
    split at h
    · rename_i cv as _ has
      cases h
      simp [ctorAlts_length has]
    · cases h

/-- **The erasure of a recognized `casesOn`'s value, with its minors** (one sort first in its
block, no indices, identity field orders): `λ^(p+2+n). Ep.recr η s [wrapMinor Lᵢ nfᵢ #(Lᵢ+n-1-i)]
#n`, where `n` is the number of constructors, `Lᵢ` the arity of the `i`-th minor premise and
`nfᵢ` the number of fields of the `i`-th constructor. -/
theorem erG_casesOn_full (Ep : ErParams ζ) {decls : List ConstantInfo} {c : Name}
    {ci : Lean.CasesInfo} (hci : casesInfo? decls c = some ci) {d : DefinitionVal}
    (hd : findConst decls c = some (.defnInfo d))
    {t : Metalean.Expr ζ d.levelParams.length 0}
    (htr : TrM E B d.levelParams .nil List.nil d.value t) :
    ∃ (T : Name) (I : InductiveVal) (R : RecursorVal), c = .str T "casesOn" ∧
      findConst decls T = some (.inductInfo I) ∧ findConst decls (mkRecName T) = some (.recInfo R) ∧
      ∀ {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
        {orders : List (List (List Nat))}, B R.name = some (.recr η s orders) →
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) →
      ι.nsorts = 1 → ι.nindices s = I.numIndices → I.numParams = ι.nparams → R.numMotives = 1 →
      R.numMinors = Fin.sum ι.nctors → R.numParams = I.numParams →
      R.numIndices = I.numIndices → R.all.idxOf T = 0 → I.ctors.length = Fin.sum ι.nctors →
      ∃ alts, ctorAlts decls I.ctors = some alts ∧
        erG Ep t = lams (I.numParams + 1 + I.numIndices + 1 + I.ctors.length)
          (Ep.recr η s.val (List.ofFn fun i : Fin I.ctors.length =>
              wrapMinor (minorArity R.type (I.numParams + 1 + i.val)) (altFields alts i.val)
                (.bvar (minorArity R.type (I.numParams + 1 + i.val) + (I.ctors.length - 1 - i.val))))
            (.bvar I.ctors.length)) := by
  obtain ⟨T, I, R, body, hn, hb, hI, hR, H⟩ := erG_casesOn_value Ep hci hd htr
  obtain ⟨T', d', I', R', body', alts, before, hn', hd', hI', hR', hb', ha, hbf, hmin⟩ :=
    casesInfo_minors hci
  rw [hn] at hn'
  cases hn'
  rw [hd] at hd'; cases hd'
  rw [hI] at hI'; cases hI'
  rw [hR] at hR'; cases hR'
  rw [hb] at hb'; cases hb'
  refine ⟨T, I, R, hn, hI, hR, ?_⟩
  intro ι η s orders hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  obtain ⟨m, hm, Γ', A, hA, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi
  rw [hj] at hbf
  simp only [List.take_zero, blockCtorCount, Option.some.injEq] at hbf
  subst hbf
  have hal := ctorAlts_length ha
  refine ⟨alts, ha, ?_⟩
  rw [he]
  congr 2
  rw [flatten_ofFn_one _ hns]
  have hn0 : ι.nctors ⟨0, by omega⟩ = I.ctors.length := by rw [hnc, sum_one _ hns]
  apply List.ext_getElem (by simp [hn0])
  intro q h1 h2
  simp only [List.getElem_ofFn]
  simp only [List.length_ofFn] at h2
  have hq : q < ι.nctors ⟨0, by omega⟩ := by rw [hn0]; exact h2
  obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) ⟨0, by omega⟩ ⟨q, hq⟩).resolve
  have hres : ((Metalean.IndSig.RecrBinder.case (s := s)
      (⟨0, by omega⟩ : Fin ι.nsorts) ⟨q, hq⟩).resolve).val = I.numParams + R.numMotives + 0 + q := by
    simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
      Fin.val_natAdd, Metalean.IndSig.motivesEnd]
    rw [encodeSigma_zero _ _ _ rfl]; simp only [hnp, hns, hnm]
  rw [hres] at hx
  obtain ⟨x', mb, hx', hp, hmb⟩ := hmin q (by rw [hal]; exact h2)
  rw [hx] at hx'
  cases hx'
  rw [erG_minor Ep hp hmb htx]
  simp only [hnm, Nat.add_zero]
  congr 2
  omega

end NaturalModel.EraseSim3
