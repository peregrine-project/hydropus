import NaturalModel.EraseSim4.TypedCases
import NaturalModel.EraseSim3.CasesOnMain
import NaturalModel.EraseSim3.RecEnc

/-!
# The erasure rule for `casesOn` in the typed term relation, at any depth

`ortM_cases`: for a `casesOn` spine without extra arguments, the pipeline's `case` on the erased
major with the erased alternatives is `ORT`-related at the motive skeleton to the erasure `erG`
(under `recEnc`) of every translation, from the induction hypotheses of the major (at `ind I ps`)
and of the alternatives (each at `piN fts B`, as the named λ-telescope over its branch). The
environment facts are those of `erase_sim_casesTop`.
-/

namespace NaturalModel.EraseSim4

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

theorem substl_lamsN : ∀ (σ : List LBTerm) (ns : List BinderName) (b : LBTerm),
    substl σ (lamsN ns b) = lamsN ns (substlK ns.length σ b)
  | [], _, _ => rfl
  | s :: σ, ns, b => by
    show substl σ (csubst s 0 (lamsN ns b)) = _
    rw [csubst_lamsN, Nat.zero_add, substl_lamsN σ ns _]
    rfl

theorem closednB_of_getElem {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)},
    (∀ (c : Nat) (ns : List BinderName) (b : LBTerm), brs[c]? = some (ns, b) →
      closedn (k + ns.length) b = true) → closednB k brs = true
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [closednB, Bool.and_eq_true]
    exact ⟨h 0 ns b rfl, closednB_of_getElem fun c ns' b' hc => h (c + 1) ns' b' (by simpa using hc)⟩

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **The erasure rule for `casesOn`** (no extra arguments), typed, at any depth. -/
theorem ortM_cases (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {decls : List ConstantInfo} {c Tn : Name} {ci : Lean.CasesInfo} {d : DefinitionVal}
    {I : InductiveVal} {R : RecursorVal}
    (hci : casesInfo? decls c = some ci) (hd : findConst decls c = some (.defnInfo d))
    {η : Metalean.Head ζ (.const .def d.levelParams.length)} (hBc : B c = some (.const η))
    (hval : TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue)
    (hEp : (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue)
    (hT : findConst decls Tn = some (.inductInfo I))
    (hR : findConst decls (mkRecName Tn) = some (.recInfo R)) (hcT : c = .str Tn "casesOn")
    {ι : Metalean.IndSig} {ηi : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B R.name = some (.recr ηi s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = I.numIndices) (hnp : I.numParams = ι.nparams)
    (hnm : R.numMotives = 1) (hnmin : R.numMinors = Fin.sum ι.nctors)
    (hRp : R.numParams = I.numParams) (hRi : R.numIndices = I.numIndices) (hj : R.all.idxOf Tn = 0)
    (hnc : I.ctors.length = Fin.sum ι.nctors)
    {nm na : BinderName} {ind : InductiveId} {pars : Nat}
    {brsL brsF : List (List BinderName × LBTerm)}
    (hFr : Fr ηi s.val = caseFix nm na ind pars brsF)
    (hF : closedn I.ctors.length (caseFix nm na ind pars brsF) = true)
    (hnf : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
      altFields alts i ≤ minorArity R.type (I.numParams + 1 + i))
    (hshape : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName)
      (bF : LBTerm), brsF[c']? = some (nsF, bF) → c' < I.ctors.length ∧ ∃ rest,
      bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c'))) (fieldVars nsF.length ++ rest) ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
      altFields alts c' = nsF.length)
    {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    (hn : Γs.length = n) {ps : List TyC} {Bm : TyC}
    {us : List Level} {pre altsE : List Expr} {maj : Expr} {maj' : LBTerm}
    (hpre : pre.length = I.numParams + 1 + I.numIndices) (haltsE : altsE.length = I.ctors.length)
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → ORT fl lenv T Γs (.ind ind ps) maj' (erG (recEnc Ep₀ Fr) ta))
    (halt : ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
      ∃ (nsL : List BinderName) (bL : LBTerm) (fts : List TyC), brsL[c']? = some (nsL, bL) ∧
        nsL.length = nsF.length ∧ T.sig ind ps c' = some fts ∧ fts.length = nsF.length ∧
        ∀ a, altsE[c']? = some a → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta →
          ORT fl lenv T Γs (piN fts Bm) (lamsN nsL bL) (erG (recEnc Ep₀ Fr) ta))
    (hlb : brsL.length = brsF.length)
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (pre ++ ([maj]) ++ altsE).toArray) t) :
    ORT fl lenv T Γs Bm (.case (ind, pars) maj' brsL) (erG (recEnc Ep₀ Fr) t) := by
  have hc := recEnc_closed hc₀ Fr
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  have hcr := erG_closed hc t
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨ls, rfl⟩ := CasesWhred.trM_const_inv hBc hh
  rw [erG_appList] at hcr ⊢
  have hH := erG_closed hc (E.get η).defValue
  rw [← hEp] at hH
  show ORT fl lenv T Γs Bm _ (mkApps ((recEnc Ep₀ Fr).cst η) _)
  obtain ⟨T', I', R', hn', hT', hR', H⟩ := erG_casesOn_full (recEnc Ep₀ Fr) hci hd hval
  rw [hcT] at hn'
  cases hn'
  rw [hT] at hT'; cases hT'
  rw [hR] at hR'; cases hR'
  obtain ⟨alts, ha, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  rw [hEp, he] at hH
  change closedn n (mkApps ((recEnc Ep₀ Fr).cst η) _) = true at hcr
  rw [hEp, he] at hcr
  rw [hEp, he]
  have hbody : recBody (List.ofFn fun i : Fin I.ctors.length =>
      wrapMinor (minorArity R.type (I.numParams + 1 + i.val)) (altFields alts i.val)
        (.bvar (minorArity R.type (I.numParams + 1 + i.val) + (I.ctors.length - 1 - i.val)))).length
      (Fr ηi s.val) = caseFix nm na ind pars brsF := by
    rw [hFr, recBody, List.length_ofFn, ite_eq_left hF]
  show ORT fl lenv T Γs Bm _ (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _)
  rw [hbody]
  change closedn n (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _) = true at hcr
  change closedn 0 (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) = true at hH
  rw [hbody] at hcr hH
  rw [List.length_ofFn] at hcr hH ⊢
  have hal : as'.length = pre.length + 1 + altsE.length := by
    rw [← has.length_eq]; simp; omega
  -- translations of the major and of the alternatives
  have hmajT : ∃ y, as'[I.numParams + I.numIndices + 1]? = some y ∧ TrM E B lps Γ' Δ maj y :=
    f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 1]? = some maj by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hpre])
  obtain ⟨ym, hym, htym⟩ := hmajT
  have haltT : ∀ (c' : Nat) (hc' : c' < altsE.length), ∃ y, as'[I.numParams + I.numIndices + 2 + c']? = some y ∧
      TrM E B lps Γ' Δ altsE[c'] y := fun c' hc' =>
    f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 2 + c']? =
        some altsE[c'] by
      rw [List.getElem?_append_right (by simp; omega), ← List.getElem?_eq_getElem hc']
      congr 1; simp [hpre]; omega)
  have hihM := ihM _ _ htym
  -- the left branches are closed
  have hbrc : ∀ (c' : Nat) (ns : List BinderName) (b : LBTerm), brsL[c']? = some (ns, b) →
      closedn (Γs.length + ns.length) b = true := by
    intro c' ns b hb
    have hc' : c' < brsF.length := by rw [← hlb]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsF, bF⟩, hbF⟩ : ∃ x, brsF[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    obtain ⟨nsL, bL, fts, hbl, _, _, _, hO⟩ := halt c' nsF bF hbF
    rw [hb] at hbl; cases hbl
    have hc'' : c' < altsE.length := by
      rw [haltsE]; exact (hshape alts ha c' nsF bF hbF).1
    obtain ⟨y, -, hty⟩ := haltT c' hc''
    have := (hO _ (List.getElem?_eq_getElem hc'') _ _ hty).1
    rwa [closedn_lamsN] at this
  refine ⟨by simp only [closedn, Bool.and_eq_true]; exact ⟨hihM.1, closednB_of_getElem hbrc⟩,
    by rw [hn]; exact hcr, fun k σl σr hσ => ?_⟩
  obtain ⟨cl, cr⟩ := srt_closed hσ
  rw [substl_case, EraseSim2.substl_mkApps, substl_closed _ _ hH, List.map_map]
  have hargc : ∀ a ∈ as'.map (substl σr ∘ erG (recEnc Ep₀ Fr)), closedn 0 a = true := by
    intro a ha'
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
    exact inst_closed cr hσ.2.1 (by rw [hn]; exact erG_closed hc y)
  have hgetD : ∀ q y, as'[q]? = some y →
      (as'.map (substl σr ∘ erG (recEnc Ep₀ Fr))).getD q .box = substl σr (erG (recEnc Ep₀ Fr) y) := by
    intro q y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
  refine crt_casesOnSpineT (ps := ps) (p := I.numParams + I.numIndices) (n := I.ctors.length)
    (Ls := fun i => minorArity R.type (I.numParams + 1 + i)) (nfs := fun i => altFields alts i)
    hcl hfl (hnf alts ha) (by omega) (by simp [hal, hpre, haltsE]) hargc hF ?_ ?_ ?_
  · rw [hgetD _ ym hym]; exact hihM.2.2 k σl σr hσ
  · intro c' nsF bF hb
    obtain ⟨h1, rest, h2, h3, h4, h5⟩ := hshape alts ha c' nsF bF hb
    exact ⟨h1, rest, h2, h3, h4, h5⟩
  · intro c' nsF bF hb
    obtain ⟨nsL, bL, fts, hbl, hnsl, hsig, hfts, hO⟩ := halt c' nsF bF hb
    have hc'' : c' < altsE.length := by rw [haltsE]; exact (hshape alts ha c' nsF bF hb).1
    obtain ⟨y, hy, hty⟩ := haltT c' hc''
    have hO' := hO _ (List.getElem?_eq_getElem hc'') _ _ hty
    refine ⟨nsL, substlK nsL.length σl bL, fts, ?_, hnsl, hsig, hfts, substl σl (lamsN nsL bL), ?_, ?_⟩
    · rw [substlB_eq, List.getElem?_map, hbl]; rfl
    · intro ls hls hlsv u hu
      rw [substl_lamsN] at hu
      exact lbeval_lamsNApp_inv nsL ls _ u (by omega) hlsv hu
    · rw [show I.numParams + I.numIndices + 2 + c' = I.numParams + I.numIndices + 2 + c' from rfl,
        hgetD _ y hy]
      exact hO'.2.2 k σl σr hσ

/-- **The erasure rule for a reduced `casesOn`** (no extra arguments), typed, at any depth: the
right values of the major are spines of the one constructor whose fields realize the skeleton `.er`
(`hmajR`). -/
theorem ortM_casesReduced (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {decls : List ConstantInfo} {c Tn : Name} {ci : Lean.CasesInfo} {d : DefinitionVal}
    {I : InductiveVal} {R : RecursorVal}
    (hci : casesInfo? decls c = some ci) (hd : findConst decls c = some (.defnInfo d))
    {η : Metalean.Head ζ (.const .def d.levelParams.length)} (hBc : B c = some (.const η))
    (hval : TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue)
    (hEp : (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue)
    (hT : findConst decls Tn = some (.inductInfo I))
    (hR : findConst decls (mkRecName Tn) = some (.recInfo R)) (hcT : c = .str Tn "casesOn")
    {ι : Metalean.IndSig} {ηi : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B R.name = some (.recr ηi s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = I.numIndices) (hnp : I.numParams = ι.nparams)
    (hnm : R.numMotives = 1) (hnmin : R.numMinors = Fin.sum ι.nctors)
    (hRp : R.numParams = I.numParams) (hRi : R.numIndices = I.numIndices) (hj : R.all.idxOf Tn = 0)
    (hnc : I.ctors.length = Fin.sum ι.nctors)
    {nm na : BinderName} {ind : InductiveId} {pars : Nat}
    {nsF : List BinderName} {rest : List LBTerm} (hone : I.ctors.length = 1)
    (hFr : Fr ηi s.val = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))
    (hF : closedn I.ctors.length (caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true)
    (hrest : ∀ t ∈ rest, BrArg nsF.length t)
    (hnf : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
      altFields alts i ≤ minorArity R.type (I.numParams + 1 + i))
    (hshape : ∀ alts, ctorAlts decls I.ctors = some alts →
      minorArity R.type (I.numParams + 1 + 0) = nsF.length + rest.length ∧
      altFields alts 0 = nsF.length)
    {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    (hn : Γs.length = n) {Bm : TyC}
    {us : List Level} {pre : List Expr} {maj alt : Expr} {alt' : LBTerm}
    (hpre : pre.length = I.numParams + 1 + I.numIndices)
    (hmajR : ∀ ta, TrM E B lps Γ' Δ maj ta → ∀ k σl σr, SRT fl lenv T Γs k σl σr → ∀ i w',
      LBEvalN fl lenv (substl σr (erG (recEnc Ep₀ Fr) ta)) w' i → ∃ pr rs : List LBTerm,
        w' = mkApps (.construct ind 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧ rs.length = nsF.length ∧
        ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r)
    (ihA : ∀ ta, TrM E B lps Γ' Δ alt ta →
      ORT fl lenv T Γs (piN (List.replicate nsF.length .er) Bm) alt' (erG (recEnc Ep₀ Fr) ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (pre ++ ([maj]) ++ ([alt])).toArray) t) :
    ORT fl lenv T Γs Bm (mkApps alt' (List.replicate nsF.length .box)) (erG (recEnc Ep₀ Fr) t) := by
  have hc := recEnc_closed hc₀ Fr
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  have hcr := erG_closed hc t
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨ls, rfl⟩ := CasesWhred.trM_const_inv hBc hh
  rw [erG_appList] at hcr ⊢
  have hH := erG_closed hc (E.get η).defValue
  rw [← hEp] at hH
  show ORT fl lenv T Γs Bm (mkApps alt' (List.replicate nsF.length .box)) (mkApps ((recEnc Ep₀ Fr).cst η) _)
  obtain ⟨T', I', R', hn', hT', hR', H⟩ := erG_casesOn_full (recEnc Ep₀ Fr) hci hd hval
  rw [hcT] at hn'
  cases hn'
  rw [hT] at hT'; cases hT'
  rw [hR] at hR'; cases hR'
  obtain ⟨alts, ha, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  rw [hEp, he] at hH
  change closedn n (mkApps ((recEnc Ep₀ Fr).cst η) _) = true at hcr
  rw [hEp, he] at hcr
  rw [hEp, he]
  have hbody : recBody (List.ofFn fun i : Fin I.ctors.length =>
      wrapMinor (minorArity R.type (I.numParams + 1 + i.val)) (altFields alts i.val)
        (.bvar (minorArity R.type (I.numParams + 1 + i.val) + (I.ctors.length - 1 - i.val)))).length
      (Fr ηi s.val) = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil) := by
    rw [hFr, recBody, List.length_ofFn, ite_eq_left hF]
  show ORT fl lenv T Γs Bm _ (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _)
  rw [hbody]
  change closedn n (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _) = true at hcr
  change closedn 0 (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) = true at hH
  rw [hbody] at hcr hH
  rw [List.length_ofFn] at hcr hH ⊢
  have hal : as'.length = pre.length + 1 + 1 := by
    rw [← has.length_eq]; simp
  obtain ⟨ym, hym, htym⟩ := f2_get has (show (pre ++ ([maj]) ++ ([alt]))[I.numParams + I.numIndices + 1]? = some maj by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hpre])
  obtain ⟨ya, hya, htya⟩ := f2_get has (show (pre ++ ([maj]) ++ ([alt]))[I.numParams + I.numIndices + 2]? = some alt by
      rw [List.getElem?_append_right (by simp; omega)]
      simp [hpre])
  have hA := ihA _ htya
  refine ⟨by rw [cl_mkApps]; exact ⟨hA.1, fun x hx => by simp at hx; rw [hx.2]; rfl⟩,
    by rw [hn]; exact hcr, fun k σl σr hσ => ?_⟩
  obtain ⟨cl, cr⟩ := srt_closed hσ
  rw [EraseSim2.substl_mkApps, EraseSim2.substl_mkApps, substl_closed _ _ hH, List.map_map]
  have hbx : (List.replicate nsF.length LBTerm.box).map (substl σl) = List.replicate nsF.length .box := by
    simp [substl_box]
  rw [hbx]
  have hargc : ∀ a ∈ as'.map (substl σr ∘ erG (recEnc Ep₀ Fr)), closedn 0 a = true := by
    intro a ha'
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
    exact inst_closed cr hσ.2.1 (by rw [hn]; exact erG_closed hc y)
  have hgetD : ∀ q y, as'[q]? = some y →
      (as'.map (substl σr ∘ erG (recEnc Ep₀ Fr))).getD q .box = substl σr (erG (recEnc Ep₀ Fr) y) := by
    intro q y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
  obtain ⟨hLs, hnfs⟩ := hshape alts ha
  refine crt_casesReducedSpineT (p := I.numParams + I.numIndices) (n := I.ctors.length)
    (Ls := fun i => minorArity R.type (I.numParams + 1 + i)) (nfs := fun i => altFields alts i)
    hcl hfl hone (hnf alts ha) (by omega) (by simp [hal, hpre]; omega) hargc hF hrest hLs hnfs
    (inst_closed cl hσ.1 hA.1) ?_ ?_
  · intro i hi w' hw'
    rw [hgetD _ ym hym] at hw'
    exact hmajR ym htym k σl σr hσ i w' hw'
  · rw [hgetD _ ya hya]; exact hA.2.2 k σl σr hσ

end NaturalModel.EraseSim4
