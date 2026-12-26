import NaturalModel.EraseSim3.CasesOnFull

/-!
# A `casesOn` spine erased to a λ□ `case`, at the top level with extra arguments

`erase_sim_casesTopX`: `mkApps (case maj' brs) extra'` against `erG` of every translation of
`T.casesOn ps mot maj alts extra`: the spine's translation is the translation of the `casesOn`
spine applied to the translations of the extra arguments (`trM_spine_build`); `erase_sim_casesTop`
and `cr_mkApps` conclude.
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo}

theorem forall₂_append_left_split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m : List β}, List.Forall₂ R (l₁ ++ l₂) m →
      ∃ m₁ m₂, m = m₁ ++ m₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | a :: l₁, l₂, m, h => by
    cases h with
    | cons hab h' =>
      obtain ⟨m₁, m₂, rfl, h1, h2⟩ := forall₂_append_left_split h'
      exact ⟨_ :: m₁, m₂, rfl, .cons hab h1, h2⟩

/-- A spine with a non-special head translates argument by argument. -/
theorem trM_spine_build {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} :
    ∀ {h : Expr} {h' : Metalean.Expr ζ lps.length n} {as : List Expr}
      {as' : List (Metalean.Expr ζ lps.length n)}, ¬ SpecialHead B h → TrM E B lps Γ Δ h h' →
      List.Forall₂ (TrM E B lps Γ Δ) as as' → TrM E B lps Γ Δ (mkAppN h as.toArray) (h'.appList as')
  | _, _, [], [], _, hh, .nil => hh
  | h, h', a :: as, a' :: as', hns, hh, .cons ha has => by
    have hns' : ¬ SpecialHead B (.app h a) := by
      rintro ⟨c, us, b, hfn, hb, hs⟩
      exact hns ⟨c, us, b, hfn, hb, hs⟩
    have := trM_spine_build hns' (.app hns hh ha) has
    rw [mkAppN_eq_foldl] at this ⊢
    exact this

theorem erase_sim_casesTopX (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (henv : ProgEnv P ζ E B)
    (hEp : ∀ {nl : Nat} (η : Metalean.Head ζ (.const .def nl)),
      (recHeadEnc Ep₀ Fr).cst η = erG (recHeadEnc Ep₀ Fr) (E.get η).defValue)
    {decls : List ConstantInfo} {c T : Name} {ci : Lean.CasesInfo} {d : DefinitionVal}
    {I : InductiveVal} {R : RecursorVal}
    (hci : casesInfo? decls c = some ci) (hd : findConst decls c = some (.defnInfo d))
    (hdP : findDecl P c = some (.defnInfo d)) (hT : findConst decls T = some (.inductInfo I))
    (hR : findConst decls (mkRecName T) = some (.recInfo R)) (hcT : c = .str T "casesOn")
    {ι : Metalean.IndSig} {ηi : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B R.name = some (.recr ηi s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = I.numIndices) (hnp : I.numParams = ι.nparams)
    (hnm : R.numMotives = 1) (hnmin : R.numMinors = Fin.sum ι.nctors)
    (hRp : R.numParams = I.numParams) (hRi : R.numIndices = I.numIndices) (hj : R.all.idxOf T = 0)
    (hnc : I.ctors.length = Fin.sum ι.nctors) (hn : 0 < I.ctors.length)
    {nm na : BinderName} {ind : InductiveId} {pars : Nat}
    {brsL brsF : List (List BinderName × LBTerm)}
    (hFr : Fr ηi s.val = caseFix nm na ind pars brsF)
    (hF : closedn I.ctors.length (caseFix nm na ind pars brsF) = true)
    (hnf : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
      altFields alts i ≤ minorArity R.type (I.numParams + 1 + i))
    (hshape : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
      c' < I.ctors.length ∧ ∃ rest,
      bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c')))
        (((List.range nsF.length).map fun q => LBTerm.bvar (nsF.length - 1 - q)) ++ rest) ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
      altFields alts c' = nsF.length)
    {us : List Level} {pre altsE : List Expr} {maj : Expr} {maj' : LBTerm}
    (hpre : pre.length = I.numParams + 1 + I.numIndices) (haltsE : altsE.length = I.ctors.length)
    (hM : ∀ ta, TrM E B lps .nil List.nil maj ta → ∀ k, CR fl lenv k maj' (erG (recHeadEnc Ep₀ Fr) ta))
    (hnb : ∀ v, LBEval fl lenv maj' v → v ≠ .box)
    (hlb : brsL.length = brsF.length)
    (halt : ∀ (c' : Nat) (nsL : List BinderName) (bL : LBTerm) (nsF : List BinderName) (bF : LBTerm), brsL[c']? = some (nsL, bL) → brsF[c']? = some (nsF, bF) →
      nsL.length = nsF.length ∧ ∀ a ta, altsE[c']? = some a → TrM E B lps .nil List.nil a ta →
        ∀ altV, LBEval fl lenv (erG (recHeadEnc Ep₀ Fr) ta) altV →
        ∀ j', ∀ xs ys, VRels fl lenv j' xs ys → xs.length = nsF.length →
          CR fl lenv j' (substl xs.reverse bL) (mkApps altV ys))
    {extra : List Expr} {extra' : List LBTerm} (hxl : extra.length = extra'.length)
    (hX : ∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → closedn 0 a' = true ∧
      ∀ ta, TrM E B lps .nil List.nil a ta → ∀ k, CR fl lenv k a' (erG (recHeadEnc Ep₀ Fr) ta))
    (hccase : closedn 0 (.case (ind, pars) maj' brsL) = true)
    {t : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil List.nil
      (mkAppN (.const c us) (pre ++ ([maj]) ++ altsE ++ extra).toArray) t) :
    ∀ k, CR fl lenv k (mkApps (.case (ind, pars) maj' brsL) extra') (erG (recHeadEnc Ep₀ Fr) t) := by
  intro k
  obtain ⟨η, hBc, -⟩ := henv.lookup_def hdP
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨as1, as2, rfl, h1, h2⟩ := forall₂_append_left_split has
  have hpre' := trM_spine_build hns' hh h1
  have H := erase_sim_casesTop hcl hfl hc₀ henv hEp hci hd hdP hT hR hcT hB hord hns hni hnp hnm
    hnmin hRp hRi hj hnc hn hFr hF hnf hshape hpre haltsE hM hnb hlb halt hpre'
  have hc := recHeadEnc_closed hc₀ Fr
  rw [Metalean.Expr.appList, List.foldl_append, ← Metalean.Expr.appList, ← Metalean.Expr.appList,
    erG_appList]
  refine cr_mkApps hcl hfl ?_ hccase (erG_closed hc _) (H k)
  have hl2 := h2.length_eq
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [← hxl, hl2], fun q hq1 hq2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  have hq : q < extra.length := by rw [hxl]; exact hq1
  obtain ⟨hca, hR'⟩ := hX q extra[q] extra'[q] (List.getElem?_eq_getElem hq)
    (List.getElem?_eq_getElem hq1)
  have hqt := (List.forall₂_iff_get.mp h2).2 q hq (by rw [← hl2]; exact hq)
  exact ⟨hca, erG_closed hc _, hR' _ hqt k⟩

end NaturalModel.EraseSim3
