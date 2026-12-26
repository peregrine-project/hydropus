import NaturalModel.EraseSim3.CasesOnTop
import NaturalModel.EraseSim3.RecFixShape

/-!
# A main term that is a `casesOn` spine

`erase_sim_casesTop`: the λ□ erasure of a `casesOn` spine at the top level, `case maj' brs` (no
indices, no extra arguments), is `CR`-related at every index to `erG` of every translation of
the spine `T.casesOn ps mot maj alts` under `recHeadEnc`. The translation erases to the encoding of
the constant `casesOn` applied to the erased arguments; this encoding is the erased value of
`casesOn` (hypothesis `hEp`), computed by `erG_casesOn_full`; `cr_casesOnFix` concludes. The
induction hypotheses of the major and of the alternatives are premises (as the minors' and major's
in `orelD_recLet`), together with the typed condition `hnb` (no left value of the major is `□`) and
the shape of the fixpoint's branches.
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo}

theorem erase_sim_casesTop (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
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
    {t : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil List.nil (mkAppN (.const c us) (pre ++ ([maj]) ++ altsE).toArray) t) :
    ∀ k, CR fl lenv k (.case (ind, pars) maj' brsL) (erG (recHeadEnc Ep₀ Fr) t) := by
  intro k
  obtain ⟨η, hBc, hval⟩ := henv.lookup_def hdP
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨ls, rfl⟩ := CasesWhred.trM_const_inv hBc hh
  rw [erG_appList]
  show CR fl lenv k _ (mkApps ((recHeadEnc Ep₀ Fr).cst η) _)
  rw [hEp η]
  obtain ⟨T', I', R', hn', hT', hR', H⟩ := erG_casesOn_full (recHeadEnc Ep₀ Fr) hci hd hval
  rw [hcT] at hn'
  cases hn'
  rw [hT] at hT'; cases hT'
  rw [hR] at hR'; cases hR'
  obtain ⟨alts, ha, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  rw [he]
  have hbody : recHeadBody Fr ηi s.val = lams I.ctors.length (caseFix nm na ind pars brsF) := by
    rw [recHeadBody, recHead_lams, hFr, recBody, ← hnc, ite_eq_left hF]
  show CR fl lenv k _ (mkApps (lams _ (mkApps (recHeadBody Fr ηi s.val) _)) _)
  rw [hbody]
  have hal : as'.length = pre.length + 1 + altsE.length := by
    rw [← has.length_eq]; simp; omega
  have hc := recHeadEnc_closed hc₀ Fr
  refine cr_casesOnFix hcl hfl (p := I.numParams + I.numIndices) hn (hnf alts ha) (by omega)
    (by rw [List.length_map, hal, hpre, haltsE]) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact erG_closed hc y) hF ?_ hnb hlb (hshape alts ha) ?_
  · intro k'
    obtain ⟨y, hy, hty⟩ := f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 1]? = some maj by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hpre])
    have : (as'.map (erG (recHeadEnc Ep₀ Fr))).getD (I.numParams + I.numIndices + 1) .box = erG (recHeadEnc Ep₀ Fr) y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
    rw [this]
    exact hM y hty k'
  · intro c' nsL bL nsF bF hL hR'
    obtain ⟨hl, H'⟩ := halt c' nsL bL nsF bF hL hR'
    refine ⟨hl, fun altV hv j' _ xs ys hxy hxl => ?_⟩
    have hc' : c' < altsE.length := by
      rw [haltsE]; exact (hshape alts ha c' nsF bF hR').1
    obtain ⟨y, hy, hty⟩ := f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 2 + c']? =
        some altsE[c'] by
      rw [List.getElem?_append_right (by simp; omega), ← List.getElem?_eq_getElem hc']
      congr 1; simp [hpre]; omega)
    have hgy : (as'.map (erG (recHeadEnc Ep₀ Fr))).getD (I.numParams + I.numIndices + 2 + c') .box =
        erG (recHeadEnc Ep₀ Fr) y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
    rw [hgy] at hv
    exact H' _ y (List.getElem?_eq_getElem hc') hty altV hv j' xs ys hxy hxl

/-- **The branch shape of `erase_sim_casesTop` for the pipeline's `recFix`**: when every field
of the constructor is kept, a branch of `recFix` (one member, no indices) is the minor applied to
the fields in order, then to the induction hypotheses (`BrArg`s). -/
theorem recAlt_casesShape (N : Nat) (M : RecMember) (x : Lean.Name) (hx : M.binders = [x])
    (gi : Nat) (mi : RecMinor) (mask : ConstructorArgMask)
    (hall : keptOf mi mask = List.range mi.fields.length)
    (hih : ∀ h ∈ mi.ihs, h.binders = [] ∧ h.member = 0 ∧ h.field ∈ keptOf mi mask) :
    ∃ rest, (recAlt N 1 0 ([M]) (gi, mi, mask)).2 =
      mkApps (.bvar ((recAlt N 1 0 ([M]) (gi, mi, mask)).1.length + 2 + (N - 1 - gi)))
        (((List.range (recAlt N 1 0 ([M]) (gi, mi, mask)).1.length).map fun q =>
          LBTerm.bvar ((recAlt N 1 0 ([M]) (gi, mi, mask)).1.length - 1 - q)) ++ rest) ∧
      ∀ t ∈ rest, BrArg (recAlt N 1 0 ([M]) (gi, mi, mask)).1.length t := by
  have hns := recAlt_fst N 1 0 ([M]) gi mi mask
  rw [hall, List.length_range] at hns
  rw [recAlt_snd N M x hx gi mi mask fun h hh => ⟨(hih h hh).1, (hih h hh).2.1⟩, hns, hall,
    List.length_range]
  refine ⟨mi.ihs.map (fun h => .app (.bvar (mi.fields.length + 1))
    (fieldT (List.range mi.fields.length) 0 h.field)), ?_, ?_⟩
  · congr 2
    apply List.map_congr_left
    intro f hf
    have := List.mem_range.mp hf
    have hi : (List.range mi.fields.length).idxOf? f = some f := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simpa using this, by simp, fun j hj => ?_⟩
      simp [List.getElem_range]; omega
    simp [fieldT, hi]
  · intro t ht
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
    have hk := (hih h hh).2.2
    rw [hall] at hk
    have := List.mem_range.mp hk
    have hi : (List.range mi.fields.length).idxOf? h.field = some h.field := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simpa using this, by simp, fun j hj => ?_⟩
      simp [List.getElem_range]; omega
    have e : fieldT (List.range mi.fields.length) 0 h.field =
        .bvar ((List.range mi.fields.length).length - 1 - h.field) := by simp [fieldT, hi]
    rw [e, List.length_range]
    exact .ih h.field this

end NaturalModel.EraseSim3
