import NaturalModel.EraseSim3.CasesOnAlt
import NaturalModel.EraseSim3.RecTop

/-!
# `erase_sim_casesTop` from the `Erases` facts of the major and the branch bodies

`erase_sim_casesTopE`: the induction hypotheses of `erase_sim_casesTop` are discharged by
the term lemma `erases_orelD`: for the major at the top level, for each branch body
under `lamCtx k` (alternatives that are `k ≥ 1` λs), through `halt_of_lams`.
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo} {σ : EvalEnv}

theorem letCtx_lamCtx {ℓ : Nat} : ∀ n, LetCtx (lamCtx (ζ := ζ) ℓ n)
  | 0 => fun p hp => by cases hp
  | n + 1 => by
    intro p hp
    simp only [lamCtx, MLCtx.pushLam, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · exact letCtx_lamCtx n q hq

theorem erase_sim_casesTopE (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hE : EpLift (recHeadEnc Ep₀ Fr)) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    (O : ErasesSim2Open E B lps σ lenv (recHeadEnc Ep₀ Fr) fl)
    (hcst : ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      ∃ w, LBEval fl lenv ((recHeadEnc Ep₀ Fr).cst η) w)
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
    (hME : Erases E B lps σ .nil List.nil maj maj' ∧
      (∀ k, HasConst k maj' → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) ∧
        ErasesDeps E B σ lenv maj' ∧ PBL lenv false maj' ∧ coreL maj' = true)
    (hnb : ∀ v, LBEval fl lenv maj' v → v ≠ .box)
    (hlb : brsL.length = brsF.length)
    (hlenB : ∀ (c' : Nat) (nsL : List BinderName) (bL : LBTerm) (nsF : List BinderName) (bF : LBTerm),
      brsL[c']? = some (nsL, bL) → brsF[c']? = some (nsF, bF) → nsL.length = nsF.length)
    (hAE : ∀ (c' : Nat) (nsL : List BinderName) (bL : LBTerm), brsL[c']? = some (nsL, bL) →
      0 < nsL.length ∧ ∃ (a body : Expr) (Γa : Metalean.Ctx ζ lps.length 0 nsL.length),
        altsE[c']? = some a ∧ peelLams nsL.length a = some body ∧
        Erases E B lps σ Γa (lamCtx lps.length nsL.length) body bL ∧
        (∀ k, HasConst k bL → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) ∧
        ErasesDeps E B σ lenv bL ∧ PBL lenv false bL ∧ coreL bL = true)
    {t : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil List.nil (mkAppN (.const c us) (pre ++ ([maj]) ++ altsE).toArray) t) :
    ∀ k, CR fl lenv k (.case (ind, pars) maj' brsL) (erG (recHeadEnc Ep₀ Fr) t) := by
  have hc := recHeadEnc_closed hc₀ Fr
  have term : ∀ {m : Nat} {Γ : Metalean.Ctx ζ lps.length 0 m} {a : Expr} {a' : LBTerm},
      Erases E B lps σ Γ (lamCtx lps.length m) a a' →
      (∀ k, HasConst k a' → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) → ErasesDeps E B σ lenv a' →
      PBL lenv false a' → coreL a' = true →
      ∀ Γ'' ta, TrM E B lps Γ'' (lamCtx lps.length m) a ta →
        ORelD fl lenv (recHeadEnc Ep₀ Fr) (lamCtx lps.length m) a' ta :=
    fun hEr hG hd hp hco Γ'' ta hta =>
      (erases_orelD hcl hfl hc hE henv hsub hinjB hdefs O false (fun h => by cases h) hcst hEr hG hd
        hp hco _ (letCtx_lamCtx _) rfl Γ'' ta hta (fun h => by cases h)).toD
  refine erase_sim_casesTop hcl hfl hc₀ henv hEp hci hd hdP hT hR hcT hB hord hns hni hnp hnm hnmin
    hRp hRi hj hnc hn hFr hF hnf hshape hpre haltsE ?_ hnb hlb ?_ ht
  · intro ta hta k
    have h := term (m := 0) hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2 _ ta hta
    have := h.2 k List.nil List.nil (sd_nil k)
    simpa [substl] using this
  · intro c' nsL bL nsF bF hL hR'
    obtain ⟨hk, a, body, Γa, ha, hpeel, hEr, hG, hdp, hpb, hco⟩ := hAE c' nsL bL hL
    have hl := hlenB c' nsL bL nsF bF hL hR'
    refine ⟨hl, fun a' ta ha' hta altV hv j' xs ys hxy hxl => ?_⟩
    · rw [ha] at ha'
      cases ha'
      exact halt_of_lams hc hcl hfl hk hpeel (fun m hm Γ' b' hb' => by
          subst hm
          exact term hEr hG hdp hpb hco Γ' b' hb') hta hv hxy (by rw [hl]; exact hxl)

end NaturalModel.EraseSim3
