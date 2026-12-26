import EraseProof.Machine.CasesProjProp

/-!
# The simulation for machine naturals: `casesOn` on a proof

`ErasesM.cases_inv`: inversion of the erasure of a `casesOn` spine of an inductive other than `Nat`.
`simM_casesProof`: the case `SrcEvalM.casesProof` of the simulation. The `casesOn` is reduced at
erasure time (`CasesReduced.of_evidentZero`), so its erasure is `□` or the erased alternative
applied to no field (`ErasesM.casesReduced`). Counterpart: MetaRocq's `eval_iota_sing`
(`erasure/theories/EWcbvEval.v:162`), applied at erasure time.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a recognized `casesOn` spine** of an inductive other than `Nat`, with at least
its arity (`Erases.cases_inv`). -/
theorem ErasesM.cases_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {iv : InductiveVal}
    {us : List Level} {as : List Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv)
    (hnN : iv.name ≠ ``Nat) (hle : casesArity iv ≤ as.length)
    (h : ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
    (∃ pre maj alts extra iid maj' brs extra', as = pre ++ [maj] ++ alts ++ extra ∧
      ¬ CasesReduced iv us ∧ Subsingleton E B iv.name ∧ IndIdOf σ iv.name = some iid ∧
      pre.length = casesMajor iv ∧ alts.length = iv.ctors.length ∧
      ErasesM E B lps σ Γ Δ maj maj' ∧ brs.length = alts.length ∧
      (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAltM E B lps σ Γ Δ k alt br) ∧
      extra.length = extra'.length ∧
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesM E B lps σ Γ Δ a a') ∧
      tb = mkApps (.case (iid, iv.numParams) maj' brs) extra') ∨
    (∃ pre maj alt extra cn cv alt' extra', as = pre ++ [maj] ++ [alt] ++ extra ∧
      FieldsErasable E B iv.name ∧ iv.ctors = [cn] ∧ findDecl σ.decls cn = some (.ctorInfo cv) ∧
      (indexFields cv.numParams cv.type).all (·.isNone) = true ∧ pre.length = casesMajor iv ∧
      ErasesM E B lps σ Γ Δ alt alt' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesM E B lps σ Γ Δ a a') ∧
      tb = mkApps alt' (List.replicate cv.numFields .box ++ extra')) := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hc
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq | ctor hq =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hq] at hd; cases hd
  | cases hco _ hnr hss hid hpre halts hm hbrs hcf halt hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, hnr, hss, hid, hpre, halts, hm, hbrs, hcf, halt,
      hlex, hext, rfl⟩)
  | casesReduced hco hfe hcs hcv hidx hpre ha hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, hfe, hcs, hcv, hidx, hpre, ha, hlex, hext, rfl⟩)
  | casesNat hco hnat =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hc] at hco
    cases hco
    exact absurd hnat hnN
  | app hns => exact absurd ⟨c, us, hfn, .inr (.inl (by rw [hc]; rfl))⟩ hns
  | const _ hsa =>
    cases hfn
    rw [SimCases.specialArity_casesOn hc] at hsa
    cases hsa
  | fixVar | constFix | natZero =>
    obtain ⟨rfl, -, rfl⟩ := SrcDefeq.spine_const hx
    simp only [casesArity, casesMajor, List.length_nil] at hle
    omega
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    rw [hcv] at hd; cases hd
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    rw [SimCases.specialArity_casesOn hc] at har
    cases har
    omega
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- **`casesOn` on a neutral proof** (`SrcEvalM.casesProof`). -/
theorem simM_casesProof (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name} {us vs : List Level}
    {iv : InductiveVal} {as ps : List Lean.Expr} {m mv alt v st : Lean.Expr} {l : Level} {cn : Name}
    {cv : ConstructorVal}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m mv)
    (hat : AtomSpine σ mv)
    (hl : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hst : σ.spineType? mv = some st) (hps : ps.length = cv.numParams)
    (hpi : piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st)
    (halt : as[casesMajor iv + 1]? = some alt) (hv : SrcEvalM σ (SrcConv E B lps) alt v)
    (_ihm : SimM E B lps σ lenv m mv) (ihalt : SimM E B lps σ lenv alt v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt hv
  have hnN : iv.name ≠ ``Nat := by
    intro hN
    have := (H.natCases c iv hcs hN).ctors
    rw [hcn] at this
    simp at this
  rcases ErasesM.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt', extra, cn', cv', altb, extra', rfl, -, hcn', hcv', -, hpre, haltb, hlex, -, rfl⟩
  · exact simM_box H sr hsrc hbx
  · exact absurd (CasesReduced.of_evidentZero hl hz hcn) hnr
  rw [hcn] at hcn'
  cases hcn'
  rw [hcv] at hcv'
  cases hcv'
  have hex : extra = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, hpre, casesArity, hcn, List.length_cons,
      List.length_nil] at hlen
    omega
  subst hex
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
  have halt' : alt' = alt := by
    have := SimInd.get_alt pre ([alt'] : List Lean.Expr) List.nil maj (j := 0) (by simp)
    rw [hpre, Nat.add_zero] at this
    rw [this] at halt
    simpa using halt
  subst halt'
  obtain ⟨a₀, A, ha₀, hA⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
  rw [hnf] at hdeps ⊢
  exact ihalt ha₀ ⟨A, hA⟩ haltb hdeps

end EraseProof.Machine
