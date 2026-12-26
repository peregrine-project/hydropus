import EraseProof.Machine.AppCong
import EraseProof.Machine.Beta
import EraseProof.Machine.CasesCtor
import EraseProof.Machine.CasesNat
import EraseProof.Machine.CasesProj
import EraseProof.Machine.CasesProjProp
import EraseProof.Machine.CasesProof
import EraseProof.Machine.CasesQuot
import EraseProof.Machine.CasesSpine
import EraseProof.Machine.Delta
import EraseProof.Machine.DeltaRec
import EraseProof.Machine.Deps
import EraseProof.Machine.Zeta
import EraseProof.Machine.SimMACases
import EraseProof.Machine.SimMACases2
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases

/-!
# Further cases of the simulation over `SrcEvalMA`

One theorem for each of the rules `delta`, `ctor`, `projProp`, `quotMk`, `casesLitZero`,
`casesProof`, `eta` and `deltaRec`, and for the kernel operations of arity one and two. They are
named after the rule (`simM_deltaA` for `delta`); each shows `SimM` for the conclusion of the rule from `SimM` for its
premises, under `MachineEnv` and subject reduction `SubjRedMA` (`SimMACases.lean`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq
open EraseProof.Partial EraseProof.SimRecPre
open Metalean InstPre RelInst

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}
variable {C : Lean.Expr → Lean.Expr → Prop}

/-- **δ** (`SrcEvalMA.delta`). -/
theorem simM_deltaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hinj : KernameInj σ.decls) {c : Name} {us : List Level} {ci : ConstantInfo}
    {body v : Lean.Expr} (hk : kernelOp? c = none) (hu : σ.unfold? c = some (ci, body))
    (hb : SrcEvalMA σ (SrcConv E B lps) (Pure.instLevels ci.levelParams us body) v)
    (ih : SimM E B lps σ lenv (Pure.instLevels ci.levelParams us body) v) :
    SimM E B lps σ lenv (.const c us) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hev : SrcEvalMA σ (SrcConv E B lps) (.const c us) v := .delta hk hu hb
  obtain ⟨b', hb', hred⟩ := ProgEnv.unfold henv hsub hu he
  have hd := WHRed.defeq hE hred hok ht
  obtain ⟨hfd, hax, -, hrp⟩ := SimCases.unfold?_spec hu
  obtain ⟨dv, η, ls, rfl, rfl, -, hls, hval, -⟩ := henv.unfold_delta hsub hu he
  rcases const_invM H (fun _ => rfl) hu her with rfl | ⟨rfl, hbx⟩
  · generalize hk' : toKername c = kn at hdeps
    cases hdeps with
    | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hfd]; rfl) (by rw [hfd₂]; rfl) hk'
      rw [hfd] at hfd₂
      cases hfd₂
      simp only [ErasesDeclMR, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, -, b'', hcb, herb⟩ | ⟨-, pre, -, -, -, hpre, -⟩
      · rw [hax] at hax'; cases hax'
      · obtain ⟨res, hres, hevres, hnum⟩ := ih hb' ⟨_, hd.right⟩
          (ErasesMR.instLevels H henv hE hsub hls hval herb) (hbody b'' hcb)
        exact ⟨res, hres, .delta hl hcb hevres, hnum⟩
      · rw [hrp] at hpre; cases hpre
    | natRec hl =>
      obtain ⟨rv, hrv⟩ := H.natRecKn c _ hfd hk'
      cases hrv
  · exact simM_boxA H sr hev hbx

/-- **A constructor value** (`SrcEvalMA.ctor`). -/
theorem simM_ctorA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) {c : Name} {us : List Level} {cv : ConstructorVal}
    {as vs : List Lean.Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnN : cv.induct ≠ ``Nat)
    (hlen : as.length = cv.numParams + cv.numFields) (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v →
      SrcEvalMA σ (SrcConv E B lps) a v)
    (ih : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SimM E B lps σ lenv a v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray)
      (mkAppN (.const c us) vs.toArray) := .ctor hc hnN hlen hlen' hev
  have hnl : ∀ x, mkAppN (Lean.Expr.const c us) vs.toArray ≠ .lit (.natVal x) := fun x h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  rcases ErasesMR.ctor_inv H hc hnN (by omega) (fun _ => rfl) her with ⟨rfl, hbx⟩ |
    ⟨iid, as', hnp, hid, rfl, hlen'', hall⟩
  · exact simM_boxA H sr hsrc hbx
  obtain ⟨ι, η, s, k, o, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl he
  have htyped := SrcDefeq.satTr_ctor_typed hmo hsat ht
  obtain ⟨hd0, hdargs⟩ := ErasesDepsMR.mkApps_iff.1 hdeps
  have hind := depsM_construct hbinj hid hd0
  obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, -⟩ := SimInd.lookupCtor_of henv hsub hc hid hind
  have hstep : ∀ i, i < as.length → ∃ y, ∀ a v a', as[i]? = some a → vs[i]? = some v →
      as'[i]? = some a' → ErasesMR E B lps σ .nil List.nil v y ∧
        LBEvalS RNatS defaultFlags lenv a' y := by
    intro i hi
    have ha : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    have ha' : as'[i]? = some as'[i] := List.getElem?_eq_getElem (by omega)
    have hb' : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨A, hA⟩ := htyped _ (List.getElem_mem _)
    obtain ⟨y, hy, hey, -⟩ := ih i _ _ ha hv (hargs i _ _ ha hb') ⟨A, hA⟩ (hall i _ _ ha ha')
      (hdargs _ (List.getElem_mem _))
    refine ⟨y, fun a v a' h1 h2 h3 => ?_⟩
    rw [ha] at h1; rw [hv] at h2; rw [ha'] at h3
    cases h1; cases h2; cases h3
    exact ⟨hy, hey⟩
  obtain ⟨ys, hys, hysR⟩ := SimInd.choose_list hstep
  have hget : ∀ (i : Nat) y, ys[i]? = some y → ∃ v a', vs[i]? = some v ∧ as'[i]? = some a' ∧
      ErasesMR E B lps σ .nil List.nil v y ∧ LBEvalS RNatS defaultFlags lenv a' y := by
    intro i y hy
    have hi : i < as.length := by rw [← hys]; exact (List.getElem?_eq_some_iff.mp hy).1
    exact ⟨vs[i], as'[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      hysR i y hy _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))⟩
  refine ⟨mkApps (.construct iid cv.cidx List.nil) ys, .ctor hc hnN hnp hid (by omega) (by omega) ?_,
    evalS_construct hlk as' ys (by omega) (by omega) ?_, fun x hx => absurd hx (hnl x)⟩
  · intro i v y hv hy
    obtain ⟨v', a', hv', -, hvy, -⟩ := hget i y hy
    rw [hv] at hv'; cases hv'
    exact hvy
  · intro i a' y ha' hy
    obtain ⟨v', a'', -, ha'', -, hey⟩ := hget i y hy
    rw [ha'] at ha''; cases ha''
    exact hey

/-- **The projection of a neutral proof** (`SrcEvalMA.projProp`). -/
theorem simM_projPropA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) {S : Name} {i : Nat} {e m : Lean.Expr}
    (hS : σ.propInd S = true) (hm : SrcEvalMA σ (SrcConv E B lps) e m)
    (hv : AtomSpine σ m ∨ PropProj σ m) (ih : SimM E B lps σ lenv e m) :
    SimM E B lps σ lenv (.proj S i e) (.proj S i m) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (.proj S i e) (.proj S i m) := .projProp hS hm hv
  rcases ErasesMR.proj_inv her with ⟨rfl, hbx⟩ | ⟨iid, iv, e', -, hid, hiv, -, he', rfl⟩
  · exact simM_boxA H sr hsrc hbx
  obtain ⟨e₀, M, he₀, hM⟩ := SimInd.trM_proj_major he ht
  cases hdeps with
  | proj hidT hindT hde =>
  have hindS : ErasesInd E B σ lenv S := by
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT; exact hindT
  obtain ⟨mb, hmb, hevmb, -⟩ := ih he₀ ⟨M, hM⟩ he' hde
  have hmb0 : mb = .box := hv.elim (fun h => atomSpine_boxM H h hmb hevmb)
    (fun h => propProj_boxM h hmb hevmb)
  subst hmb0
  have hP := PropInductive.of_propInd henv hE hsub hS
  obtain ⟨b, hb, hbP⟩ := SimInd.indIsPropAndPars_of hid hindS hiv
  obtain rfl : b = true := hbP.mpr hP
  obtain ⟨w, hw, hdw⟩ := sr he ht hsrc
  have hpp : PropProj σ (.proj S i m) := hv.elim (.proj hS) (.projProj hS)
  exact ⟨.box, .box (ErasableS.propProj henv hE hsub hpp hw hdw.right),
    .projProp (p := ⟨iid, iv.numParams, i⟩) rfl hevmb hb, fun x hx => by cases hx⟩

/-- **`Quot.mk α r a`** (`SrcEvalMA.quotMk`). -/
theorem simM_quotMkA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {qv : QuotVal} {α r a a' : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor)
    (ha : SrcEvalMA σ (SrcConv E B lps) a a') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
      (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hev : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
      (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray) := .quotMk hc hk ha
  have hnl : ∀ x, mkAppN (Lean.Expr.const c us) ([α, r, a'] : List Lean.Expr).toArray ≠
      .lit (.natVal x) := fun x h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  rcases ErasesMR.quot_inv H hc (by rw [hk]; rfl) (by simp) her with ⟨rfl, hbx⟩ |
    ⟨_, _, a₁, extra, a'', extra', -, hl₁, ha'', hlex, -, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hk₂, -⟩
  · exact simM_boxA H sr hev hbx
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₁
    obtain ⟨-, -, rfl, rfl⟩ := hl₁
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
    obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hk] at hB
    simp only [quotKindOf] at hB
    obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
    cases hsat with
    | quotEta _ hlt => simp [quotArity] at hlen hlt; omega
    | @quotMk _ α₀ r₀ a₀ rest _ u hu =>
    obtain rfl : rest = List.nil := by simpa using hlen
    have ha₀ : TrM E B lps .nil List.nil a a₀ := hargs 2 a a₀ rfl rfl
    have ht' : E[.nil] ⊢ Metalean.Expr.quotMk η u α₀ r₀ a₀ : T := ht
    obtain ⟨_, _, _, -, -, haT, -⟩ := ht'.quotMk_prem
    obtain ⟨vb, hvb, hevb, -⟩ := iha ha₀ ⟨_, haT.right⟩ ha'' hdeps
    exact ⟨vb, .quotMk (extra := List.nil) (extra' := List.nil) hc hk hvb rfl
      (fun _ _ _ h => by simp at h), hevb, fun x hx => absurd hx (hnl x)⟩
  · rw [hk] at hk₂; cases hk₂

/-- **`Nat.casesOn` on `0`** (`SrcEvalMA.casesLitZero`). -/
theorem simM_casesLitZeroA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal 0)))
    (halt : as[casesMajor iv + 1]? = some alt) (hv : SrcEvalMA σ (SrcConv E B lps) alt v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal 0))) (iha : SimM E B lps σ lenv alt v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitZero hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  obtain ⟨z₀, Z, hz₀, hZ⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
  rcases ErasesMR.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, hz, -⟩
  · exact simM_boxA H sr hsrc hbx
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨hdd, hdz, -⟩ := deps_casesNatT hdeps
    obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
    rw [hnum 0 rfl] at hevm
    obtain ⟨vb, hvb, hevz, hnumv⟩ := iha hz₀ ⟨Z, hZ⟩ hz hdz
    exact ⟨vb, hvb, evalS_casesNat_zero H.cases hevm hevz, hnumv⟩

/-- **`casesOn` on a neutral proof** (`SrcEvalMA.casesProof`). -/
theorem simM_casesProofA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name} {us vs : List Level}
    {iv : InductiveVal} {as ps : List Lean.Expr} {m mv alt v st : Lean.Expr} {l : Level} {cn : Name}
    {cv : ConstructorVal}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hat : AtomSpine σ mv)
    (hl : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hst : σ.spineType? mv = some st) (hps : ps.length = cv.numParams)
    (hpi : piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st)
    (halt : as[casesMajor iv + 1]? = some alt) (hv : SrcEvalMA σ (SrcConv E B lps) alt v)
    (_ihm : SimM E B lps σ lenv m mv) (ihalt : SimM E B lps σ lenv alt v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesProof hcs hlen hm hmv hat hl hz hcn hcv hnf hst hps hpi halt hv
  have hnN : iv.name ≠ ``Nat := by
    intro hN
    have := (H.natCases c iv hcs hN).ctors
    rw [hcn] at this
    simp at this
  rcases ErasesMR.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt', extra, cn', cv', altb, extra', rfl, -, hcn', hcv', -, hpre, haltb, hlex, -, rfl⟩
  · exact simM_boxA H sr hsrc hbx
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

/-- **A short spine** (`SrcEvalMA.eta`) whose head is not the recursor of `Nat`. -/
theorem simM_etaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (heta : σ.etaSpine? c us as = some e')
    (hnr : ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
  intro t tb _ _ her _
  obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
  rcases ErasesMR.eta_inv_nr H (findFix_nil (ζ := ζ) (lps := lps)) heta hnr her with ⟨rfl, hbx⟩ | h
  · exact simM_boxA H sr (.eta heta) hbx
  · exact ⟨tb, h, .atom (lam_erasesM_atom h), fun _ hx => by cases hx⟩

/-- The `deltaRec` case of the simulation: a definition erased through its compiled
pre-definition, applied to as many arguments as the pre-definition has leading λs. The spine
erases to `□` after an erasable prefix (then the spine and its value are erasable), or to the
erasure of the constant applied to erasures of the arguments: the λ□ constant, whose declaration
is the fixpoint of `ErasesDeclMR`, instantiated at the constant's levels (`ErasesMR.instL_gen`), or
the fixpoint itself (`ErasesMR.constFix`); `unfold_simM` unfolds it. The pre-definition's
application has a typed translation by the conversion premise. Reference: the `eval_fix` case of
MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:579`). -/
theorem simM_deltaRecA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls) {c : Name} {ci : ConstantInfo}
    {us : List Level} {pre v : Lean.Expr} {as vs : List Lean.Expr}
    (hk : kernelOp? c = none) (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false) (hax : σ.axiomatized ci = false)
    (hrp : σ.recPre? ci = some pre) (hpos : 0 < lamArity pre) (hlen : as.length = lamArity pre)
    (hlen' : as.length = vs.length)
    (hev : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEvalMA σ (SrcConv E B lps) a w)
    (hconv : SrcConv E B lps (mkAppN (.const c us) vs.toArray)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray))
    (hb : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SimM E B lps σ lenv a w)
    (ihb : SimM E B lps σ lenv (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hk0 : c ≠ ``Nat.add ∧ c ≠ ``Nat.shiftLeft :=
    ⟨(by rintro rfl; rw [kernelOp_add] at hk; cases hk),
      (by rintro rfl; rw [kernelOp_shiftLeft] at hk; cases hk)⟩
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci <;> first | exact ⟨_, rfl⟩ | cases hdef
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  have hns : ¬ SpecialHead B (.const c us) := fun ⟨_, _, _, hfn, hb', hs⟩ => by
    cases hfn; rw [hB] at hb'; cases hb'; cases hs
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .deltaRec hk hc hdef hco hat hax hrp hpos hlen hlen' hev hconv hb
  have hne : as ≠ [] := fun h => by subst h; simp at hlen; omega
  obtain ⟨⟨th, hth⟩, hargs⟩ := spine_tr hE hns as he ht
  -- every erasure of an argument evaluates to an erasure of its value
  have harg : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w →
      ErasesMR E B lps σ .nil List.nil a a' → ErasesDepsMR E B σ lenv a' →
      ∃ z, ErasesMR E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z := by
    intro i a w a' ha hw hea hda
    obtain ⟨a₀, A, ha₀, hA⟩ := hargs i a ha
    obtain ⟨z, hz, hevz, -⟩ := ih i a w ha hw ha₀ ⟨A, hA⟩ hea hda
    exact ⟨z, hz, hevz⟩
  rcases spine_invM H hc hco hrp as her with ⟨hd, as'', rfl, hnb, hhd, hall⟩ |
    ⟨k, as'', hk, rfl, hpe, hall⟩
  · obtain ⟨hdh, hdas⟩ := ErasesDepsMR.mkApps_iff.1 hdeps
    -- the typed translation of the pre-definition's application
    have hS : List.Forall₂ (SrcDefeq.Sound E B lps) as vs :=
      CasesWhred.forall₂_of_getElem? hlen' fun i a w h1 h2 => by
        intro t T he ht
        exact sr he ht (hev i a w h1 h2)
    obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.apps_sound hE hS hns (fun he ht => ⟨_, he, ht⟩) he ht
    obtain ⟨t₃, ht₃, hd₃⟩ := hconv ht₂ hd₂.right
    have hlen'' : as.length = as''.length := hall.length_eq
    have harg' : ∀ (i : Nat) a w a', as[i]? = some a → vs[i]? = some w → as''[i]? = some a' →
        ∃ z, ErasesMR E B lps σ .nil List.nil w z ∧ LBEvalS RNatS defaultFlags lenv a' z :=
      fun i a w a' ha hw ha' => harg i a w a' ha hw (forall₂_getElem? hall i a a' ha ha')
        (hdas a' (List.mem_of_getElem? ha'))
    rcases head_invM H hc hco hrp hhd with ⟨rfl, -⟩ | rfl | ⟨x, b, t₁, rfl, hca, hp, ht₁, hbody, hcl, hfv⟩
    · exact absurd rfl hnb
    · -- the λ□ constant: its declaration is the fixpoint, at the definition's level parameters
      generalize hk : toKername c = kn at hdh
      cases hdh with
      | natRec =>
        obtain ⟨rv, hrv⟩ := H.natRecKn c _ hc hk
        cases hrv
      | @const c' ci' cb hfd₂ hl hdecl hbody =>
      cases hinj c c' (by rw [hc]; rfl) (by rw [hfd₂]; rfl) hk
      rw [hc] at hfd₂
      cases hfd₂
      simp only [ErasesDeclMR, ConstantInfo.value?] at hdecl
      rcases hdecl with ⟨hax', -⟩ | ⟨-, hrp', -⟩ |
        ⟨-, pre', x, b₀, t₀, hrp', hcb, hca, hp, ht₀, hb₀, hcl, hfv⟩
      · rw [hax] at hax'; cases hax'
      · rw [hrp] at hrp'; cases hrp'
      rw [hrp] at hrp'; cases hrp'
      obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB hth
      obtain ⟨p, hpT⟩ := hp
      have hnd : d.levelParams.Nodup :=
        henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
      have hlu : us.length = d.levelParams.length :=
        RelLevels.TrM.lvlOK henv hE hsub hth _ hc (.inr (.inl ⟨_, rfl⟩))
      have hname : (ConstantInfo.defnInfo d).name = c := (findDecl_eq_some hc).2
      rw [hname] at hca ht₀ hcb
      obtain ⟨t₀', rfl⟩ : ∃ t₀' : Metalean.Expr ζ d.levelParams.length 0, t₀' = t₀ := ⟨t₀, rfl⟩
      have ht₁ : TrM E B lps .nil List.nil (.const c us) (t₀'{ls}) := by
        have := TrM.instL hls ht₀
        simpa [MLCtx.instL, Pure.instLevels, ConstantInfo.levelParams, ConstantInfo.toConstantVal,
          map_param_instLevel hnd hlu] using this
      have hb₁ := ErasesMR.instL_gen H henv hE hsub hls hb₀
        (RelLevels.TrM.lvlOK henv hE hsub hpT)
      have hb₁' : ErasesMR E B lps σ .nil ([(some x, .vfix (t₀'{ls}))] : MLCtx ζ lps.length 0)
          (Pure.instLevels d.levelParams us pre) b₀ := hb₁
      exact unfold_simM H henv hE hsub hc hk0 hco hat hax hrp hpos hca ⟨p, hpT⟩ ht₁ hb₁'
        hcl hfv (.delta hl hcb (.atom rfl)) (hbody _ hcb) hne hlen' hlen'' harg' hdas ht₃
        hd₃.right ihb
    · exact unfold_simM H henv hE hsub hc hk0 hco hat hax hrp hpos hca hp ht₁ hbody hcl hfv (.atom rfl)
        hdh hne hlen' hlen'' harg' hdas ht₃ hd₃.right ihb
  · -- `□` after an erasable prefix: the spine is erasable, and so is its value
    have hwhole : ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray) := by
      have h := erasable_spine hE (f := mkAppN (.const c us) (as.take k).toArray)
        (fun l => by rw [mkAppN_mkAppN]; exact spine_not_special hns _) hpe (as.drop k)
        (t := t) (T := T) (by rw [mkAppN_mkAppN, List.take_append_drop]; exact he) ht
      rwa [mkAppN_mkAppN, List.take_append_drop] at h
    have hdas := (ErasesDepsMR.mkApps_iff.1 hdeps).2
    have hEv := ErasableS.evalMA sr hsrc hwhole
    refine ⟨.box, .box hEv, evalS_box_spine _ ?_, fun k hk => ?_⟩
    swap
    · subst hk; exact absurd hEv (H.natNE _ (.lit k))
    intro a' ha'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
    have hj' : j < (as.drop k).length := by rw [hall.length_eq]; exact hj
    have ha : as[k + j]? = some (as.drop k)[j] := by
      rw [← List.getElem?_drop]; exact List.getElem?_eq_getElem hj'
    have hkj : k + j < vs.length := by simp at hj'; omega
    have hw : vs[k + j]? = some vs[k + j] := List.getElem?_eq_getElem hkj
    obtain ⟨z, -, hz⟩ := harg (k + j) _ _ _ ha hw
      (forall₂_getElem? hall j _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj))
      (hdas _ ha')
    exact ⟨z, hz⟩



/-- **A unary operation of the kernel table** (`SrcEvalMA.kernelOp`, arity 1: `Nat.log2`). -/
theorem simM_kernelOp1A (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {a v : Lean.Expr} {x : Nat}
    (hk : kernelOp? c = some op) (har : op.ar = 1)
    (hev : SrcEvalMA σ (SrcConv E B lps) (.app (.const c us) a) v)
    (hres : resExprA σ c us ([x]) (op.f ([x])) = some v)
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app (.const c us) a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨c₀, a₀, -, ha₀, rfl, -, ⟨A₁, hA₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) he ht
  rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨g, y', g', a', he'', rfl, hg, ha⟩ | ⟨_, he'', -⟩
  · exact simM_boxA H sr hev hbx
  · cases he''
    cases hdeps with
    | app hdg hda =>
    rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he''', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk (by simp [har]))
    · cases he'''
    · obtain ⟨va, -, heva, hnuma⟩ := iha ha₀ ⟨A₁, hA₁⟩ ha hda
      rw [hnuma x rfl] at heva
      have hax := deps_table_ax H hk hdg
      obtain ⟨hv, hnum⟩ := erasesM_res H hB hres
      exact ⟨_, hv, evalS_kernelOp1 hk har hax heva, hnum⟩
  · cases he''

/-- **A binary operation of the kernel table** (`SrcEvalMA.kernelOp`, arity 2). -/
theorem simM_kernelOp2A (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {a b v : Lean.Expr} {x y : Nat}
    (hk : kernelOp? c = some op) (har : op.ar = 2)
    (hev : SrcEvalMA σ (SrcConv E B lps) (.app (.app (.const c us) a) b) v)
    (hres : resExprA σ c us ([x, y]) (op.f ([x, y])) = some v)
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) (ihb : SimM E B lps σ lenv b (.lit (.natVal y))) :
    SimM E B lps σ lenv (.app (.app (.const c us) a) b) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨f₀, b₀, hf₀, hb₀, rfl, ⟨F, hF⟩, ⟨B₁, hB₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) he ht
  obtain ⟨c₀, a₀, -, ha₀, rfl, -, ⟨A₁, hA₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) hf₀ hF
  rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨f, x', f', b', he', rfl, hf, hb⟩ | ⟨_, he', -⟩
  · exact simM_boxA H sr hev hbx
  · cases he'
    cases hdeps with
    | app hdf hdb =>
    rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hf with
      ⟨rfl, hbx⟩ | ⟨g, y', g', a', he'', rfl, hg, ha⟩ | ⟨_, he'', -⟩
    · exact absurd hbx (H.spineNE c us ([a] : List Lean.Expr) op hk (by simp [har]))
    · cases he''
      cases hdf with
      | app hdg hda =>
      rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
        ⟨rfl, hbx⟩ | ⟨_, _, _, _, he''', -⟩ | ⟨_, -, rfl⟩
      · exact absurd hbx (H.spineNE c us List.nil op hk (by simp [har]))
      · cases he'''
      · obtain ⟨va, -, heva, hnuma⟩ := iha ha₀ ⟨A₁, hA₁⟩ ha hda
        obtain ⟨vb, -, hevb, hnumb⟩ := ihb hb₀ ⟨B₁, hB₁⟩ hb hdb
        rw [hnuma x rfl] at heva
        rw [hnumb y rfl] at hevb
        have hax := deps_table_ax H hk hdg
        obtain ⟨hv, hnum⟩ := erasesM_res H hB hres
        exact ⟨_, hv, evalS_kernelOp2 hk har hax heva hevb, hnum⟩
    · cases he''
  · cases he'

end EraseProof.MachineMR
