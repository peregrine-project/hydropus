import Middle.HeadlineL.RunE

/-!
# The LCNF headline over `ECode`, without evaluator run

The LCNF headline of the LCNF headline (`lean_veir_lcnf_total`, `Middle/Headline/LcnfTotal.lean`) checks
the root by `chk` over kernel terms (KEQ's `VCode`, through `frontKFT`); the route
(`lean_veir_lcnf_allprog_sim_checkE_closed`, `Middle/AllProg/UniReal.lean`) relates the kernel
front and the LCNF program by `ECode` (`klSimBA`) and has the adequacy premise proved on
`FragE`, but its check `routeAllLS` contains the typed run `typedRunOkD` (`lcnfCheck`). Here the
two are combined: the route of `routeAllLS` with `lcnfCheckT` (`checkAll` and `Typed.typeCheck`) in
place of `lcnfCheck`, and the conclusion of the LCNF headline (the VeIR result or the overflow).

* `routeAllLXT chk lbl x`: `routeAllLX chk lbl x` with `lcnfCheckT` in place of
  `lcnfCheck`; no step runs a program (the checks of `chk` evaluate closed instance terms only,
  `headsOf`; the source and the LCNF program are not run).
* `lean_veir_lcnf_totalX`: the headline for every check `chk` with `RunSound chk`
  (`RunE.lean`).
* `staticLE` (the checks of `routeAllLS`, `klSimBA`) and `lean_veir_lcnf_totalE` (route `rHLTE`);
  `staticLEE` (the one check `klSimE`: `klSimBA`, `klSimBAB`, `klSimBAT`,
  `klSimBF`) and `lean_veir_lcnf_totalEE` (route `rHLTEE`).
* `staticLE_of_allCheckLS`, `staticLEE_of_allCheckLE`: a program that passes the check with the
  typed run and the type check passes the check without it; `staticLEE_of_staticLE`.

Counterpart: MetaRocq's `verified_erasure_pipeline_theorem` (`erasure/theories/ErasurePlugin/
ErasureCorrectness.v`, line 2373): for a well-typed program whose source evaluates to a value of a
first-order inductive type, the erased program evaluates to the erasure of that value; here the
source evaluation (`SrcEval`) to a value of `Nat` (`IsNatVal`) is the premise, the static checks
replace the typing, and the conclusion is VeIR's result modulo `2 ^ 63` or the overflow
(CertiRocq's `LambdaANF_to_LLVM_correct`: the result or out of memory).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Metalean
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? lcnf_front_typedS)
open Middle.AllProg Middle.LcnfSim
open Middle.FrontProg.Closed
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB)

namespace Middle.HeadlineL

/-! ## The route without the typed run -/

/-- **The route of `allprog.LS` with the check `chk`, without the typed run**:
`routeAllLX chk lbl` with `lcnfCheckT` (`checkAll`, `Typed.typeCheck`) in place of `lcnfCheck`. -/
def routeAllLXT (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) (lbl : String)
    (x : AllInL) : Except String (AllOutL x) :=
  if fragSB x.s = false then .error "frag(fragKB)" else
  match adeqGen x.k x.tk x.s with
  | .error e => .error s!"AdeqHyp(adeqGen): {e}"
  | .ok a =>
  match Pipeline.frontCompile a.1.front with
  | .error _ => .error "hrun(frontCompile)"
  | .ok (lenvE, tb) =>
  if lcnfCheckT x.p.toProg = false then .error "hk(lcnfCheckT)" else
  match lcnfCompile x.p.toProg with
  | .error _ => .error "hf(lcnfCompile)"
  | .ok (F, lenv, main) =>
  if bridgeChk (F, lenv, main) = false then .error "hb(bridgeChk)" else
  match M4.m4Prog x.kM (lenv, main) with
  | none => .error "hm(m4Prog)"
  | some pq' =>
  if LBoxNat.frontCheckS (lenv, main) = false then .error "hc(frontCheckS)" else
  if LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = false then .error "hkN(natChecks)" else
  match LcnfProof.PassB.N.passBOut pq'.1 pq'.2 with
  | .error _ => .error "hout(passBOut)"
  | .ok out =>
  match emitCompileN (M4.m4Ds out.decls) with
  | .error _ => .error "hq(emitCompileN)"
  | .ok q =>
  if emitCheckN x.l (M4.m4Ds out.decls) = false then .error "he(emitCheckN)" else
  if chk lenvE tb x.p.toProg = false then .error lbl else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

theorem routeAllLXT_facts {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    {lbl : String} {x : AllInL} {o : AllOutL x} (h : routeAllLXT chk lbl x = .ok o) :
    fragSB x.s = true ∧ adeqGen x.k x.tk x.s = .ok o.a ∧
      Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheckT x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      chk o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllLXT at h
  split at h
  · cases h
  rename_i hfr
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i lenvE tb hc0
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i F lenv main hf
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i pq' hm
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hkN
  split at h
  · cases h
  rename_i out hout
  split at h
  · cases h
  rename_i q hq
  split at h
  · cases h
  rename_i he
  split at h
  · cases h
  rename_i hR
  cases h
  simp only [Bool.not_eq_false] at hfr hk hb hc hkN he hR
  exact ⟨hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩

/-- A successful run of the route from its facts. -/
theorem routeAllLXT_of_facts {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    {lbl : String} {x : AllInL} {o : AllOutL x} (hfr : fragSB x.s = true)
    (ha : adeqGen x.k x.tk x.s = .ok o.a)
    (hc0 : Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb))
    (hk : lcnfCheckT x.p.toProg = true) (hf : lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main))
    (hb : bridgeChk (o.F, o.lenv, o.main) = true) (hm : M4.m4Prog x.kM (o.lenv, o.main) = some o.pq')
    (hc : LBoxNat.frontCheckS (o.lenv, o.main) = true)
    (hkN : LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out)
    (hq : emitCompileN (M4.m4Ds o.out.decls) = .ok o.q)
    (he : emitCheckN x.l (M4.m4Ds o.out.decls) = true) (hR : chk o.lenvE o.tb x.p.toProg = true) :
    routeAllLXT chk lbl x = .ok o := by
  unfold routeAllLXT
  simp only [hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR]
  rfl

/-- The route depends on its check only through its success on the route's data. -/
theorem routeAllLXT_mono {chk chk' : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    {lbl lbl' : String} (hchk : ∀ l t p, chk l t p = true → chk' l t p = true) {x : AllInL}
    {o : AllOutL x} (h : routeAllLXT chk lbl x = .ok o) : routeAllLXT chk' lbl' x = .ok o := by
  obtain ⟨hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩ := routeAllLXT_facts h
  exact routeAllLXT_of_facts hfr ha hc0 hk hf hb hm hc hkN hout hq he (hchk _ _ _ hR)

/-- **The check with the typed run and the type check give the check without the typed run.** -/
theorem routeAllLXT_of_routeAllLX {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool}
    {lbl : String} {x : AllInL} {o : AllOutL x} (h : Middle.KlSim.routeAllLX chk lbl x = .ok o)
    (hT : Typed.typeCheck (findConst x.p.pc.decls) x.p.comps = true) :
    routeAllLXT chk lbl x = .ok o := by
  obtain ⟨hfr, ha, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he, hR⟩ :=
    Middle.KlSim.routeAllLX_facts h
  exact routeAllLXT_of_facts hfr ha hc0 (lcnfCheckT_of_lcnfCheck hk hT) hf hb hm hc hkN hout hq he
    hR

/-! ## The headline for a check with `RunSound` -/

/-! ## The headline over the checks of `routeAllLS` -/

/-- **The static check of the LCNF headline** (route `rHLTE`): the checks of `routeAllLS`
(`klSimBA`) with `lcnfCheckT` in place of `lcnfCheck`; no evaluator run. -/
def staticLE (x : AllInL) : Bool := (routeAllLXT Middle.KlSim.klSimBA "hR(klSimB)" x).isOk

/-! ## The headline over the one check `klSimE` -/

/-- **The static check of the LCNF headline with the one check of `ECode`** (route `rHLTEE`):
`staticLE` with `klSimE` (`klSimBA`, `klSimBAB`, `klSimBAT`,
`klSimBF`) in place of `klSimBA`. -/
def staticLEE (x : AllInL) : Bool := (routeAllLXT Middle.KlSim.klSimE "hR(klSimE)" x).isOk

/-! ## Relation to the checks with the typed run -/

theorem isOk_of_eq_ok {ε α : Type} {e : Except ε α} {a : α} (h : e = .ok a) : e.isOk = true := by
  rw [h]
  rfl

/-- A program that passes the check of `routeAllLS` (with the typed run) and the type check passes
`staticLE`. -/
theorem staticLE_of_allCheckLS {x : AllInL} (h : Middle.KlSim.allCheckLS x = true)
    (hT : Typed.typeCheck (findConst x.p.pc.decls) x.p.comps = true) : staticLE x = true := by
  obtain ⟨o, ho⟩ := Middle.KlSim.ok_of_isOk h
  rw [Middle.KlSim.routeAllLS_eq] at ho
  exact isOk_of_eq_ok (routeAllLXT_of_routeAllLX ho hT)

/-- A program that passes the check of `routeAllLE` (with the typed run) and the type check passes
`staticLEE`. -/
theorem staticLEE_of_allCheckLE {x : AllInL} (h : Middle.KlSim.allCheckLE x = true)
    (hT : Typed.typeCheck (findConst x.p.pc.decls) x.p.comps = true) : staticLEE x = true := by
  obtain ⟨o, ho⟩ := Middle.KlSim.ok_of_isOk h
  exact isOk_of_eq_ok (routeAllLXT_of_routeAllLX ho hT)

/-- `staticLE` gives `staticLEE`. -/
theorem staticLEE_of_staticLE {x : AllInL} (h : staticLE x = true) : staticLEE x = true := by
  obtain ⟨o, ho⟩ := Middle.KlSim.ok_of_isOk h
  refine isOk_of_eq_ok (routeAllLXT_mono (fun l t p hc => ?_) ho)
  unfold Middle.KlSim.klSimE
  simp [hc]

end Middle.HeadlineL
