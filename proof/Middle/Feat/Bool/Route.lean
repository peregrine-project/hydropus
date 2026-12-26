import Middle.KlSim.Composite
import LcnfProof.KlSim.Bool

/-!
# The LCNF route with the rules `caseB` and `iotaC`

* `klSimBool`: `klSimBN` (the LCNF comparison check with the `Nat` builtins) with `klCheckNBool` in place of
  `klCheckN`: the root is checked by `chkG` with the rules of the `Bool` rules (`iotaC`, `caseB` with the
  heads of the builtins with a `Bool` or `Decidable` result, `unKS`), under the constructor table
  `boolCnB`. `klSimBool_sound`: as `klSimBN_sound`.
* `klSimBAB`: `klSimBA`, else `klSimBool`.
* `routeAllLSB`, `allCheckLSB`, `lean_veir_lcnf_allprog_simB_check`: the route `routeAllLS` with
  `klSimBAB` (census cell `allprog.LSB`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? lcnf_front_typedS)
open Middle.AllProg Middle.LcnfSim
open Middle.FrontProg.Closed
open Middle.KlSim (pkN pkN_bin pkN_bool pkN_dec klSimBA klSimBA_sound)

namespace Middle.Feat.Bool

/-- **The the LCNF comparison check with `Nat` builtins and the rules of the `Bool` rules** (`klSimBN` with the plan
`mkPlanNBool` and the check `klCheckNBool`). -/
def klSimBool (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkN lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let pl := LcnfProof.KlSim.mkPlanNBool lenvE Q Middle.AllProg.natIndP' p.comps bs hs
    LcnfProof.KlSim.klFuel
  LcnfProof.KlSim.klCheckNBool pk lenvE Q Middle.AllProg.natIndP' pl.cn pl.cinv bs hs pl.es
    LcnfProof.KlSim.klFuel tb p.f

/-- **Soundness of `klSimBool`**, as `klSimBN_sound`. -/
theorem klSimBool_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBool lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n :=
  LcnfProof.KlSim.rootNat?_of_klCheckNBool (fun _ _ _ hk hop => pkN_bin hk hop)
    (fun _ _ _ hk hop => pkN_bool hk hop) (fun _ _ _ hk hop => pkN_dec hk hop) hk h hev

/-- `klSimBA`, else `klSimBool`. -/
def klSimBAB (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  klSimBA lenvE tb p || klSimBool lenvE tb p

theorem klSimBAB_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBAB lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n := by
  unfold klSimBAB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact klSimBA_sound hk h hev
  · exact klSimBool_sound hk h hev

/-- **The LCNF route with the simulation check and the rules of the `Bool` rules, as one computation**:
`routeAllLS` with `klSimBAB` (`klSimBA`, else `klSimBool`) in place of `klSimBA`. -/
def routeAllLSB (x : AllInL) : Except String (AllOutL x) :=
  if fragSB x.s = false then .error "frag(fragKB)" else
  match adeqGen x.k x.tk x.s with
  | .error e => .error s!"AdeqHyp(adeqGen): {e}"
  | .ok a =>
  match Pipeline.frontCompile a.1.front with
  | .error _ => .error "hrun(frontCompile)"
  | .ok (lenvE, tb) =>
  if lcnfCheck x.p.toProg = false then .error "hk(lcnfCheck)" else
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
  if klSimBAB lenvE tb x.p.toProg = false then .error "hR(klSimBAB)" else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

theorem routeAllLSB_facts {x : AllInL} {o : AllOutL x} (h : routeAllLSB x = .ok o) :
    FragK o.a.1 ∧ Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      klSimBAB o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllLSB at h
  split at h
  · cases h
  rename_i hfr
  split at h
  · cases h
  rename_i a _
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
  obtain ⟨hP, hv, hcf, hee, -⟩ := a.2
  exact ⟨(fragKB_eq_fragSB hP hv hcf hee).trans hfr, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he,
    hR⟩

/-- **The check of the route.** -/
def allCheckLSB (x : AllInL) : Bool := (routeAllLSB x).isOk

end Middle.Feat.Bool
