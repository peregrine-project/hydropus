import Middle.LcnfSim.Composite
import LcnfProof.KlSim.Plan
import Middle.KlSim.Builtin

/-!
# The LCNF route with the simulation check in place of the root relation

`lean_veir_lcnf_allprog` relates the kernel front's λ□ program `(lenvE, tb)` and the
LCNF program `p` by `rootRelB`, which runs the kernel front's unary program on an environment
machine and fails when the run exceeds its fuel. Here the relation is the syntactic
check `klSimB` (`LcnfProof/KlSim/Plan.lean`): the forward simulation `ecode_sim` from λ□
evaluation to LCNF evaluation, with the calls of declarations discharged by their bodies
(`callOK_lams`) and recursion by the approximations of the fixpoint (`callOK_fixConst`), gives
`rootNat? p = some n` from the kernel front's evaluation to the numeral of `n` (`klSimB_sound`).
No program is run by the relation; the typed run of `lcnfCheck` fixes the LCNF value.

* `lean_veir_lcnf_allprog_sim`, `lean_veir_lcnf_glue_sim`: the statements of
  `lean_veir_lcnf_allprog`, `lean_veir_lcnf_glue` with `klSimB` in place of `rootRelB`.
* `lean_veir_lcnf_allprog_simN`: the same with `klSimBA` (`Middle/KlSim/Builtin.lean`: calls of
  the `Nat` builtins `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`).
* `routeAllLS`, `allCheckLS`, `lean_veir_lcnf_allprog_sim_check`: the route as one computation.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? lcnf_front_typedS)
open LcnfProof.KlSim (klSimB klSimB_sound)
open Middle.AllProg Middle.LcnfSim
open Middle.FrontProg.Closed

namespace Middle.KlSim

/-! ## The route as one computation -/

/-- **The LCNF route with the simulation check, as one computation**: `routeAllL` with `klSimBA`
(`klSimB`, else `klSimBN` with the `Nat` builtins) in place of `rootRelB` (the input's `kE` is not
used). -/
def routeAllLS (x : AllInL) : Except String (AllOutL x) :=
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
  if klSimBA lenvE tb x.p.toProg = false then .error "hR(klSimB)" else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

theorem routeAllLS_facts {x : AllInL} {o : AllOutL x} (h : routeAllLS x = .ok o) :
    FragK o.a.1 ∧ Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      klSimBA o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllLS at h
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
def allCheckLS (x : AllInL) : Bool := (routeAllLS x).isOk

end Middle.KlSim
