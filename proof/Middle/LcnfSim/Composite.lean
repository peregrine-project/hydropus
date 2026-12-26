import Middle.AllProg.Check
import Middle.AllProg.Glue
import Middle.InstSpec.Prune
import Middle.InstSpec.Chain
import Middle.LBoxNat.CompositeF
import Middle.FrontProg.Front
import LcnfProof.Init.FunFront
import LcnfProof.AllProg.Root

open Metalean.OldSet

/-!
# The LCNF route for every program of a fragment

`lean_veir_lcnf_correctF` takes as hypothesis `hev` the kernel's source evaluation of the
program's constant `p.f` to a value `v`. This file states the LCNF route from
`ErasedAdequacy frag` instead (`Middle/AllProg/Statement.lean`), with no source evaluation:

* the kernel front's λ□ program `(lenvE, tb)`, the output of `#erase`'s entry point, evaluates to the numeral of `n`, the
  number that `⟦t⟧` reads back to in Metalean's set model (`erased_eval_of_adequacy`);
* the root relation `rootRelB` between that program and the λ□ program of `lcnfCompile`
  (`LcnfProof/AllProg/Root.lean`) gives that the typed run of the LCNF root returns `n`
  (`rootRelB_sound`);
* the LCNF front without source evaluation (`lcnf_front_typedS`: `erase_lcnf_correct_evalDeclTD`
  and the bridge) gives the strict λ□ evaluation of `lcnfCompile`'s program to `enc (n % 2 ^ 63)`,
  and the route's tail (`FrontProg.veir_m5_of_front`: the λ□ passes, pass B with `Nat`
  builtins, the λpure passes, the emitter) gives VeIR's result.

The front's check is `lcnfCheck` (the decided hypotheses `checkAll` and the typed run), which
`frontKFB` implies; the table of items of `frontKFB` discharged `LcnfHyp.hcode` (the `VCode`
simulation obligation of the source evaluation) and is not needed without `hev`.

* `lean_veir_lcnf_allprog`: from `ErasedAdequacy frag`, a program of the fragment with the front's
  hypotheses `AdeqHyp`, the decided hypotheses of the LCNF route and `rootRelB`.
* `lean_veir_lcnf_glue`: the same on the fragment `FragGlue` (`erasedAdequacy_fragGlue`), with no
  premise that is not a hypothesis on the program.
* `routeAllL`, `allCheckL`, `lean_veir_lcnf_allprog_check`: the route as one computation from the
  kernel front's source `s` and the LCNF source `p`, and the composite from one check under
  `ErasedAdequacy FragK`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? rootRelB rootRelB_sound lcnf_front_rootS)
open Middle.AllProg
open Middle.FrontProg.Closed

namespace Middle.LcnfSim

/-! ## The route as one computation -/

/-- An input of the LCNF route for every program: the kernel front's source `s` (for the
fragment test and the model), the LCNF source `p`, the parameters `k`, `tk` of the model's
checker, the parameter `kM` of the λ□ passes, the heap limit `l` and the fuel `kE` of the
environment machine. -/
structure AllInL where
  s : FrontSrc
  p : LcnfSrc
  k : Nat
  tk : Nat
  kM : Nat
  l : Nat
  kE : Nat

/-- The data the route computes. -/
structure AllOutL (x : AllInL) where
  a : AdeqOK x.s
  lenvE : GlobalDeclarations
  tb : LBTerm
  F : Name → Option ConstantInfo
  lenv : GlobalDeclarations
  main : LBTerm
  pq' : GlobalDeclarations × LBTerm
  out : LcnfProof.PassB.PassBOut
  q : VProgN

/-- **The LCNF route for every program as one computation**: the fragment test and the model of
the kernel front (as `routeAllK`), the kernel erasure, the decided hypotheses of the LCNF route in
the order of `lean_veir_lcnf_allprog`, and the root relation; the error names the first step that
fails. No source evaluation is run. -/
def routeAllL (x : AllInL) : Except String (AllOutL x) :=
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
  if rootRelB x.kE natIndP' lenvE tb x.p.toProg = false then .error "hR(rootRelB)" else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

/-- **The check of the LCNF route for every program.** -/
def allCheckL (x : AllInL) : Bool := (routeAllL x).isOk

theorem routeAllL_facts {x : AllInL} {o : AllOutL x} (h : routeAllL x = .ok o) :
    FragK o.a.1 ∧ Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      rootRelB x.kE natIndP' o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllL at h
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

end Middle.LcnfSim
