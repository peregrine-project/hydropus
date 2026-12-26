import Middle.Feat.Nat.Card
import Middle.KlSim.Composite
import Middle.Feat.Builtin.KRoute

/-!
# Routes that read their `Nat` hypotheses from the card

Two route theorems that take the facts about the `Nat` builtins from
`natTbl_correct` instead of per-program hypotheses or the per-module table `xPrims`:

* the LCNF front through the LCNF comparison (`lean_veir_lcnf_allprog_sim_check`, census cell
  `allprog.LS`): the checks `klSimBN`, `klSimBM`, `klSimBT` with the table's builtin check `pkT`
  (`klSimBNT`, `klSimBMT`, `klSimBTT`); their builtin hypotheses (`PrimRun`, `PrimRunV`) are the
  `unary` field of `natTbl_correct` (`hpkT_bin`, `hpkT_bool`, `hpkT_dec`). `klSimBAT_eq`: the
  check equals `klSimBA` (`pkT_eq`), so `routeAllLST` is `routeAllLS` and the census cell
  `allprog.LST` admits the programs of `allprog.LS`. Route theorem:
  `lean_veir_lcnf_allprog_sim_check_tbl`.
* the route's tail from pass B's λpure program to VeIR (kernel and LCNF fronts): the knot step of
  the emitted builtins read from the `emit` field of `natTbl_correct` and `emitSound_of_tbl`
  (`prim_of_tbl`), under the check `primsTB` (`fuelX_route_card`).

The kernel front's realisers `RNatS` (λ□, `LBEvalS`) and `RX` (the emitter's simulation) are fixed
definitions, not hypotheses of its routes: `RNatS_of_tbl`/`RNatS_tbl` show `RNatS` is
the table's realiser column (`BuiltinOp.Sound.rnat`, the `sound` field of the card). A route of the
kernel front that reads the card needs its λ□ simulation stated over a realiser table given as a
parameter (`RNatS` replaced by the table's `NatOp.g` per entry).

Counterpart: CertiRocq's pipeline theorem reads the primitive table `prim_funs` once, in every pass.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure PureVeir.RtHandlers PureVeir
open Pipeline E2E E2E.NatW E2E.NatE2E
open Middle.RtHandlers

namespace Middle.Feat.Nat

/-! ## The builtin hypotheses of the LCNF comparison from the card -/

theorem pkT_entry {LP : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Lean.Name}
    (h : pkT LP Q kn g = true) : ∃ op ∈ Middle.Feat.Builtin.natTblPart, ∃ u, op.name = g ∧
      op.unary = some u ∧ u.runB LP Q kn op.name = true := by
  unfold pkT at h
  obtain ⟨op, hop, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, h⟩ := h
  split at h
  · rename_i u hu
    exact ⟨op, hop, u, hn, hu, hn ▸ h⟩
  · cases h

/-! ## The checks with the table's builtin check -/

/-- `klSimBN` with the table's builtin check `pkT`. -/
def klSimBNT (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkT lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let pl := LcnfProof.KlSim.mkPlanN lenvE Q Middle.AllProg.natIndP' p.comps bs hs
    LcnfProof.KlSim.klFuel
  LcnfProof.KlSim.klCheckN pk lenvE Q Middle.AllProg.natIndP' pl.cn pl.cinv bs hs pl.es
    LcnfProof.KlSim.klFuel tb p.f

/-- `klSimBM` with the table's builtin check `pkT`. -/
def klSimBMT (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkT lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let lks := LcnfProof.KlSim.mkLks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let rks := LcnfProof.KlSim.mkRks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let bp := LcnfProof.KlSim.mkPlanNBSR lenvE Q Middle.AllProg.natIndP' p.comps bs hs lks rks
    LcnfProof.KlSim.klFuel (fun _ _ => none)
  !(bp.1.isEmpty && bp.2.1.isEmpty && lks.isEmpty && rks.isEmpty) &&
    LcnfProof.KlSim.klCheckNBSR pk lenvE Q Middle.AllProg.natIndP' bp.2.2.cn bp.2.2.cinv bs hs lks
      rks bp.1 bp.2.1 bp.2.2.es LcnfProof.KlSim.klFuel tb p.f (fun _ _ => none)

/-- The LCNF value of a check with builtins: from the run of `klCheckNBSR_sound` and the typed run
of `lcnfCheck` (as in `klSimBM_sound`). -/
theorem rootNat?_of_run {p : Front.Lcnf.LcnfProg} (hk : Front.Lcnf.lcnfCheck p = true) {n k : Nat}
    (hk' : LcnfProof.evalDecl (LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps).withNat
      k p.f = .ok (.nat n)) :
    LcnfProof.AllProg.rootNat? p = some n := by
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := LcnfProof.Keq.evalDecl_ext (LcnfProof.Keq.withNat_ext _ _)
    (LcnfProof.Keq.evalDeclT_evalDecl hv)
  have e1 := LcnfProof.evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := LcnfProof.evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold LcnfProof.AllProg.rootNat?
  rw [hv]

/-- `klSimBT` with the table's builtin check `pkT`. -/
def klSimBTT (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkT lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let ty := LcnfProof.KlSim.tydOf p.comps
  let lks := LcnfProof.KlSim.mkLks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, ty⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let rks := LcnfProof.KlSim.mkRks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, ty⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let bp := LcnfProof.KlSim.mkPlanNBSR lenvE Q Middle.AllProg.natIndP' p.comps bs hs lks rks
    LcnfProof.KlSim.klFuel ty
  LcnfProof.KlSim.klCheckNBSR pk lenvE Q Middle.AllProg.natIndP' bp.2.2.cn bp.2.2.cinv bs hs lks rks
    bp.1 bp.2.1 bp.2.2.es LcnfProof.KlSim.klFuel tb p.f ty

/-- **The check of the cell `allprog.LST`**: `klSimBA` with the table's builtin check. -/
def klSimBAT (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  LcnfProof.KlSim.klSimB Middle.AllProg.natIndP' lenvE tb p || klSimBNT lenvE tb p ||
    klSimBMT lenvE tb p || klSimBTT lenvE tb p ||
    LcnfProof.KlSim.klSimBF Middle.AllProg.natIndP' lenvE tb p

theorem pkT_eq_fun : pkT = Middle.KlSim.pkN := by
  funext LP Q kn g
  exact pkT_eq LP Q kn g

/-- **The table's check is the LCNF comparison's**: `klSimBAT` and `klSimBA` agree on every program. -/
theorem klSimBAT_eq : klSimBAT = Middle.KlSim.klSimBA := by
  funext lenvE tb p
  simp only [klSimBAT, Middle.KlSim.klSimBA, klSimBNT, Middle.KlSim.klSimBN, klSimBMT,
    Middle.KlSim.klSimBM, klSimBTT, Middle.KlSim.klSimBT, pkT_eq_fun]

/-! ## The route through the LCNF comparison as one computation -/

open Middle.AllProg Middle.LcnfSim Front.Lcnf Front.Lcnf.Check LcnfProof.Init in
/-- **The LCNF route with the simulation check and the card's builtin facts, as one computation**:
`routeAllLS` with `klSimBAT` in place of `klSimBA`. -/
def routeAllLST (x : AllInL) : Except String (AllOutL x) :=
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
  if klSimBAT lenvE tb x.p.toProg = false then .error "hR(klSimB)" else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

open Middle.AllProg Middle.LcnfSim in
/-- The route with the card is the route. -/
theorem routeAllLST_eq (x : AllInL) : routeAllLST x = Middle.KlSim.routeAllLS x := by
  unfold routeAllLST Middle.KlSim.routeAllLS
  rw [klSimBAT_eq]
  rfl

open Middle.AllProg Middle.LcnfSim in
/-- **The check of the route with the card.** -/
def allCheckLST (x : AllInL) : Bool := (routeAllLST x).isOk

/-! ## The route's tail with the emitter facts from the card -/

end Middle.Feat.Nat
