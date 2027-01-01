import Middle.ComposeK.Iface15.ChainC
import Middle.Mpn.RcCntEnv
import Middle.Mpn.RcCntAgree

/-!
# From Lean to VeIR with the counted number runtime

`leanVeirRC_of_front` (`RouteRR/Rc0/Front.lean`) for the emitter `compileProgRCN`, whose module contains the number
runtime that counts references and frees its numbers.

* `Cut`: the names that are reached, the closures and the builtins. They are data for the checks: any choice that
  passes `cntCheck` will do, and `cutOf` computes one.
* `cntCheck c ds`: the computed check of the λpure program.
* `emitCnt c ds`: `compileProgRCN` on the reached declarations with the erased arguments bound, with the runtime in
  the module, printed, and parsed by VeIR. `cntGate`: the computed checks of the emitted and the parsed module.
* `leanVeirCnt_of_front`: **from Lean to VeIR**, for kernels with `KernelRuns`.

`pure_of_front` and `pureAt_of_travAt` are copies of the lemmas in `Rc0/Front.lean`,
which is not imported here.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf EraseProof.ProgModel.Gen

namespace Middle.Mpn.RcCat

/-! ## The check and the emitter -/

section Emit

open Veir Veir.Data PureVeir.Impure PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.Mpn
open PureVeir.Proof.RcBig (tagsNB)

/-- The variable that stands for an erased argument. -/
def eV : FVarId := ⟨`rcFront.erased⟩

/-- The names that are reached, the closures and the builtins of a program. -/
structure Cut where
  R : List Name
  Cs : List Name
  Bs : List Name

/-- The program that the counted emitter gets. -/
def cntDs (c : Cut) (ds : Array (Decl .impure)) : List (Decl .impure) := emDs eV c.R (wrapDs ds)

/-- **The computed check of the λpure program.** -/
def cntCheck (c : Cut) (ds : Array (Decl .impure)) : Bool :=
  let root := LcnfProof.PassB.mainName
  let D := cntDs c ds
  closedB c.R (wrapDs ds) && c.R.contains root && (reached c.R (wrapDs ds)).all (okD eV) &&
    rcFragB D c.Cs c.Bs && tagsNB D && !(namesC D c.Cs c.Bs).contains "pg_free_big" &&
    decide (root ∈ D.map (·.name)) && decide (arC D root = 0)

/-- The emitted module and the module that VeIR's parser returns. -/
structure CntProg where
  C : Compiled
  ctx : WfIRContext OpCode
  mop : OperationPtr

/-- **The counted emitter, with the runtime in its module, and VeIR's parser.** -/
def emitCnt (c : Cut) (ds : Array (Decl .impure)) : Except EmitErr CntProg :=
  match compileProgRCN (progC (cntDs c ds)) (LcnfProof.PassB.mainName :: List.nil) with
  | .error e => .error (.emit e)
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .error e => .error (.parse e)
    | .ok (ctx, mop) => .ok { C, ctx, mop }

/-- **The computed checks of the emitted and the parsed module**, with heap limit `l`. No kernel occurs in them. -/
def cntGate (c : Cut) (ds : Array (Decl .impure)) (l : Nat) (q : CntProg) : Bool :=
  modB q.ctx q.mop q.C l (cntDs c ds) c.Cs c.Bs

/-- The references that the run creates, bounded: the counters are 32-bit words. -/
noncomputable def CntCost (c : Cut) (ds : Array (Decl .impure)) : Nat :=
  costF (progC (cntDs c ds)) LcnfProof.PassB.mainName List.nil

/-- **The conclusion**: VeIR's run returns the number `n` and leaves only its objects allocated, or the model fails. -/
def VeirNumCnt (K : CallOracle) (l : Nat) (c : Cut) (ds : Array (Decl .impure)) (q : CntProg) (n : Nat) : Prop :=
  CntFreed K q.ctx q.mop l (cntDs c ds) c.Cs c.Bs LcnfProof.PassB.mainName n

theorem emitCnt_ok {c : Cut} {ds : Array (Decl .impure)} {q : CntProg} (h : emitCnt c ds = .ok q) :
    compileProgRCN (progC (cntDs c ds)) (LcnfProof.PassB.mainName :: List.nil) = .ok q.C := by
  unfold emitCnt at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h; exact hC

/-- **From the λpure program to VeIR, with every operation that `cntCheck` admits**, so also with the operations on unboxed machine words of
`natPrimsW`. The premise is the value of the program that the emitter gets; `wcheck`, which refuses the operations on words, is not needed. -/
theorem veirNumCnt_of_wrap {K : CallOracle} (hK : KernelRuns K) {l n k' : Nat} {c : Cut}
    {ds : Array (Decl .impure)} {q : CntProg} (hr : evalDecl (IProg.ofDeclsP (wrapDs ds)) k' LcnfProof.PassB.mainName = .ok (.num n))
    (hk : cntCheck c ds = true) (hq : emitCnt c ds = .ok q) (hg : cntGate c ds l q = true)
    (hcost : CntCost c ds < 2 ^ 32) : VeirNumCnt K l c ds q n := by
  simp only [cntCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hk
  have hroot : LcnfProof.PassB.mainName ∈ c.R := by simpa using h2
  obtain ⟨d, b, hd, hb, hp⟩ : ∃ d b, (IProg.ofDeclsP (wrapDs ds)).decl? LcnfProof.PassB.mainName = some d ∧
      d.value = .code b ∧ d.params.size = 0 := by
    unfold evalDecl at hr
    split at hr
    · rename_i d hd
      split at hr
      · rename_i b hb
        split at hr
        · rename_i hp; exact ⟨d, b, hd, hb, by simpa [Array.isEmpty] using hp⟩
        · cases hr
      · cases hr
    · cases hr
  exact rcCnt_envK hK h4 h5 h6 h7 h8 (callDecl_emDs h1 h3 hroot (callDecl_of_evalDecl hd hb hp hr)) hcost
    (modB_sound (emitCnt_ok hq) hg)

/-- **From the λpure program to VeIR, for a program that calls primitives on arrays of words.** The kernels meet `KernelRuns` as before, and the new
premise is `ArrRuns K`: `KernelSpec` at the signature of each entry of `arrCalls`. The conclusion is that of `veirNumCnt_of_wrap`, and that the model
of the run-time system calls the kernels on arrays as they are, so its failure is not a failure for want of a contract.

What it does not say. `ArrRuns K` is a premise also for the real kernel of SHA-256: no proof here connects it with machine code. An argument that is no
array of its length gives 0. The alternative that the model fails remains, as for every program of this route. -/
theorem veirNumArr_of_wrap {K : CallOracle} (hK : KernelRuns K) (hA : Cnt.ArrRuns K) {l n k' : Nat} {c : Cut}
    {ds : Array (Decl .impure)} {q : CntProg} (hr : evalDecl (IProg.ofDeclsP (wrapDs ds)) k' LcnfProof.PassB.mainName = .ok (.num n))
    (hk : cntCheck c ds = true) (hq : emitCnt c ds = .ok q) (hg : cntGate c ds l q = true)
    (hcost : CntCost c ds < 2 ^ 32) : VeirNumCnt K l c ds q n ∧
      PureVeir.Proof.RcMain.Free.CntLink.cntKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm =
        moduleKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm :=
  ⟨veirNumCnt_of_wrap hK hr hk hq hg hcost, cntKernels_envK hA (modB_sound (emitCnt_ok hq) hg).noBody⟩

/-- **From the λpure program to VeIR.** -/
theorem veirNumCnt_of_pure {K : CallOracle} (hK : KernelRuns K) {l n : Nat} {c : Cut}
    {ds : Array (Decl .impure)} {q : CntProg} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : cntCheck c ds = true) (hq : emitCnt c ds = .ok q) (hg : cntGate c ds l q = true)
    (hcost : CntCost c ds < 2 ^ 32) : VeirNumCnt K l c ds q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  exact veirNumCnt_of_wrap hK hr hk hq hg hcost

/-! ## A choice of the cut -/

/-- The global names of a code. -/
partial def namesOf : Code .impure → List Name
  | .let d k => (match d.value with
      | .fap f _ _ => List.singleton f
      | .pap f _ _ => List.singleton f
      | _ => List.nil) ++ namesOf k
  | .jp d k => namesOf d.value ++ namesOf k
  | .cases cs => cs.alts.toList.flatMap fun a => namesOf a.getCode
  | _ => List.nil

/-- The names of the partial applications of a code. -/
partial def papsOf : Code .impure → List Name
  | .let d k => (match d.value with
      | .pap f _ _ => List.singleton f
      | _ => List.nil) ++ papsOf k
  | .jp d k => papsOf d.value ++ papsOf k
  | .cases cs => cs.alts.toList.flatMap fun a => papsOf a.getCode
  | _ => List.nil

def bodyOf (ds : List (Decl .impure)) (f : Name) : Option (Code .impure) :=
  (ds.find? fun d => d.name == f).bind fun d => match d.value with
    | .code b => some b
    | .extern _ => none

partial def reachFrom (ds : List (Decl .impure)) : List Name → List Name → List Name
  | .nil, seen => seen
  | f :: fs, seen =>
    if seen.contains f then reachFrom ds fs seen
    else reachFrom ds (((bodyOf ds f).map namesOf).getD List.nil ++ fs) (f :: seen)

/-- The names reached from the root, the declarations that occur in partial applications, the builtins. -/
def cutOf (ds : Array (Decl .impure)) : Cut :=
  let W := wrapDs ds
  let R := reachFrom W (List.singleton LcnfProof.PassB.mainName) List.nil
  let declared := fun f => W.any fun d => d.name == f
  { R, Cs := (R.flatMap fun f => ((bodyOf W f).map papsOf).getD List.nil).eraseDups.filter declared,
    Bs := R.filter fun f => !declared f }

end Emit

/-! ## The front half, copied from `Rc0/Front.lean` -/

section Front

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

theorem pure_of_front {p : FrontProg} {n₀ n : Nat} {ds : Array (Decl .impure)}
    (hF : ∀ L, frontM p = .ok L → WfLBN L ∧ OpsDeclP L ∧ (LeanMN.Eval p n → LBoxN.Eval L n))
    (hc : compileK4E n₀ p = .ok ds) (hv : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨L, hL, hds⟩ := compileK4E_ok hc
  obtain ⟨hwn, hod, hev⟩ := hF L hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀).correct hwq hds (etaOps_firstOrder hwn (hev hv))
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀).wf hwq hds⟩

theorem pureAt_of_travAt {p : FrontProg} (H : TravMRStatementFNAt p) (hF : FrontHyp p)
    (hnat : p.cfg.nat = .machine) (hext : p.cfg.extern = .preferAxiom)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ)
    (hC : EraseProof.Machine.CollectMHyp p.P p.view p.cfg) (hS : CasesShapeOK p.P)
    (hSS : SatSideFR p) {n₀ n : Nat} {ds : Array (Decl .impure)}
    (hc : compileK4E n₀ p = .ok ds) (hv : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  refine pure_of_front (fun L hL' => ?_) hc hv
  obtain ⟨⟨hw, hod⟩, hev⟩ := k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hC hS
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
        H hF hnat hext hM hC hS decls pr inl hcd (hSS decls hcd) hep
      have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hSS decls hcd)) hF.he her hcl
        hen hres hml.rgood hnl
      exact ⟨lenv, tb, rfl, her, hdeps, hcl,
        ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩) hL'
  exact ⟨hw, hod, hev n⟩

open PureVeir.Proof.Mpn (KernelRuns)

/-- The step from a front program `r.1` that passes the checks to VeIR. -/
theorem leanVeirCnt_at {s : FrontSrc} (hcfg : s.cfg = cfgK) (r : FrontOK s) {k' k'' : Nat} (h : k1EnvB k' r = true)
    (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) {n₀ l n : Nat} {ds : Array (Decl .impure)} {c : Cut}
    {q : CntProg} (hcp : compileK4E n₀ r.1 = .ok ds) (hk : cntCheck c ds = true) (hq : emitCnt c ds = .ok q)
    (hg : cntGate c ds l q = true) (hcost : CntCost c ds < 2 ^ 32) (hev : LeanMN.Eval r.1 n)
    {K : Veir.CallOracle} (hK : KernelRuns K) : VeirNumCnt K l c ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  have hM := machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h
  have hOp := EraseProof.Machine.Iface2.opTypes_of_B ho
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  obtain ⟨hpure, hwf⟩ := pureAt_of_travAt (travMRStatementFNAt_of_checksC p hOp fun D hD => (by
      rw [hv, hcf, he] at hD
      unfold frontChecksCB at hc
      rw [hD] at hc
      rw [hP, hv, hcf, he]
      exact hc)) hH
    (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM
    (by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1)
    (by rw [hP]; exact casesShapeOK_of_B g2)
    (satSideFR_of_B (by rw [hv, hcf, he]; exact g4)) hcp hev
  exact veirNumCnt_of_pure hK hpure hwf.wcheck hk hq hg hcost

/-- **From Lean to VeIR, with a number runtime that frees.** For a front source that passes the four checks of
`leanVeir_of_front`, every compilation to a λpure program that passes `cntCheck`, and every emitted and parsed module
that passes `cntGate`: VeIR's run returns the value of the Lean program, **a number of any size**, and leaves nothing
allocated but the result (the two objects of a number of `2^63` or more), or the model fails at every fuel and level.
The kernels are any with `KernelRuns`. -/
theorem leanVeirCnt_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        compileK4E n₀ p = .ok ds → cntCheck c ds = true → emitCnt c ds = .ok q →
        cntGate c ds l q = true → CntCost c ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ K, KernelRuns K → VeirNumCnt K l c ds q n := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    exact ⟨p, hP, hv, hcf, hl, he, hH, fun n₀ l ds c q hcp hk hq hg hcost n hev K hK =>
      leanVeirCnt_at hcfg ⟨p, hP, hv, hcf, hl, he, hH⟩ h ho hf hc hcp hk hq hg hcost hev hK⟩
  · cases h

end Front

end Middle.Mpn.RcCat

#print axioms Middle.Mpn.RcCat.callDecl_emDs
#print axioms Middle.Mpn.RcCat.veirNumCnt_of_pure
#print axioms Middle.Mpn.RcCat.leanVeirCnt_of_front

