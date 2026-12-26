import LBoxEntry.Source
import Middle.RouteFix.Refuse
import Middle.Contract.CompositeCfgRun
import LBBoundary.Parse.Program
import LBBoundary.FullEval

/-!
# The route from λ□

A λ□ program enters the verified route without a Lean front: the program read from a file by the
verified reader (`LBBoundary.Parse.parse`), the route's λ□ passes, pass B, the λpure passes and the
emitter.

* `keepAll`: the keep set of the removal of constructor parameters that keeps every block. The λ□
  passes `m4ProgK keepAll n` preserve the strict evaluation to every first-order value
  (`Middle.LBoxNat.lboxHypV`); with a smaller keep set a constructor of the result could lose its
  parameters.
* `routeLB l n p`: the checked route: the source checks (`srcOK`, `frontCheckR RNatS`), the λ□
  passes, the tail `Middle.RouteFix.tailE l` (`natChecks`, pass B, the λpure passes, the emitter,
  `emitCheckN l`). It returns the λpure declarations and the VeIR program, or the stage that refuses.
* `ReprLB`: the λpure value `w` that the route's value relations assign to a λ□ value `v`:
  pass B's relation (`ReprG` and `W`) followed by the λpure passes' relation (`RelM4`).
* `tail_lb`: the tail for every λ□ value of the strict semantics, from the split simulation of the
  emitter (`SimCfgStatement`); its conclusion allows the run to run out of memory.
* `lbox_veir_correct`: the composite from λ□: a program with `routeLB l n p = .ok (ds, q)` whose
  `LBEval defaultFlags` value is a first-order `v`: VeIR's run runs out of memory or returns a result
  that represents `ReprLB`'s λpure value of `v`.
* `lbox_veir_correct_file`: the same for the program that the verified reader returns on a file.

`LBoxEntry/RouteEEval.lean` states the theorem with `EEval`, the transcription of MetaRocq's
evaluation.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS)
open Middle.Contract (RuntimeContract)

namespace LBoxEntry

/-! ## The checked route -/

/-- The keep set that keeps the parameters of every block. -/
def keepAll : Middle.LBoxNat.Keep := fun _ => true

theorem keepsRes_keepAll : Middle.LBoxNat.KeepsRes RNatS keepAll := fun _ _ => rfl

/-- The stage at which the route refuses a program. -/
inductive LBErr where
  /-- A check of the source program is false (its name). -/
  | source (name : String)
  /-- The λ□ passes returned no program. -/
  | lbox
  /-- A check or a stage of the tail (`Middle.RouteFix.tailE`). -/
  | tail (e : Middle.RouteFix.RouteErr)

def LBErr.toString : LBErr → String
  | .source n => s!"source: check {n} is false"
  | .lbox => "λ□ passes: no program"
  | .tail e => s!"tail: {e}"

instance : ToString LBErr := ⟨LBErr.toString⟩

/-- **The checked route from λ□**: `srcOK` and `frontCheckR RNatS` on the program, the λ□ passes
`m4ProgK keepAll n`, and the tail `tailE l`. -/
def routeLB (l n : Nat) (p : GlobalDeclarations × LBTerm) :
    Except LBErr (Array (Decl .impure) × VProgN) :=
  if srcOK p.1 p.2 = false then .error (.source "srcOK") else
  if Middle.LBoxNat.frontCheckR RNatS p = false then .error (.source "frontCheckR") else
  match Middle.LBoxNat.m4ProgK keepAll n p with
  | none => .error .lbox
  | some pq' => (Middle.RouteFix.tailE l pq').mapError .tail

/-- **What a success of the checked route gives.** If `routeLB l n p` returns the λpure declarations `ds` and the VeIR
program `q`, then `p` passes the two source checks, the λ□ passes return a program `pq'`, and the tail (pass B, the
λpure passes, the emitter and their checks) returns `(ds, q)` on `pq'`. -/
theorem routeLB_ok {l n : Nat} {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)}
    {q : VProgN} (h : routeLB l n p = .ok (ds, q)) :
    srcOK p.1 p.2 = true ∧ Middle.LBoxNat.frontCheckR RNatS p = true ∧
      ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧
        Middle.RouteFix.tailE l pq' = .ok (ds, q) := by
  unfold routeLB at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i pq' hm
        refine ⟨by simpa using h1, by simpa using h2, pq', hm, ?_⟩
        match ht : Middle.RouteFix.tailE l pq' with
        | .error e => rw [ht] at h; cases h
        | .ok r => rw [ht] at h; cases h; rfl

/-! ## The tail for every value -/

/-- **The λpure value of a λ□ value along the route**: pass B's output `out` on `p` with
`ds = m4Ds out.decls`, pass B's relation from `v` to the λpure value `u` (`ReprG` to the λ□env
value `rv`, `W` from `rv` to `u`), and the λpure passes' relation from `u` to `w`. -/
def ReprLB (p : GlobalDeclarations × LBTerm) (ds : Array (Decl .impure)) (v : LBTerm)
    (w : LcnfProof.Impure.IVal) : Prop :=
  ∃ out u, LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out ∧ ds = Middle.M4.m4Ds out.decls ∧
    (∃ rv, LcnfProof.LBEnv.G0.ReprG rv v ∧ LcnfProof.PassB.N.W p.1 (LcnfProof.PassB.originOf out) rv u) ∧
    Middle.M4.RelM4 out.decls u w

/-- **The conclusion of the route from λ□**: the run runs out of memory (`RunOOM`), or it returns a
result that represents a λpure value `w` of `v` (`ReprLB`, `Represents`: a well-formed runtime
state whose returned word realises `w`). -/
def VeirLB (C : RuntimeContract) (l : Nat) (p : GlobalDeclarations × LBTerm)
    (ds : Array (Decl .impure)) (q : VProgN) (v : LBTerm) : Prop :=
  C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ ∃ w, ReprLB p ds v w ∧ C.Represents ds w r

/-- **Pass B, the λpure passes and the emitter on a λ□ program whose strict evaluation returns
`v`**, for every value `v`, with the split simulation `SIMC` and the hypothesis `ModelAdequate`
(used through `emit_contract_correct_run_of_run3`). -/
theorem tail_lb (SIMC : SimCfgStatement) (C : RuntimeContract) (l : Nat)
    {pq : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (hv : LBEvalS RNatS defaultFlags pq.1 pq.2 v) (h : Middle.RouteFix.tailE l pq = .ok (ds, q))
    (hA : C.ModelAdequate q l) :
    VeirLB C l pq ds q v := by
  obtain ⟨out, hk, hout, hds, hq, he⟩ := Middle.RouteFix.tailE_ok h
  have hcomp : passBN.compile pq = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut pq.1 pq.2).map (·.decls) = _
    rw [hout]; rfl
  obtain ⟨u, ⟨n, hu⟩, ⟨out', hout', rv, hr, hW⟩, -⟩ := passBN.correct (p := pq) hk hcomp hv
  rw [hout] at hout'
  cases hout'
  obtain ⟨w, ⟨m, hw⟩, hrel⟩ :=
    Middle.M4.pureM4.correct (Middle.M4.pureM4_check _) (Middle.M4.pureM4_compile _) ⟨n, hu⟩
  subst hds
  have h3 := Middle.Contract.emit_contract_correct_run3_cfg SIMC C l he hq hw
  rcases Middle.Contract.emit_contract_correct_run_of_run3 h3 hA with hO | ⟨r, hr', hR⟩
  · exact .inl hO
  · exact .inr ⟨r, hr', w, ⟨out, u, hout, rfl, ⟨rv, hr, hW⟩, Middle.M4.pureM4_rel hrel⟩, hR⟩

/-! ## The composite from λ□ -/

/-- **The route from λ□ to VeIR.** Hypotheses, for a λ□ program `p`, a heap limit `l` and a number `n` of rounds of
the λ□ passes:
* `SIMC`: the simulation between the emitted code and the λpure program, by cases on the code
  (`SimCfgStatement`; pure-veir proves it as `sim_cfg_split`);
* `C`: a runtime that meets the contract `RuntimeContract` (allocation, numbers, initialisation);
* `h`: the checked route compiles `p` to the λpure declarations `ds` and the VeIR program `q`;
* `hev`, `hfo`: `p` evaluates to `v` (`LBEval defaultFlags`, MetaRocq's `eval` under `default_wcbv_flags`), and `v` is
  first order: built from constructors and `□`;
* `hA`: if the model of the run runs out of memory, then so does the run of `q` (`ModelAdequate`). This is an
  assumption about VeIR and the runtime.

Conclusion: the λ□ passes return a program `pq'`, and the run of `q` with the runtime `C` runs out of memory or returns a
result that represents a λpure value of `v` (`VeirLB`). -/
theorem lbox_veir_correct (SIMC : SimCfgStatement) (C : RuntimeContract) (l n : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (h : routeLB l n p = .ok (ds, q))
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v)
    (hA : C.ModelAdequate q l) :
    ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧ VeirLB C l pq' ds q v := by
  obtain ⟨hs, hc, pq', hm, ht⟩ := routeLB_ok h
  have hS := lbeval_toS hs hev hfo
  have hL := Middle.LBoxNat.lboxHypV keepsRes_keepAll (I := fun _ => true) (fun _ _ => rfl) n
    hfo.rarg hS hm hc v hS
  exact ⟨pq', hm, tail_lb SIMC C l hL ht hA⟩

/-! ## The open steps as one structure -/

/-- **The open steps of the route from λ□**, for the VeIR program `q`, the heap limit `l` and the
runtime contract `C`: the statement of the code-level simulation split per construct
(`SimCfgStatement`; proved for each construct of `CodeOKB` by pure-veir's case modules,
`sim_cfg_split`) and the adequacy of the run-time model for this run (`ModelAdequate`: a model that
fails at every fuel means a run that ends out of memory). Both are the open steps of the split simulation's
`_cfg_run` composites; neither mentions the λ□ program. -/
structure LBOpen (C : RuntimeContract) (q : VProgN) (l : Nat) : Prop where
  simc : SimCfgStatement
  adequate : C.ModelAdequate q l

/-- **The route from λ□ to VeIR with the open steps of one structure.** Hypotheses by kind:
decidable checks and the stages' success (`h : routeLB l n p = .ok (ds, q)`); the source
evaluation (`hev`, `hfo`: MetaRocq's evaluation, transcribed, returns a first-order value); the
open steps (`O : LBOpen C q l`). -/
theorem lbox_veir_correct_open (C : RuntimeContract) (l n : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (h : routeLB l n p = .ok (ds, q))
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v) (O : LBOpen C q l) :
    ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧ VeirLB C l pq' ds q v :=
  lbox_veir_correct O.simc C l n h hev hfo O.adequate

/-! ## From a file -/

/-- The program of a file: the verified reader, a program with a main term. -/
def readLB (s : String) : Except String (GlobalDeclarations × LBTerm) :=
  match LBBoundary.Parse.parse s with
  | .ok (.untyped lenv (some t)) => .ok (lenv, t)
  | .ok (.untyped _ none) => .error "read: no main term"
  | .error e => .error s!"read: {e}"

/-- **What a success of `readLB` gives**: if `readLB s` returns the program `p`, then the verified reader parses the
text `s` as the program with the environment `p.1` and the main term `p.2`. -/
theorem readLB_ok {s : String} {p : GlobalDeclarations × LBTerm} (h : readLB s = .ok p) :
    LBBoundary.Parse.parse s = .ok (.untyped p.1 (some p.2)) := by
  unfold readLB at h
  split at h
  · rename_i lenv t heq
    cases h; exact heq
  · cases h
  · cases h

/-- **The route from a λ□ file to VeIR.** For a file `s` that the verified reader reads as the
program `(lenv, t)` (`parse s = .ok (.untyped lenv (some t))`), `lbox_veir_correct`. -/
theorem lbox_veir_correct_file (SIMC : SimCfgStatement) (C : RuntimeContract) (l n : Nat)
    {s : String} {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN}
    {v : LBTerm}
    (hr : readLB s = .ok p) (h : routeLB l n p = .ok (ds, q))
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v)
    (hA : C.ModelAdequate q l) :
    LBBoundary.Parse.parse s = .ok (.untyped p.1 (some p.2)) ∧
      ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧ VeirLB C l pq' ds q v :=
  ⟨readLB_ok hr, lbox_veir_correct SIMC C l n h hev hfo hA⟩

end LBoxEntry
