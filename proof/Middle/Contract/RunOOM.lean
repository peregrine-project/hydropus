import Middle.Contract.TopLink

/-!
# Out of memory on the run

CertiRocq's LLVM theorem (`theories/CodegenLLVM/LambdaANF_to_LLVM_statement.v:447`, branch
`vir-llvm-backend`) states out of memory on the run of the program: CertiRocq's `ends_in_oom`
(`:272`) says that the run's interaction tree is equivalent to a `ThrowOOM` event of that development.
`OutOfMemory` (`Bump.lean`) is instead a property of a model of the run (`knotCall2SE`): the
initialisation fails, or the model fails at every fuel. This file states out of memory on VeIR's run
and relates the two.

* `RunOOM C q l`: the run `C.runProgram q l` fails (VeIR's `fail`, its outcome for an allocation at
  the heap limit; `pgAlloc_contract`).
* `outOfMemory_of_runOOM`: for a program that passes the emitter's check and evaluates, a failing
  run is out of memory in the sense of `OutOfMemory`. The proof: a fuel at which the model returns
  gives VeIR's run that result (`emitN_correct_at`, part (ii)), and the model fails or returns at
  every fuel (part (i)).
* `ModelAdequate C q l`: the converse, the model's failure at every fuel is a failure of the run. It
  is not proved here: the model fails also when its fuel or the block fuel of `runFuncCFG` runs out
  and when its guards (`GlobalsOK`, `ArgsFitM`, `RsConform`) fail. The proofs transfer only results
  from the model to VeIR's run (`knotCall2CE_le_mask`, an `OracleLe`); the converse needs a bound on
  the fuel of the model in terms of λpure's fuel and the guards along the run.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E
open PureVeirTest.RtWitness

namespace Middle.Contract

namespace RuntimeContract

variable (C : RuntimeContract)

/-- **Out of memory on the run** (CertiRocq's `ends_in_oom`): VeIR's run of the module under the contract
fails. -/
def RunOOM (q : VProgN) (l : Nat) : Prop := ∃ op, C.runProgram q l = .fail op

/-- **The open step of the run-level statement**: out of memory in the sense of the model
(`OutOfMemory`) is a failure of VeIR's run. -/
structure ModelAdequate (q : VProgN) (l : Nat) : Prop where
  fail_run : C.OutOfMemory q l → C.RunOOM q l

/-- **The model converges to VeIR's run** (`Stable` for the run of the entry): after the
initialisation, a run of VeIR that does not end in `fail none` is the model's result at every
large enough fuel. pure-veir's `knotCall2SE_fle` (`SimCfgCases/ModelFuel.lean`) gives the
increase of the model's iterates in the order. -/
def RunStable (q : VProgN) (l : Nat) : Prop :=
  ∀ m₁, C.init (C.start q l) = .ok m₁ →
    interpretSym (q.M C.toLeanRt) rootSym #[] m₁ ≠ .fail none →
      ∃ N, ∀ n, N ≤ n → C.modelAt q m₁ n = interpretSym (q.M C.toLeanRt) rootSym #[] m₁

end RuntimeContract

open RuntimeContract

/-- **Convergence of the model gives the open step**: if the model fails at every fuel, a run
that does not fail would be the model's result at a large fuel. -/
theorem modelAdequate_of_stable {C : RuntimeContract} {q : VProgN} {l : Nat}
    (h : C.RunStable q l) : C.ModelAdequate q l := by
  refine ⟨fun hO => ?_⟩
  rcases hO with ⟨op, hop⟩ | ⟨m₁, hm₁, hf⟩
  · exact ⟨op, by simp only [runProgram, hop]⟩
  · cases hI : interpretSym (q.M C.toLeanRt) rootSym #[] m₁ with
    | fail op => exact ⟨op, by simp only [runProgram, hm₁]; exact hI⟩
    | «ok» r =>
      obtain ⟨N, hN⟩ := h m₁ hm₁ (by rw [hI]; exact fun h => by cases h)
      obtain ⟨op, hop⟩ := hf N
      rw [hN N (Nat.le_refl _), hI] at hop
      cases hop
    | ub op =>
      obtain ⟨N, hN⟩ := h m₁ hm₁ (by rw [hI]; exact fun h => by cases h)
      obtain ⟨op', hop⟩ := hf N
      rw [hN N (Nat.le_refl _), hI] at hop
      cases hop

/-- **A failing run is out of memory in the model's sense**, from `PVCorrectStatement`: for a
program that passes the emitter's check and evaluates, if VeIR's run fails, the initialisation
fails or the model fails at every fuel. -/
theorem outOfMemory_of_runOOM_of (PV : PVCorrectStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.RunOOM q l → C.OutOfMemory q l := by
  rintro ⟨op, hop⟩
  rcases C.init_ok _ (start_heapInv C hk hq) with ⟨op', hop'⟩ | ⟨m₁, hm₁, -, hheap⟩
  · exact .inl ⟨op', hop'⟩
  obtain ⟨_d, _rty, _hsig, h1, h2⟩ := emitN_correct_at PV C hk hq hw hheap
  refine .inr ⟨m₁, hm₁, fun k => ?_⟩
  rcases h1 k with hf | ⟨r, hr, -⟩
  · exact hf
  · have hi := (h2 k r hr).1
    simp only [runProgram, hm₁] at hop
    rw [hi] at hop
    cases hop

/-- **A failing run is out of memory in the model's sense**, from pure-veir's proof. -/
theorem outOfMemory_of_runOOM (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.RunOOM q l → C.OutOfMemory q l :=
  outOfMemory_of_runOOM_of pvCorrect C l hk hq hw

/-- **The emitter's theorem with out of memory on the run** (`LambdaANF_to_LLVM_correct`'s
conclusion), from `PVCorrectStatement`, under the open step `ModelAdequate`. -/
theorem emit_contract_correct_run_of (PV : PVCorrectStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w)
    (hA : C.ModelAdequate q l) :
    C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r :=
  (emit_contract_correct_of PV C l hk hq hw).imp_left hA.fail_run

/-- **The emitter's theorem with out of memory on the run**, from pure-veir's proof. -/
theorem emit_contract_correct_run (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w)
    (hA : C.ModelAdequate q l) :
    C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r :=
  emit_contract_correct_run_of pvCorrect C l hk hq hw hA

/-- With the open step, out of memory on the run and in the model agree. -/
theorem runOOM_iff (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w)
    (hA : C.ModelAdequate q l) :
    C.RunOOM q l ↔ C.OutOfMemory q l :=
  ⟨outOfMemory_of_runOOM C l hk hq hw, hA.fail_run⟩

/-- **The statement with out of memory on the run** (`LambdaANF_to_LLVM_correct_statement`), the
open step `ModelAdequate` among the hypotheses on the runtime. -/
def EmitContractRunStatement : Prop :=
  ∀ (C : RuntimeContract) (l : Nat) (ds : Array (Decl .impure)) (q : VProgN) (n : Nat)
    (w : LcnfProof.Impure.IVal),
    emitCheckN l ds = true → emitCompileN ds = .ok q →
    LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n LcnfProof.PassB.mainName =
      .ok w →
    C.ModelAdequate q l →
    C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r

/-- **From the main simulation** (`main_correct_of_sim`). -/
theorem main_correct_run_of_sim (SIM : SimKnotStatement) : EmitContractRunStatement :=
  fun C l _ _ _ _ hk hq hw hA => emit_contract_correct_run_of (pvCorrect_of_sim SIM) C l hk hq hw hA

/-- **From the code-level simulation split per construct**. -/
theorem main_correct_run_of_cfg (SIMC : SimCfgStatement) : EmitContractRunStatement :=
  main_correct_run_of_sim (sim_knot_of_cfg SIMC)

/-- **The statement**, through the split simulation. -/
theorem emit_contract_run_main : EmitContractRunStatement := main_correct_run_of_cfg sim_cfg_split

/-! ## Instances of the open step -/

end Middle.Contract
