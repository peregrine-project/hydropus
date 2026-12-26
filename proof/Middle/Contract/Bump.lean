import E2E.EmitterNat
import PureVeirTest.EndToEndRec
import E2E.RunAddLit
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst
import E2E.CompositeNat
import PureVeirTest.RtWitness

/-!
# The runtime as a contract, for the bump heap

Peregrine's LLVM back end states its theorem `LambdaANF_to_LLVM_correct` under Peregrine's runtime
contract `runtime_correct` (`theories/CodegenLLVM/LambdaANF_to_LLVM_statement.v:348`): the runtime chooses
a heap invariant (`heap_inv` there); its initialisation (`make_tinfo`) runs out of memory or returns a
well-formed runtime state (`rt_ok`); the generated code's writes keep the invariant; the collector
runs out of memory or returns a well-formed state. This file states the Lean route's emitter
theorem in that form.

* `RuntimeContract`: the runtime's externals `ext`, the representation `N` of runtime numbers,
  the heap invariant `heapInv` (the runtime's choice), the initialisation `init` (from VeIR's
  start memory of the module), and the clauses
  - `init_ok`: from a well-formed start memory, `init` fails (out of memory) or returns a
    well-formed runtime state (`RtOk`: `heapInv` and VeIR's `HeapInv`);
  - `mutator`: `heapInv` survives every extension of the memory (`Extends`: new objects, stores to
    fresh bytes, returns), which is what the generated code and the runtime functions do;
  - `alloc`: the runtime symbol `pg_alloc` is VeIR's heap allocation (`pgAlloc`); its specification in
    the form of the collector clause (out of memory, or a fresh live heap object with the memory
    extended and well-formed) is the theorem `pgAlloc_contract`;
  - `numbers`: the runtime's number entry points implement their models (`RuntimeSpec`), for every
    parsed module in which they are not functions; among them the runtime symbols `lean_nat_pow` and
    `lean_nat_shiftl`, for the builtins `Nat.pow` and `Nat.shiftLeft`.
* `runProgram C q l`: `init`, then VeIR's interpretation of the module at the entry.
* `emit_contract_correct`: for a λpure program that evaluates to `w` and passes the emitter's
  check, the run under the contract runs out of memory (`OutOfMemory`: `init` fails, or
  the model of the run, `modelAt`, fails at every fuel) or returns a word that represents `w` in the
  final memory, which is a well-formed runtime state. Derived from pure-veir's `pure_veir_correct2SR`,
  as `emitN_correct` (`e2e/E2E/EmitterNat.lean`).

A contract whose `init` always fails satisfies the theorem through its first disjunct only.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E
open PureVeirTest.RtWitness

namespace Middle.Contract

/-- The runtime's external functions, by symbol. -/
abbrev Ext :=
  ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))

/-- **A well-formed runtime state** (Peregrine's `rt_ok`): the runtime's heap invariant and VeIR's memory
invariant `HeapInv` (symbols name objects, objects below `2^64`, no object of positive size at
address 0). -/
def RtOk (heapInv : MemoryState → Prop) (m : MemoryState) : Prop := heapInv m ∧ HeapInv m

/-- **The runtime contract for the bump heap**, in the form of Peregrine's `runtime_correct`. -/
structure RuntimeContract where
  /-- The runtime's external functions. -/
  ext : Ext
  /-- The representation of runtime number objects. -/
  N : NatRep
  /-- The heap invariant, the runtime's choice. -/
  heapInv : MemoryState → Prop
  /-- The initialisation (what the C runtime's `main` does before it calls the entry), from VeIR's start
  memory. -/
  init : MemoryState → Interp MemoryState
  /-- 1. The initialisation runs out of memory or returns a well-formed runtime state. -/
  init_ok : ∀ m₀, HeapInv m₀ →
    (∃ op, init m₀ = .fail op) ∨ ∃ m₁, init m₀ = .ok m₁ ∧ RtOk heapInv m₁
  /-- 2. The heap invariant survives the generated code and the runtime functions: every
  extension of a well-formed memory to a well-formed memory. -/
  mutator : ∀ m m', heapInv m → HeapInv m → Extends m m' → HeapInv m' → heapInv m'
  /-- 3. Allocation is VeIR's heap allocation. -/
  alloc : ext (sym "pg_alloc") = some pgAlloc
  /-- 4. The number entry points implement their models, for every parsed module in which they
  are not functions and every list of builtins of `goodW`; among them the runtime symbols
  `lean_nat_pow` and `lean_nat_shiftl`, the entry points of the builtins `Nat.pow` and
  `Nat.shiftLeft`. -/
  numbers : ∀ (ctx : WfIRContext OpCode) (mop : OperationPtr) (ps : List Name),
    (∀ g ∈ ps, g ∈ goodW) →
    (∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none) →
    RuntimeSpec N (interpretSym (modRtN ctx mop ext)) ps

namespace RuntimeContract

variable (C : RuntimeContract)

/-- The contract's runtime as `LeanRt`. -/
def toLeanRt : LeanRt := ⟨C.ext, C.alloc, C.N, C.numbers⟩

/-- **The clause of `lean_nat_pow`**, part of `numbers`: in every parsed module
in which the runtime entry points are not functions, `lean_nat_pow` on two numbers `a`, `b` fails
or returns an object that represents `a ^ b`, allocated outside the existing objects. -/
theorem pow (ctx : WfIRContext OpCode) (mop : OperationPtr)
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none) :
    NatPowFn C.N (interpretSym (modRtN ctx mop C.ext) (sym "lean_nat_pow")) :=
  (C.numbers ctx mop List.nil (fun _ h => absurd h List.not_mem_nil) hfn).models.pow

/-- **The clause of `lean_nat_shiftl`**, part of `numbers`: `lean_nat_shiftl` on
two numbers `a`, `b` fails or returns an object that represents `a <<< b`. -/
theorem shiftl (ctx : WfIRContext OpCode) (mop : OperationPtr)
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none) :
    NatFnAll C.N (interpretSym (modRtN ctx mop C.ext) (sym "lean_nat_shiftl")) (· <<< ·) :=
  (C.numbers ctx mop List.nil (fun _ h => absurd h List.not_mem_nil) hfn).models.shiftl

/-- VeIR's start memory of the module with heap limit `l`. -/
abbrev start (q : VProgN) (l : Nat) : MemoryState := q.m₀ C.toLeanRt l

/-- **The run** (Peregrine's `run_program`): the initialisation, then VeIR's interpretation of the module
with the runtime's externals at the entry `rootSym`. -/
def runProgram (q : VProgN) (l : Nat) : Interp (MemoryState × Array RuntimeValue) :=
  match C.init (C.start q l) with
  | .ok m₁ => interpretSym (q.M C.toLeanRt) rootSym #[] m₁
  | .fail op => .fail op
  | .ub op => .ub op

/-- Pure-veir's model of the run (`knotCall2SE`) from the memory `m₁`, at fuel `k`. -/
noncomputable def modelAt (q : VProgN) (m₁ : MemoryState) (k : Nat) :
    Interp (MemoryState × Array RuntimeValue) :=
  knotCall2SE Tm (interpretSym (q.M C.toLeanRt)) q.fns k rootSym #[] m₁

/-- **Out of memory** (Peregrine's `ends_in_oom`): the initialisation fails, or after it the model of
the run (`modelAt`) fails at every fuel (VeIR's `fail`: `pgAlloc` at the heap limit, or a construct
VeIR does not interpret). -/
def OutOfMemory (q : VProgN) (l : Nat) : Prop :=
  (∃ op, C.init (C.start q l) = .fail op) ∨
    ∃ m₁, C.init (C.start q l) = .ok m₁ ∧ ∀ k, ∃ op, C.modelAt q m₁ k = .fail op

/-- **The result represents the value** (Peregrine's `repr_val`): the final memory is a well-formed
runtime state, and the returned word realises the λpure value `w` at the result representation of
`mainName` in it (`Rv`, on objects laid out as in Lean's C header `lean.h`). -/
def Represents (ds : Array (Decl .impure)) (w : LcnfProof.Impure.IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  RtOk C.heapInv r.1 ∧
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) C.N) r.1 rty (tv w) rv

end RuntimeContract

open RuntimeContract

/-! ## The back-end theorem under the contract -/

/-- **The statement of pure-veir's main theorem with the runtime** (`pure_veir_correct2SR`,
`PureVeir/Proof/KnotRt.lean:959`), as a proposition: the theorem the emitter's statement is
derived from. `pvCorrect` is pure-veir's proof; `TopLink.lean` derives it again from the
statement of the main simulation (`SimKnotStatement`), as Peregrine's `main_correct_of_sim`. -/
def PVCorrectStatement : Prop :=
  ∀ {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {ds : List (Decl .impure)} {ns cs ps : List Name} {widths : List ((Name × Nat) × Nat)}
    {m₀ : MemoryState} (N : NatRep), RuntimeSpec N (interpretSym M) ps →
    InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true →
    srcProgB ds = true → namesP2 ds = true → closB ds cs = true → arB ds = true →
    (∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) →
    (∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩) →
    shapesB M T (tyOf2P (fns2P (IProg.ofDeclsP ds) ds ns cs ps))
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps) = true →
    funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true →
    (∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) →
    HeapInv m₀ →
    ∀ {main : Name} {d : Decl .impure} {rt : RTy}, SigT (IProg.ofDeclsP ds) main d List.nil rt →
    ∀ {n : Nat} {v : PureVeir.Impure.IVal},
      PureVeir.Impure.evalDecl (IProg.ofDeclsP ds) n main = .ok v →
    (∀ k, OkOrFail (knotCall2SE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    (∀ k r, knotCall2SE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv)

/-- pure-veir's proof of `PVCorrectStatement`. -/
theorem pvCorrect : PVCorrectStatement := by
  intro _ _ _ _ _ _ _ _ _ N hrt hfrag hsrc hnames hcs har hptr hint hsh hshA halloc hheap _ _ _ hsig _ _ h
  exact pure_veir_correct2SR N hrt hfrag hsrc hnames hcs har hptr hint hsh hshA halloc hheap hsig h

/-- `emitN_correct` from an arbitrary well-formed start memory `m₁` (the memory after the
runtime's initialisation): the proof of `emitN_correct` with `m₁` for VeIR's start memory. -/
theorem emitN_correct_at (PV : PVCorrectStatement) (C : RuntimeContract) {l : Nat} {ds : Array (Decl .impure)}
    {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w)
    {m₁ : MemoryState} (hheap : HeapInv m₁) :
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
    (∀ k, OkOrFail (C.modelAt q m₁ k)
      fun r => Extends m₁ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) C.N) r.1 rty (tv w) rv) ∧
    (∀ k r, C.modelAt q m₁ k = .ok r →
      interpretSym (q.M C.toLeanRt) rootSym #[] m₁ = .ok r ∧
      Extends m₁ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) C.N) r.1 rty (tv w) rv) := by
  unfold emitCheckN at hk
  rw [hq] at hk
  simp only [Bool.and_eq_true, progBN, moduleBN] at hk
  obtain ⟨⟨⟨⟨⟨⟨hwc, hfrag⟩, hsrc⟩, hnames⟩, har⟩, hsig⟩,
    ⟨⟨⟨⟨⟨⟨hcs, hsh⟩, hshA⟩, hpa⟩, hrtn⟩, hps⟩, -⟩⟩ := hk
  obtain ⟨Cm, hC, hdsW, hwd, hpsq, hfns⟩ := emitCompileN_ok hq
  have hwidths : EmitRelN.widthsN ds = q.widths := by
    simp [EmitRelN.widthsN, hC, hwd]
  rw [hwidths]
  obtain ⟨d, rty, hsigT⟩ := sigBP_sound hsig
  obtain ⟨k0, hw'⟩ := evalDecl_wrap hwc hw
  have hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop).functions[sym s]? = none := by
    intro s hs
    have := List.all_eq_true.mp hrtn s hs
    exact Option.isNone_iff_eq_none.mp this
  have hps' : ∀ g ∈ q.ps, g ∈ goodW := by
    intro g hg
    have := List.all_eq_true.mp hps g hg
    simpa using this
  have hrt := C.numbers q.ctx q.mop q.ps hps' hfn
  rw [hdsW] at hcs
  rw [hfns] at hsh
  have H := PV (M := q.M C.toLeanRt) (widths := q.widths) (m₀ := m₁)
    (ns := emittedN (wrapDs ds) Cm) (cs := q.cs) (ps := q.ps)
    C.N hrt hfrag hsrc hnames hcs har tm_ptr tm_int hsh hshA (alloc_modRtN C.toLeanRt q hpa) hheap
    hsigT hw'
  refine ⟨d, rty, hsigT, ?_, ?_⟩
  · intro k
    have := H.1 k
    rw [← hfns] at this
    exact this
  · intro k r h
    have := H.2 k r
    rw [← hfns] at this
    exact this h

/-- The module-side check gives a well-formed VeIR start memory. -/
theorem start_heapInv (C : RuntimeContract) {l : Nat} {ds : Array (Decl .impure)} {q : VProgN}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q) : HeapInv (C.start q l) := by
  unfold emitCheckN at hk
  rw [hq] at hk
  simp only [Bool.and_eq_true, moduleBN] at hk
  obtain ⟨-, ⟨-, hb⟩⟩ := hk
  have hb' : (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase <
      2 ^ 64 := of_decide_eq_true hb
  exact (ofModule_ok _ l hb').1

/-- **The emitter's theorem under the runtime contract** (the form of Peregrine's
`LambdaANF_to_LLVM_correct`), from `PVCorrectStatement`. For a λpure program `ds` that passes the emitter's check and
evaluates to `w`, compiled to the parsed module `q`: under every runtime that satisfies the
contract, the run runs out of memory, or returns a result whose final memory is a well-formed
runtime state and whose word represents `w` in it. -/
theorem emit_contract_correct_of (PV : PVCorrectStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.OutOfMemory q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r := by
  rcases C.init_ok _ (start_heapInv C hk hq) with ⟨op, hop⟩ | ⟨m₁, hm₁, hinv, hheap⟩
  · exact .inl (.inl ⟨op, hop⟩)
  obtain ⟨d, rty, hsig, h1, h2⟩ := emitN_correct_at PV C hk hq hw hheap
  by_cases hex : ∃ k r, C.modelAt q m₁ k = .ok r
  · obtain ⟨k, r, hr⟩ := hex
    obtain ⟨hi, hext, hheap', hR⟩ := h2 k r hr
    refine .inr ⟨r, ?_, ⟨C.mutator m₁ r.1 hinv hheap hext hheap', hheap'⟩, d, rty, hsig, hR⟩
    simp only [runProgram, hm₁]
    exact hi
  · refine .inl (.inr ⟨m₁, hm₁, fun k => ?_⟩)
    rcases h1 k with hf | ⟨r, hr, -⟩
    · exact hf
    · exact absurd ⟨k, r, hr⟩ hex

/-- **The emitter's theorem under the runtime contract**, from pure-veir's proof. -/
theorem emit_contract_correct (C : RuntimeContract) (l : Nat) {ds : Array (Decl .impure)}
    {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.OutOfMemory q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r :=
  emit_contract_correct_of pvCorrect C l hk hq hw

/-- **The statement**, as a proposition (Peregrine's `LambdaANF_to_LLVM_correct_statement`). -/
def EmitContractStatement : Prop :=
  ∀ (C : RuntimeContract) (l : Nat) (ds : Array (Decl .impure)) (q : VProgN) (n : Nat)
    (w : LcnfProof.Impure.IVal),
    emitCheckN l ds = true → emitCompileN ds = .ok q →
    LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n LcnfProof.PassB.mainName =
      .ok w →
    C.OutOfMemory q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r

theorem emitContractStatement : EmitContractStatement :=
  fun C l _ _ _ _ hk hq hw => emit_contract_correct C l hk hq hw

/-! ## The emitter as a refinement pass under the contract -/

/-- VeIR programs run under the contract `C` with heap limit `l`: a result is a result of
`runProgram` in a well-formed runtime state; a failure is `OutOfMemory`. -/
def VeirC (C : RuntimeContract) (l : Nat) : Lang where
  Prog := VProgN
  Val := MemoryState × Array RuntimeValue
  Eval q r := C.runProgram q l = .ok r ∧ RtOk C.heapInv r.1
  Fails q := C.OutOfMemory q l

/-- The emitter under the contract, as a refinement pass. -/
def emitCR (C : RuntimeContract) (l : Nat) : PassR PureNL (VeirC C l) where
  Err := EmitErr
  compile := emitCompileN
  check := emitCheckN l
  Rel := EmitRelN C.toLeanRt
  correct := by
    intro ds q w hk hq ⟨n, hw⟩
    rcases emit_contract_correct C l hk hq hw with hf | ⟨r, hr, hok, hR⟩
    · exact .inr hf
    · exact .inl ⟨r, ⟨hr, hok⟩, hR⟩

theorem emitCR_failPres (C : RuntimeContract) (l : Nat) : (emitCR C l).FailPres :=
  fun _ _ hf => hf.elim

/-! ## Allocation in the form of the collector clause -/

/-- **`pg_alloc` meets its clause**: called with a size in a well-formed memory, it runs out of
memory (`fail`), or returns a pointer to a fresh live heap object of that size, past every
object of the memory, the memory extended and well-formed. -/
theorem pgAlloc_contract {m : MemoryState} (hinv : HeapInv m) (n : BitVec 64) :
    pgAlloc #[.int 64 (.val n)] m = .fail none ∨
      ∃ m' p, pgAlloc #[.int 64 (.val n)] m = .ok (m', #[.addr (.val p)]) ∧
        Extends m m' ∧ HeapInv m' ∧ HeapHolds m' p.address.toNat (UInt64.ofBitVec n).toNat ∧
        (∀ o ∈ m.objects, o.base.toNat + o.size < p.address.toNat) ∧
        m'.objects.size = m.objects.size + 1 := by
  have hdef : pgAlloc #[.int 64 (.val n)] m = (do
      let (m, p) ← m.alloc (UInt64.ofBitVec n) none
      return (m, #[RuntimeValue.addr (.val p)])) := rfl
  rw [hdef]
  cases ha : m.alloc (UInt64.ofBitVec n) none with
  | fail op =>
    left
    have : op = none := by
      simp only [MemoryState.alloc] at ha
      split at ha
      · cases ha; rfl
      · cases ha
    subst this; rfl
  | ub op =>
    exfalso
    simp only [MemoryState.alloc] at ha
    split at ha <;> cases ha
  | «ok» r =>
    obtain ⟨m', p⟩ := r
    right
    obtain ⟨he, hi⟩ := extends_alloc hinv ha
    have hh := alloc_heapHolds ha
    obtain ⟨hm', -, hpast, -⟩ := alloc_ok ha
    refine ⟨m', p, rfl, he, hi, hh, hpast, ?_⟩
    rw [hm']
    simp

/-! ## Non-vacuity -/

/-- A runtime whose heap invariant is VeIR's `HeapInv` meets the heap clause (`mutator`). -/
theorem heapInv_mut : ∀ m m' : MemoryState, HeapInv m → HeapInv m → Extends m m' → HeapInv m' →
    HeapInv m' := fun _ _ _ _ _ h => h

end Middle.Contract
