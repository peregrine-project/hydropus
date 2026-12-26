import E2E.Bridge
import Pipeline.ErasedToEnv
import PureVeir.Proof.SrcCheckProg
import PureVeir.Proof.StartMem
import PureVeirTest.VeirHarness

/-!
# Common definitions for the emitter λpure → VeIR

* `rootSym`: the symbol of the program's entry point in the emitted VeIR module.
* `Tm`: the VeIR types of the machine types: the LLVM pointer type for `.ptr` and the signless
  integer type of `w` bits for `.i w`; `tm_ptr` and `tm_int` state this.
* `EmitErr`: the errors of the emitter and of VeIR's parser.

The emitter as a refinement pass is `E2E/EmitterNat.lean`.
-/

open Lean Lean.Compiler.LCNF EraseProof LcnfProof.LBEnv
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline

namespace E2E

/-! ## λpure with declaration arrays -/

/-- λpure programs as declaration arrays, run at the entry `mainName`; a program diverges when
every run of the entry is out of fuel. -/
def PureDL : Lang where
  Prog := Array (Decl .impure)
  Val := LcnfProof.Impure.IVal
  Eval ds w := IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls ds) LcnfProof.PassB.mainName w
  Diverges ds := ∀ n, LcnfProof.Impure.evalDecl (LcnfProof.PassB.progOfDecls ds) n
    LcnfProof.PassB.mainName = .timeout
  OutOfFuel ds n := LcnfProof.Impure.evalDecl (LcnfProof.PassB.progOfDecls ds) n LcnfProof.PassB.mainName = .timeout

/-- Pass B with the declaration array as target. -/
def passBD : Pass EnvFO PureDL where
  Err := LcnfProof.PassB.PassBError
  compile p := LcnfProof.PassB.passBDecls p.1 p.2
  check p := LcnfProof.PassB.inputCheck p.1 p.2
  Rel p v w := PassBRel p.1 v w
  correct := by
    intro p ds v hk hds hv
    have hP : LcnfProof.PassB.passB p = .ok (LcnfProof.PassB.progOfDecls ds) := by
      show (LcnfProof.PassB.progOfDecls <$> LcnfProof.PassB.passBDecls p.1 p.2) = _
      rw [hds]; rfl
    exact passBPass.correct hk hP hv

/-! ## The VeIR side -/

/-- The symbol of the entry. -/
def rootSym : ByteArray := sym (mangle (nameStr LcnfProof.PassB.mainName))

/-- A VeIR program: the emitted functions (the functions of the model) and the parsed module. -/
structure VProg where
  /-- The functions of the model: the compiled declarations and their companions `f._clo`. -/
  fns : List MFunc
  /-- The declarations with a companion. -/
  cs : List Name
  ctx : WfIRContext OpCode
  mop : OperationPtr

/-- The module environment of the parsed module (the harness: functions with a body by symbol,
`pg_alloc` and `pg_unsupported` external). -/
def VProg.M (q : VProg) : ModuleEnv q.ctx := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop

/-- VeIR's start memory of the module with heap limit `l`. -/
def VProg.m₀ (q : VProg) (l : Nat) : MemoryState := MemoryState.ofModule q.M l

/-- The VeIR types of the module: LLVM's pointer type and the integer types of `w` bits. -/
def Tm : MTy → TypeAttr
  | .ptr => ⟨.llvmPointerType default, rfl⟩
  | .i w => ⟨.integerType (IntegerType.signless w), rfl⟩

theorem tm_ptr : ∃ pa : LLVM.PointerType, (Tm .ptr).val = .llvmPointerType pa := ⟨default, rfl⟩

theorem tm_int : ∀ w, ∃ sg : IntegerType.Signedness, (Tm (.i w)).val = .integerType ⟨w, sg⟩ :=
  fun _ => ⟨_, rfl⟩

/-- The model of the emitted program with closures (`knotCall2S`: the emitted functions,
their companions, `pg_apply_1` and `pg_alloc`), at fuel `k`, from VeIR's start memory, at
the entry. -/
noncomputable def VProg.model (q : VProg) (l k : Nat) : Interp (MemoryState × Array RuntimeValue) :=
  knotCall2S Tm q.fns k rootSym #[] (q.m₀ l)

/-- VeIR programs with heap limit `l`. `Eval` is VeIR's interpretation of the module at the entry
from its start memory; `Fails`: the model fails at every fuel. -/
def VeirL (l : Nat) : Lang where
  Prog := VProg
  Val := MemoryState × Array RuntimeValue
  Eval q r := interpretSym q.M rootSym #[] (q.m₀ l) = .ok r
  Fails q := ∀ k, ∃ op, q.model l k = .fail op

/-! ## The emitter -/

/-- The errors of the emitter and of VeIR's parser. -/
inductive EmitErr where
  | emit (e : CompileError)
  | parse (e : String)

/-- The declarations as the program. -/
abbrev pg (ds : Array (Decl .impure)) : PureVeir.Impure.IProg := IProg.ofDecls ds.toList

/-- The emitter on the declarations reachable from `mainName`. -/
def emitC (ds : Array (Decl .impure)) : Except CompileError Compiled :=
  compileProg (pg ds) [LcnfProof.PassB.mainName]

/-- The widths of the scalar fields chosen by the emitter. -/
def widthsOf (ds : Array (Decl .impure)) : List ((Name × Nat) × Nat) :=
  match emitC ds with
  | .ok C => C.widths
  | .error _ => []

/-- The runtime context of the program. -/
def rtD (ds : Array (Decl .impure)) : RtCtx := rtOf ds.toList (widthsOf ds)

instance (ds : Array (Decl .impure)) : NoKinds (rtD ds) := inferInstanceAs (NoKinds (rtOf ds.toList (widthsOf ds)))

/-- The declarations whose function the emitted module contains. -/
def emittedOf (ds : Array (Decl .impure)) (C : Compiled) : List Name :=
  (ds.toList.filter fun d =>
    (C.module.funcs.map (·.name)).contains (mangle (nameStr d.name))).map (·.name)

/-- The emitter followed by VeIR's parser on the printed module. -/
def emitCompile (ds : Array (Decl .impure)) : Except EmitErr VProg :=
  match emitC ds with
  | .error e => .error (.emit e)
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .error e => .error (.parse e)
    | .ok (ctx, mop) =>
      let cs := C.clos.map (·.2)
      .ok { fns := fns2 (pg ds) ds.toList (emittedOf ds C) cs, cs, ctx, mop }

/-- The signature check of the entry: a declaration with code, no parameter and a result
type with a representation. -/
def sigB (ds : List (Decl .impure)) : Bool :=
  match (IProg.ofDecls ds).decl? LcnfProof.PassB.mainName with
  | some d =>
    (match d.value with | .code _ => true | .extern _ => false) && d.params.isEmpty &&
      (match rtyOf d.type with | .ok _ => true | .error _ => false)
  | none => false

theorem sigB_sound {ds : List (Decl .impure)} (h : sigB ds = true) :
    ∃ d rt, SigT (IProg.ofDecls ds) LcnfProof.PassB.mainName d [] rt := by
  unfold sigB at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hp⟩, hr⟩ := h
    split at hr
    · rename_i rt hrt
      refine ⟨d, rt, hd, ?_, ?_, hrt⟩
      · split at hv
        · rename_i b hb; exact ⟨b, hb⟩
        · cases hv
      · have : d.params = #[] := by simpa using hp
        simp [this]; rfl
    · cases hr
  · cases h

/-- The checks on the compiled module: the companion targets are declarations (`closB`), the
shapes of the emitted functions and of `pg_apply_1`, `pg_alloc` external, VeIR's start memory. -/
def moduleB (l : Nat) (ds : Array (Decl .impure)) (q : VProg) : Bool :=
  closB ds.toList q.cs && shapesB q.M Tm (tyOf2 q.fns) q.fns &&
    funcShapedA q.M Tm tyPtrAll applyFnLit (vmList q.M applyFnLit) (ptrList q.M applyFnLit) &&
    (q.M.functions[sym "pg_alloc"]?).isNone && decide ((q.m₀ l).nextBase < 2 ^ 64)

/-- The checks on the program (the VeIR emitter's, evaluated by the kernel in its instances). -/
def progB (ds : Array (Decl .impure)) : Bool :=
  InFragment (rtD ds) (pg ds) ds.toList && srcProgB ds.toList && namesB2 ds.toList &&
    arB ds.toList && sigB ds.toList

/-- The check of the emitter pass: the program-side checks and the module-side checks on the
compiled module (evaluated, not kernel-reduced: the parser and VeIR's module environment use
`String` and `Std.HashMap` operations the kernel does not reduce). -/
def emitCheck (l : Nat) (ds : Array (Decl .impure)) : Bool :=
  progB ds && match emitCompile ds with
    | .ok q => moduleB l ds q
    | .error _ => false

/-- The relation of the emitter: the result word realises the λpure value (translated to the
copy) at the result representation of `mainName`. -/
def EmitRel (ds : Array (Decl .impure)) (v : LcnfProof.Impure.IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ d rt, SigT (pg ds) LcnfProof.PassB.mainName d [] rt ∧
    ∃ rv, r.2 = #[rv] ∧ Rv (rtD ds) r.1 rt (toPV v) rv

theorem alloc_moduleEnv (q : VProg)
    (h : (q.M.functions[sym "pg_alloc"]?).isNone = true) :
    ∀ a m, interpretSym q.M (sym "pg_alloc") a m = pgAlloc a m :=
  fun a m => interpretSym_eq_external _ (Option.isNone_iff_eq_none.mp h)
    (by
      have e : q.M.externals = PureVeirTest.VeirCheck.externals := rfl
      rw [e]; simp [PureVeirTest.VeirCheck.externals]) a m

theorem emitCompile_ok {ds : Array (Decl .impure)} {q : VProg} (h : emitCompile ds = .ok q) :
    ∃ C, emitC ds = .ok C ∧ q.fns = fns2 (pg ds) ds.toList (emittedOf ds C) q.cs := by
  unfold emitCompile at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h
      exact ⟨C, hC, rfl⟩

/-- **The emitter's theorem on the compiled program** (`pure_veir_correct2S`, with the
checks of `emitCheck` and the λpure copy of lean-to-lambdabox): (i) every run of the model fails
or returns a value related to the λpure result in an extension of the start memory with the heap
invariant; (ii) every terminating run of the model is VeIR's run. -/
theorem emit_correct {l : Nat} {ds : Array (Decl .impure)} {q : VProg} {n : Nat}
    {w : LcnfProof.Impure.IVal}
    (hk : emitCheck l ds = true) (hq : emitCompile ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    ∃ d rt, SigT (pg ds) LcnfProof.PassB.mainName d [] rt ∧
    (∀ k, OkOrFail (q.model l k)
      fun r => Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtD ds) r.1 rt (toPV w) rv) ∧
    (∀ k r, q.model l k = .ok r →
      interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtD ds) r.1 rt (toPV w) rv) := by
  unfold emitCheck at hk
  rw [hq] at hk
  simp only [Bool.and_eq_true, progB, moduleB] at hk
  obtain ⟨⟨⟨⟨⟨hfrag, hsrc⟩, hnames⟩, har⟩, hsig⟩, ⟨⟨⟨hcs, hsh⟩, hshA⟩, hpa⟩, hb⟩ := hk
  obtain ⟨d, rt, hsigT⟩ := sigB_sound hsig
  obtain ⟨C, -, hfns⟩ := emitCompile_ok hq
  have hw' := evalDecl_toPV_ok (progCorr_ofDecls ds) hw
  have hb' : (q.m₀ l).nextBase < 2 ^ 64 := of_decide_eq_true hb
  obtain ⟨hheap, hglob⟩ := ofModule_ok q.M l hb'
  rw [hfns] at hsh
  have H := pure_veir_correct2S (M := q.M) (widths := widthsOf ds) (m₀ := q.m₀ l)
    hfrag hsrc hnames hcs har tm_ptr tm_int hsh hshA (alloc_moduleEnv q hpa) hheap hglob hsigT hw'
  refine ⟨d, rt, hsigT, ?_, ?_⟩
  · intro k; have := H.1 k; rw [← hfns] at this; exact this
  · intro k r h; have := H.2 k r; rw [← hfns] at this; exact this h

/-- The emitter as a refinement pass. -/
def emitR (l : Nat) : PassR PureDL (VeirL l) where
  Err := EmitErr
  compile := emitCompile
  check := emitCheck l
  Rel := EmitRel
  correct := by
    intro ds q w hk hq ⟨n, hw⟩
    obtain ⟨d, rt, hsig, h1, h2⟩ := emit_correct hk hq hw
    by_cases hex : ∃ k r, q.model l k = .ok r
    · obtain ⟨k, r, hr⟩ := hex
      obtain ⟨hi, -, -, hR⟩ := h2 k r hr
      exact .inl ⟨r, hi, d, rt, hsig, hR⟩
    · refine .inr fun k => ?_
      rcases h1 k with hf | ⟨r, hr, -⟩
      · exact hf
      · exact absurd ⟨k, r, hr⟩ hex

/-- λpure has no allowed failure, so the emitter preserves allowed failures. -/
theorem emitR_failPres (l : Nat) : (emitR l).FailPres :=
  fun _ _ hf => hf.elim

end E2E
