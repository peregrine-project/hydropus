import Pipeline.Spec.Statements
import Middle.RouteRR.Rc0.Rename
import Middle.RouteRR.Rc0.Cost
import Middle.RouteRR.Rc0.Mod

/-!
# The counted emitter as the last step of the route

* `RcRt`: the linked side: `pg_alloc` is `pgAlloc` and `pg_free` is `pgFreeModel`; the other
  externals are arbitrary, because the emitted functions of a checked program do not need them.
* `srcDs ds`: the program that is emitted: `wrapDs ds`, with every variable bound once if the check
  rejects it as it is.
* `rcCheck0 ds`: the computed check of the λpure program (`rcCheckB` on `srcDs ds`).
* `emitCompileRC0 ds`: the renaming, the erased arguments bound, the unreached declarations dropped,
  `compileProgRC`, printed, and parsed by VeIR.
* `rcGate0 ds q`: the computed checks of the parsed module (`modShapesB`, `pg_alloc` and `pg_free`
  without a body); the checks of the emitted module (`rcTypB`, `rcModB`) are theorems (`Mod.lean`).
* `VeirNumRC0`: the conclusion: VeIR's run of the module returns the box of the number **and every
  heap object that the run allocated is freed**, or the model fails at every fuel and level.
* `veirNumRC0_of_pure`: from the λpure program to VeIR.

The second alternative of `VeirNumRC0` also covers a run that needs a number of `2^63` or more; in
`VeirNum` the runtime's big numbers cover it.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.RouteRR.Rc0

/-! ## The linked side, the emitter and its checks -/

/-- **The linked side of the counted module**: the allocator and the release function. -/
structure RcRt where
  ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
  alloc : ext (sym "pg_alloc") = some pgAlloc
  free : ext (sym "pg_free") = some pgFreeModel

/-- The variable that stands for an erased argument. -/
def eV : FVarId := ⟨`rcFront.erased⟩

/-- **The program that the counted emitter gets**: the front's program with its wrappers, and with every
variable bound once if the check rejects it as it is (`Rename.lean`). -/
def srcDs (ds : Array (Decl .impure)) : List (Decl .impure) :=
  srcRC eV LcnfProof.PassB.mainName (wrapDs ds)

/-- **The computed check of the λpure program.** -/
def rcCheck0 (ds : Array (Decl .impure)) : Bool :=
  rcCheckB eV LcnfProof.PassB.mainName (srcDs ds)

/-- **A program that passes the check without the renaming is emitted as it is.** -/
theorem srcDs_of_check {ds : Array (Decl .impure)}
    (h : rcCheckB eV LcnfProof.PassB.mainName (wrapDs ds) = true) : srcDs ds = wrapDs ds :=
  srcRC_of_check h

/-- **Every program that passed still passes.** -/
theorem rcCheck0_of_check {ds : Array (Decl .impure)}
    (h : rcCheckB eV LcnfProof.PassB.mainName (wrapDs ds) = true) : rcCheck0 ds = true := by
  unfold rcCheck0; rw [srcDs_of_check h]; exact h

/-- The emitted module and the module that VeIR's parser returns. -/
structure VProgRC where
  C : Compiled
  ctx : WfIRContext OpCode
  mop : OperationPtr

/-- The parsed module with the externals of the linked side. -/
abbrev VProgRC.M (q : VProgRC) (rt : RcRt) : ModuleEnv q.ctx := modRtN q.ctx q.mop rt.ext

/-- VeIR's start memory with heap limit `l`. -/
abbrev VProgRC.m₀ (q : VProgRC) (rt : RcRt) (l : Nat) : MemoryState := MemoryState.ofModule (q.M rt) l

/-- **The counted emitter and VeIR's parser.** -/
def emitCompileRC0 (ds : Array (Decl .impure)) : Except EmitErr VProgRC :=
  match emitRC0 eV LcnfProof.PassB.mainName (srcDs ds) with
  | .error e => .error (.emit e)
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .error e => .error (.parse e)
    | .ok (ctx, mop) => .ok { C, ctx, mop }

/-- `rcParsedB` with the knot's table computed once, not once for each function. -/
def rcParsed1B {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (e : FVarId)
    (root : Name) (ds : List (Decl .impure)) (C : Compiled) : Bool :=
  let t := tableG e root ds
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T t fn

theorem rcParsed1B_eq {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (e : FVarId)
    (root : Name) (ds : List (Decl .impure)) (C : Compiled) :
    rcParsed1B M T e root ds C = rcParsedB M T e root ds C := rfl

/-- **The computed checks of the parsed module.** The check `rcOutB` of the emitted module is a theorem
(`Typ.rcOutB_of_check`). -/
def rcGate0 (ds : Array (Decl .impure)) (q : VProgRC) : Bool :=
  let M := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop
  rcParsed1B M E2E.Tm eV LcnfProof.PassB.mainName (srcDs ds) q.C &&
    (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone

/-- The resource condition: VeIR's start memory lies below `2^64` (`EmitRes`). -/
def EmitResRC (l : Nat) (q : VProgRC) : Prop :=
  (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase < 2 ^ 64

/-- **The references that the run creates**, bounded: the counters are 32-bit words. -/
noncomputable def RunCost (ds : Array (Decl .impure)) : Nat :=
  runCost eV LcnfProof.PassB.mainName (srcDs ds)

/-- A computation, at the fuel `n`, that gives `RunCost ds < 2^32`. -/
def runCost0B (n : Nat) (ds : Array (Decl .impure)) : Bool :=
  runCostE n eV LcnfProof.PassB.mainName (srcDs ds)

theorem runCost0B_sound {n : Nat} {ds : Array (Decl .impure)} (h : runCost0B n ds = true) :
    RunCost ds < 2 ^ 32 := by
  unfold runCost0B at h
  rw [runCostE_eq] at h
  exact runCostB_sound h

/-- `rcCheck0 ds && runCost0B n ds`, with one evaluation of the check when `ds` needs no renaming. -/
def rcPassB (n : Nat) (ds : Array (Decl .impure)) : Bool :=
  if rcCheckB eV LcnfProof.PassB.mainName (wrapDs ds) then
    runCostE n eV LcnfProof.PassB.mainName (wrapDs ds)
  else rcCheck0 ds && runCost0B n ds

theorem rcPassB_sound {n : Nat} {ds : Array (Decl .impure)} (h : rcPassB n ds = true) :
    rcCheck0 ds = true ∧ runCost0B n ds = true := by
  unfold rcPassB at h
  split at h
  · rename_i hc
    exact ⟨rcCheck0_of_check hc, by unfold runCost0B; rw [srcDs_of_check hc]; exact h⟩
  · exact Bool.and_eq_true_iff.1 h

theorem emitCompileRC0_ok {ds : Array (Decl .impure)} {q : VProgRC} (h : emitCompileRC0 ds = .ok q) :
    emitRC0 eV LcnfProof.PassB.mainName (srcDs ds) = .ok q.C := by
  unfold emitCompileRC0 at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h; exact hC

/-! ## The conclusion -/

/-- **The conclusion**: VeIR's run of the module returns the box of `n` and every heap object that
the run allocated is freed, or the counted model fails at every fuel and level. The model runs the module's own `lean_nat_overflow_mul`
(`ovfOf`) and fails where that does not return the box of a product below `2^63` with only dead new objects. -/
def VeirNumRC0 (rt : RcRt) (l : Nat) (ds : Array (Decl .impure)) (q : VProgRC) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRC (ovfOf (q.M rt)) E2E.Tm fi
    (fueled fuel (tableG eV LcnfProof.PassB.mainName (srcDs ds))) lv E2E.rootSym #[] (q.m₀ rt l) =
      .fail op

/-! ## From λpure to VeIR -/

/-- **From the λpure program to VeIR.** -/
theorem veirNumRC0_of_pure (rt : RcRt) {l n : Nat} {ds : Array (Decl .impure)} {q : VProgRC}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheck0 ds = true)
    (hq : emitCompileRC0 ds = .ok q) (hg : rcGate0 ds q = true) (hl : EmitResRC l q)
    (hcost : RunCost ds < 2 ^ 32) : VeirNumRC0 rt l ds q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  simp only [rcGate0, rcParsed1B_eq, Bool.and_eq_true] at hg
  obtain ⟨⟨hP, ha⟩, hf⟩ := hg
  have hO := Typ.rcOutB_of_check hk (emitCompileRC0_ok hq)
  have hheap := ofModule_ok (q.M rt) l hl
  have hM : RcHandlers (q.M rt) :=
    rcHandlers_of_externals (Option.isNone_iff_eq_none.mp ha) rt.alloc
      (Option.isNone_iff_eq_none.mp hf) rt.free
  exact rcFront_interp ⟨tm_ptr, tm_int⟩ hM hk (emitCompileRC0_ok hq) hO hP
    (callDecl_srcRC hk hr) hcost hheap.1 hheap.2

end Middle.RouteRR.Rc0
