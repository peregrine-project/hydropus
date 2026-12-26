import Middle.RouteRR.Rc0.Emit
import Middle.RouteRR.RcB.Bod

/-!
# The counted emitter with borrowed parameters as the last step of the route

`Rc0/Emit.lean` for `compileProgRCB` with `projB = true`: borrowed parameters and projections, and the
inline fast path of `pg_dec`. The linked side `RcRt`, the emitted program `srcDs` (with every variable
bound once), the parsed module `VProgRC`, the start memory `EmitResRC` and the budget `RunCost` are
those of `Rc0`.

* `rcCheckB0 ds`: the computed check of the λpure program (`rcCheckBB` on `srcDs ds`); it implies
  `rcCheck0 ds` (`rcCheckB0_old`).
* `emitCompileRCB0 ds`: the renaming, `emitRCB0`, printed, and parsed by VeIR.
* `rcGateB0 ds q`: the computed checks of the emitted and of the parsed module.
* `VeirNumRCB0`: the conclusion: VeIR's run returns the box of the number and every heap object that
  the run allocated is freed, or the model of the module with borrowing fails at every fuel and level.
* `veirNumRCB0_of_pure`: from the λpure program to VeIR.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.Ren
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.RouteRR.RcB

open Middle.RouteRR.Rc0 (RcRt eV rcCheck0 VProgRC EmitResRC RunCost srcDs srcDs_of_check callDecl_srcRC)

/-- **The computed check of the λpure program**, for the emitter with borrowed parameters: on the
program `srcDs ds`, whose variables are bound once. -/
def rcCheckB0 (ds : Array (Decl .impure)) : Bool :=
  rcCheckBB eV LcnfProof.PassB.mainName (srcDs ds) true

/-- The check of `Rc0` is a part of `rcCheckB0`. -/
theorem rcCheckB0_old {ds : Array (Decl .impure)} (h : rcCheckB0 ds = true) : rcCheck0 ds = true :=
  (rcCheckBB_sound h).1

/-- **A program that passes the check without the renaming is emitted as it is.** -/
theorem srcDs_of_checkB {ds : Array (Decl .impure)}
    (h : rcCheckBB eV LcnfProof.PassB.mainName (wrapDs ds) true = true) : srcDs ds = wrapDs ds :=
  srcDs_of_check (rcCheckBB_sound h).1

/-- **Every program that passed still passes.** -/
theorem rcCheckB0_of_check {ds : Array (Decl .impure)}
    (h : rcCheckBB eV LcnfProof.PassB.mainName (wrapDs ds) true = true) : rcCheckB0 ds = true := by
  unfold rcCheckB0; rw [srcDs_of_checkB h]; exact h

/-- **The counted emitter with borrowed parameters and VeIR's parser.** -/
def emitCompileRCB0 (ds : Array (Decl .impure)) : Except EmitErr VProgRC :=
  match emitRCB0 eV LcnfProof.PassB.mainName (srcDs ds) true with
  | .error e => .error (.emit e)
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .error e => .error (.parse e)
    | .ok (ctx, mop) => .ok { C, ctx, mop }

/-- `rcParsedBB` with the knot's table computed once, not once for each function. -/
def rcParsed1BB {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (e : FVarId)
    (root : Name) (ds : List (Decl .impure)) (projB : Bool) (C : Compiled) : Bool :=
  let t := tableIB e root ds projB
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T t fn

theorem rcParsed1BB_eq {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) (C : Compiled) :
    rcParsed1BB M T e root ds projB C = rcParsedBB M T e root ds projB C := rfl

/-- **The computed checks of the emitted and of the parsed module.** The third part of `rcOutBB`, that every
function has a body, is a theorem (`rcOutBB_of_parts`). -/
def rcGateB0 (ds : Array (Decl .impure)) (q : VProgRC) : Bool :=
  let M := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop
  rcInlB eV LcnfProof.PassB.mainName (srcDs ds) true &&
    rcParsed1BB M E2E.Tm eV LcnfProof.PassB.mainName (srcDs ds) true q.C &&
    (M.functions[sym "pg_alloc"]?).isNone && (M.functions[sym "pg_free"]?).isNone

theorem emitCompileRCB0_ok {ds : Array (Decl .impure)} {q : VProgRC}
    (h : emitCompileRCB0 ds = .ok q) :
    emitRCB0 eV LcnfProof.PassB.mainName (srcDs ds) true = .ok q.C := by
  unfold emitCompileRCB0 at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h; exact hC

/-- **The conclusion**: VeIR's run of the module returns the box of `n` and every heap object that
the run allocated is freed, or the counted model of the module with borrowing (`knotRCN`) fails at
every fuel and level. The model runs the module's own `lean_nat_overflow_mul`
(`ovfOf`) and fails where that does not return the box of a product below `2^63` with only dead new objects. -/
def VeirNumRCB0 (rt : RcRt) (l : Nat) (ds : Array (Decl .impure)) (q : VProgRC) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN (ovfOf (q.M rt)) E2E.Tm fi
    (fueled fuel (tableIB eV LcnfProof.PassB.mainName (srcDs ds) true)) lv E2E.rootSym #[]
      (q.m₀ rt l) = .fail op

/-- **From the λpure program to VeIR**, with borrowed parameters. -/
theorem veirNumRCB0_of_pure (rt : RcRt) {l n : Nat} {ds : Array (Decl .impure)} {q : VProgRC}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hk : rcCheckB0 ds = true)
    (hq : emitCompileRCB0 ds = .ok q) (hg : rcGateB0 ds q = true) (hl : EmitResRC l q)
    (hcost : RunCost ds < 2 ^ 32) : VeirNumRCB0 rt l ds q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  simp only [rcGateB0, rcParsed1BB_eq, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hI, hP⟩, ha⟩, hf⟩ := hg
  have hO := rcOutBB_of_parts hk (emitCompileRCB0_ok hq) hI
  have hheap := ofModule_ok (q.M rt) l hl
  have hM : RcHandlers (q.M rt) :=
    rcHandlers_of_externals (Option.isNone_iff_eq_none.mp ha) rt.alloc
      (Option.isNone_iff_eq_none.mp hf) rt.free
  exact rcFrontB_interp ⟨tm_ptr, tm_int⟩ hM hk (emitCompileRCB0_ok hq) hO hP
    (callDecl_srcRC (rcCheckB0_old hk) hr) hcost hheap.1 hheap.2 (nla_ofModule (q.M rt) l)

end Middle.RouteRR.RcB
