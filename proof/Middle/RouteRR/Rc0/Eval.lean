import Middle.RouteRR.Rc0.Emit
import PureVeirTest.RCHarness

/-!
# The conditions on the emitted text, evaluated

`emitRCEval`: the conditions `rcGate0` and `EmitResRC` and VeIR's run, for `#guard_msgs`: they go through
VeIR's `partial` parser and the emitter, which the kernel cannot run.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.RouteRR.Rc0

/-- The linked side of the test harness: `pg_alloc` and `pg_free` are the two models. -/
def rtH : RcRt := ⟨PureVeirTest.VeirCheck.externalsRC, rfl, rfl⟩

/-- VeIR's run of the module: the number whose box it returns, the heap objects that the run
allocated, and how many of them are live at the end. -/
def veirRunRC (l : Nat) (q : VProgRC) : String :=
  let m := q.m₀ rtH l
  match Veir.interpretSym (q.M rtH) E2E.rootSym #[] m with
  | .ok (m', rs) => match rs with
    | #[.addr (.val p)] =>
      let new := (m'.objects.toList.drop m.objects.size).filter fun o => o.frame.isNone
      s!"value {if p.address.toNat % 2 == 1 then toString (p.address.toNat / 2) else "not a box"}, \
        allocated {new.length}, live {(new.filter (·.live)).length}"
    | _ => "unexpected result"
  | .ub _ => "undefined behaviour"
  | .fail _ => "failure"

/-- The three conditions on the emitted text, and VeIR's run. -/
def emitRCEval (l : Nat) (ds : Array (Decl .impure)) : String :=
  match emitCompileRC0 ds with
  | .error _ => "not emitted"
  | .ok q =>
    let res := decide ((Veir.MemoryState.ofModule
      (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase < 2 ^ 64)
    s!"rcGate0 {rcGate0 ds q}, EmitResRC {res}, {veirRunRC l q}"

end Middle.RouteRR.Rc0
