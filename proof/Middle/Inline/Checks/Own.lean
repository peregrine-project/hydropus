import Middle.Inline.Big.Route

/-!
# The own number functions have their shapes in every built module of the route

`own_shaped` is what the check `ownShapesB` is used for, without a computation on the built module: the functions are fixed, so their calls and
bodies are checked once here, and `build_shaped` gives the shapes.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-- What `ownShapesB` is used for, as a proposition. -/
def OwnShapedT {c : WfIRContext OpCode} (M : ModuleEnv c) (T : MTy → TypeAttr) : Prop :=
  ∀ fn ∈ NumAlloc.ownFns, FuncShapedC M T NumAlloc.ownTy fn

/-- `CallTy` as a check, for the operations of the own functions. -/
def callTyB (ty : ByteArray → Option MTy) : MOp → Bool
  | .call _ rty f _ => decide (ty (sym f) = some rty)
  | .callInd .. => false
  | _ => true

theorem callTyB_sound {ty : ByteArray → Option MTy} {o : MOp} (h : callTyB ty o = true) : CallTy ty o := by
  cases o <;> simp_all [callTyB, CallTy]

theorem own_callTy : ∀ fn ∈ NumAlloc.ownFns, FnCallTy NumAlloc.ownTy fn := by
  have h : (NumAlloc.ownFns.all fun fn => fn.blocks.all fun b => b.ops.toList.all (callTyB NumAlloc.ownTy)) = true := by
    decide +kernel
  intro fn hfn b hb o ho
  exact callTyB_sound (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h fn hfn) b hb) o ho)

theorem own_body : ∀ fn ∈ NumAlloc.ownFns, fn.blocks ≠ [] := by
  have h : (NumAlloc.ownFns.all fun fn => !fn.blocks.isEmpty) = true := by decide +kernel
  intro fn hfn
  simpa using List.all_eq_true.1 h fn hfn

theorem own_mem {d on lp : Bool} {C : Compiled} : ∀ fn ∈ NumAlloc.ownFns, fn ∈ (Middle.Inline.Big.bigC d on lp C).module.funcs :=
  fun _ h => List.mem_append_right _ (List.mem_append_left _ h)

/-- **The own functions have their shapes in every built module of the route**: no check. -/
theorem own_shaped {d on lp : Bool} {C : Compiled} {b : Built} (hb : buildModule (Middle.Inline.Big.bigC d on lp C).module = some b)
    {M : ModuleEnv b.ctx} (hM : M.functions = b.functions) : OwnShapedT M Tm :=
  fun fn h => build_shaped hb hM (own_mem fn h) (own_body fn h) (own_callTy fn h)

end Middle.Inline.Checks
