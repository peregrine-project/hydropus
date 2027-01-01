import Middle.Inline.Accept.Shapes
import Middle.Inline.Accept.Builds

/-!
# The check of the shapes accepts every function of a built module

* `buildFuncs_are`, `buildModule_are`: each function with a body is in the built module, with the layout `FnAre`.
* **`build_shapedA`, `build_shapedB`**: the checks `funcShapedA` and `funcShapedB` are true of it, if its calls have the result types `ty`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

variable {c c' : WfIRContext OpCode}

theorem buildFuncs_are {mb : BlockPtr} : ∀ {fns : List MFunc} {c : WfIRContext OpCode} {fs : List (String × OperationPtr)},
    buildFuncs mb fns c = some (c', fs) → mb.InBounds c.raw →
      More (· = mb) (fun _ => False) c c' ∧
        ∀ fn ∈ fns, fn.blocks ≠ [] → ∃ o, (fn.name, o) ∈ fs ∧ ∃ L P β0 βs, FnAre c' fn o L P β0 βs
  | [], c, fs, h, _ => by
    cases h
    exact ⟨.refl _, by simp⟩
  | fn :: fns, c, fs, h, hmb => by
    simp only [buildFuncs] at h
    split at h
    · rename_i c1 o hf
      split at h
      · rename_i c2 fs2 hr
        cases h
        obtain ⟨m1, h1⟩ := buildFunc_are hf hmb
        obtain ⟨m2, h2⟩ := buildFuncs_are hr (m1.ext.blk hmb)
        refine ⟨m1.trans m2 (fun _ _ h => h) (fun _ _ h => h), fun fn' hm hne => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · obtain ⟨L, P, β0, βs, h3, h4⟩ := h1 hne
          have hb : fn'.blocks.isEmpty = false := by simpa using hne
          exact ⟨o, by simp [hb], L, P, β0, βs, h3.more m2 h4 (fun h => h)⟩
        · obtain ⟨o', ho', hs⟩ := h2 fn' hm hne
          refine ⟨o', ?_, hs⟩
          split
          · exact ho'
          · exact List.mem_cons_of_mem _ ho'
      · cases h
    · cases h

/-- **Each function with a body is in the built module.** -/
theorem buildModule_are {m : MModule} {b : Built} (h : buildModule m = some b) : ∀ fn ∈ m.funcs, fn.blocks ≠ [] →
    ∃ f : FnOp b.ctx, b.functions[sym fn.name]? = some f ∧ ∃ L P β0 βs, FnAre b.ctx fn f.1 L P β0 βs := by
  have hall := h
  obtain ⟨c0, mop0, mb0, e1, e2, e3, -⟩ := create_ok
  unfold buildModule at h
  split at h
  · rw [e1] at h
    simp only [e2] at h
    split at h
    · rename_i c' fs hfs
      split at h
      · rename_i fs' hfs'
        cases h
        obtain ⟨_, h3⟩ := buildFuncs_are hfs e3
        intro fn hf hne
        obtain ⟨o, ho, hs⟩ := h3 fn hf hne
        rw [← mapM_asFn hfs'] at ho
        obtain ⟨⟨s, f⟩, hq, he⟩ := List.mem_map.1 ho
        cases he
        exact ⟨f, Built.lookup_mem hall hq, hs⟩
      · cases h
    · cases h
  · cases h

/-- The calls of `fn` have the result types that the checks ask. -/
def FnTyA (ty : ByteArray → Option MTy) (fn : MFunc) : Prop := ∀ b ∈ fn.blocks, ∀ op ∈ b.ops.toList, CallTyA ty op

/-- The functions of the run-time call only functions that return pointers. -/
theorem fnTyA_ptr {fn : MFunc} (h : FnCallTy tyPtrAll fn) : FnTyA tyPtrAll fn := fun b hb op hop => by
  have h1 := h b hb op hop
  cases op <;> first | exact h1 | trivial | exact (Option.some.inj (h1 (sym ""))).symm

/-- The other functions have no call through a pointer. -/
theorem fnTyA_plain {ty : ByteArray → Option MTy} {fn : MFunc} (h : FnCallTy ty fn) (hp : plainFn fn = true) : FnTyA ty fn := fun b hb op hop => by
  have h1 := h b hb op hop
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 hp b hb) op hop
  cases op <;> first | exact h1 | trivial | cases h2

/-- **The check with the operations of `pg_apply_1` accepts every function of a built module.** -/
theorem build_shapedA {m : MModule} {b : Built} (h : buildModule m = some b) {M : ModuleEnv b.ctx} (hM : M.functions = b.functions)
    {ty : ByteArray → Option MTy} {fn : MFunc} (hf : fn ∈ m.funcs) (hne : fn.blocks ≠ []) (hty : FnTyA ty fn) :
    funcShapedA M Tm ty fn (vmList M fn) (ptrList M fn) = true := by
  obtain ⟨f, h1, L, P, β0, βs, h2⟩ := buildModule_are h fn hf hne
  exact h2.shapedA (by rw [hM]; exact h1) rfl hty

/-- **The check of the other functions accepts them too**, if they have only its operations. -/
theorem build_shapedB {m : MModule} {b : Built} (h : buildModule m = some b) {M : ModuleEnv b.ctx} (hM : M.functions = b.functions)
    {ty : ByteArray → Option MTy} {fn : MFunc} (hf : fn ∈ m.funcs) (hne : fn.blocks ≠ []) (hty : FnCallTy ty fn) (hp : plainFn fn = true) :
    funcShapedB M Tm ty fn (vmList M fn) (ptrList M fn) = true := by
  rw [funcShaped_plain hp]
  exact build_shapedA h hM hf hne (fnTyA_plain hty hp)

end Middle.Inline.Accept
