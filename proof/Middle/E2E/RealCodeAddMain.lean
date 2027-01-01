import Middle.E2E.RealCodeAddRun
import Middle.E2E.RealCodeAddTable
import Middle.E2E.ByteTree

/-!
# The run of the emitted `main` of `add 2`, evaluated

`r1` is the result of the run of `main` from the start memory `m0`, written out: the memory `m1` and the address `65984` of the closure (`run1`).
The bytes of the memories are given by trees (`ByteTree.lean`). A run needs several declarations; each `steps_def` goes on where the last one stopped.
-/

set_option autoImplicit false

open PureVeir.WeakForm PureVeir.WeakForm.Example PureVeir.Compiler
open PureVeir.Proof.RcMain (tableC fueled)
open LcnfProof.PassB (mainName)

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

/-- The memory of a result. -/
def memOf {α : Type} : Veir.Interp (Veir.MemoryState × α) → Veir.MemoryState
  | .ok r => r.1
  | _ => Veir.MemoryState.empty

/-- The interpreter on the emitted functions. -/
noncomputable abbrev KA := runC TE 9 (fueled 60 tbl) failC 4 20

/-- An address as a value. -/
abbrev wA (n : ℕ) : Veir.RuntimeValue := .addr (.val ⟨UInt64.ofNat n⟩)

steps_def mS := startC (tbl.map (·.1)) (2 ^ 32)
theorem m0_eq : m0 = mS := by unfold m0; rw [tbl_eq, mS_eq]

steps_def r1a := KA (sym (mangle (nameStr mainName))) #[] mS
steps_def r1 := r1a
steps_def m1 := memOf r1

/-- `main` returns the address `65984`. -/
theorem run1 : KA (sym (mangle (nameStr mainName))) #[] mS = .ok (m1, #[wA 65984]) := by rw [r1a_eq, r1_eq]; rfl

theorem okThen_ok (m : Veir.MemoryState) (a : ℕ) (f : Veir.MemoryState → Bool) (ha : (UInt64.ofNat a).toNat = a) :
    okThen (.ok (m, #[wA a])) a f = f m := by
  simp [okThen, ha]

/-- The check from the evaluated runs. -/
theorem check_of (x : Fin 2) (m : Veir.MemoryState) (y : ℕ) (m' : Veir.MemoryState) (hb : arg x m1 = .ok (m, y))
    (h : KA (sym "pg_apply_1") #[wA 65984, wA y] m = .ok (m', #[wA (res x)])) : RunCheck x := by
  unfold RunCheck clientB
  rw [tbl_eq, m0_eq]
  show okThen (KA (sym (mangle (nameStr mainName))) #[] mS) 65984 _ = true
  rw [run1, okThen_ok _ _ _ (by decide)]
  simp only [hb]
  show okThen (KA (sym "pg_apply_1") #[wA 65984, wA y] m) (res x) _ = true
  rw [h, okThen_ok _ _ _ (res_toNat x)]
where
  res_toNat : ∀ x : Fin 2, (UInt64.ofNat (res x)).toNat = res x := by decide

end RealCode.Add
