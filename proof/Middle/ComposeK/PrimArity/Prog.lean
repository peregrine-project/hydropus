import Middle.ComposeK.PrimP1.AxDrop
import Middle.ComposeK.Iface18.Progs

/-!
# The source of `arityMain 20`

A program with a kernel of three and one of five arguments: a full call of each, a partial application of the one with
five arguments, and the same kernel passed as a value. As `PrimP1/Log2/Prog.lean`: Lean's declarations, with the theorems
that they mention as axioms of the program.

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- A function of two arguments on two numbers. -/
def app2 (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b
/-- A function of five arguments on five numbers. -/
def app5 (f : Nat → Nat → Nat → Nat → Nat → Nat) (a b c d e : Nat) : Nat := f a b c d e

/-- `(n - 4) >>> 1`, then three times `((n - 7) * 5 + 3) >>> 2`: a full call, a partial application, a value. -/
def arityMain (n : Nat) : Nat :=
  Nat.add (Prim.subShift n 4 1)
    (Nat.add (Prim.subMulAddShift n 7 5 3 2)
      (Nat.add (app2 (Prim.subMulAddShift n 7 5) 3 2) (app5 Prim.subMulAddShift n 7 5 3 2)))

example : arityMain 20 = 59 := rfl

set_option maxRecDepth 20000 in
#k16 arityMain 20

set_option maxRecDepth 20000 in
#ax_drop arityDrop := Middle.Prim.Arity.arityMainRoot

/-- The declarations of the view. -/
def arityD : List ConstantInfo := (arityMainP_decls.filter fun c => !arityDrop.contains c.name).map axOf

/-- The source of `arityMain 20` with the theorems as axioms of the program. -/
def arityA : FrontSrc :=
  ⟨arityMainP_names.filter fun n => !arityDrop.contains n, viewOf arityD arityMainP_ext arityMainP_inl, cfgK,
    arityMainS.e⟩

/-- Every declaration of the view is one of Lean's, or a theorem of Lean's as an axiom. -/
theorem mem_arityD {ci : ConstantInfo} (h : ci ∈ arityD) : ∃ c ∈ arityMainP_decls, ci = axOf c := by
  simp only [arityD, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

/-- Both kernels are operations of the program without code. -/
example : [``Prim.subShift, ``Prim.subMulAddShift].all (fun n => arityA.view.isExtern n && arityA.names.contains n) = true := by
  decide +kernel

end Middle.Prim.Arity
