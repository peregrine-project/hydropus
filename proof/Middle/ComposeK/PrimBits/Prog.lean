import Middle.ComposeK.PrimP1.DivParts
import Middle.ComposeK.Iface18.Progs

/-!
# The sources of `landMain 6`, `lorMain 6`, `xorMain 6`

As `PrimP1/Log2/Prog.lean`: Lean's declarations, with the theorems that they mention as axioms of the program. The three
sources have the same declarations, those of `bitsMain`, and differ in the main term. So one environment serves all three.

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- `n &&& 3`. -/
def landMain (n : Nat) : Nat := Nat.land n 3
/-- `n ||| 3`. -/
def lorMain (n : Nat) : Nat := Nat.lor n 3
/-- `n ^^^ 3`. -/
def xorMain (n : Nat) : Nat := Nat.xor n 3
/-- The three, and the operations whose equations are checked with them (`Feat/PrimEq/NatLeaf.lean`). -/
def bitsMain (n : Nat) : Nat :=
  Nat.add (Nat.add (landMain n) (Nat.add (lorMain n) (xorMain n)))
    (Nat.shiftRight (Nat.shiftLeft (Nat.pow n 2) 1) 1)

set_option maxRecDepth 20000 in
#k16 bitsMain 6

#ax_drop bitsDrop := Middle.Prim.Bits.bitsMainRoot

/-- The declarations of the view. -/
def bitsD : List ConstantInfo := (bitsMainP_decls.filter fun c => !bitsDrop.contains c.name).map axOf

/-- The source with the theorems as axioms of the program and the main term `e`. -/
def bitsS (e : Lean.Expr) : FrontSrc :=
  ⟨bitsMainP_names.filter fun n => !bitsDrop.contains n, viewOf bitsD bitsMainP_ext bitsMainP_inl, cfgK, e⟩

/-- The source of the sum. -/
def bitsA : FrontSrc := bitsS bitsMainS.e

/-- Every declaration of the view is one of Lean's, or a theorem of Lean's as an axiom. -/
theorem mem_bitsD {ci : ConstantInfo} (h : ci ∈ bitsD) : ∃ c ∈ bitsMainP_decls, ci = axOf c := by
  simp only [bitsD, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

end Middle.Prim.Bits
