import Middle.ComposeK.PrimP1.DivParts
import Middle.ComposeK.Iface18.Progs

/-!
# The source of `log2Main 6`

As `Iface18/ProgsGcd.lean`: Lean's declarations, with the theorems that they mention as axioms of the program.

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- `log2 n`. -/
def log2Main (n : Nat) : Nat := Nat.log2 n

set_option maxRecDepth 20000 in
#k16 log2Main 6

set_option maxRecDepth 20000 in
#ax_drop log2Drop := Middle.Prim.Log2.log2MainRoot

/-- The declarations of the view. -/
def log2D : List ConstantInfo := (log2MainP_decls.filter fun c => !log2Drop.contains c.name).map axOf

/-- The source of `log2Main 6` with the theorems as axioms of the program. -/
def log2A : FrontSrc :=
  ⟨log2MainP_names.filter fun n => !log2Drop.contains n, viewOf log2D log2MainP_ext log2MainP_inl, cfgK,
    log2MainS.e⟩

/-- Every declaration of the view is one of Lean's, or a theorem of Lean's as an axiom. -/
theorem mem_log2D {ci : ConstantInfo} (h : ci ∈ log2D) : ∃ c ∈ log2MainP_decls, ci = axOf c := by
  simp only [log2D, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

end Middle.Prim.Log2
