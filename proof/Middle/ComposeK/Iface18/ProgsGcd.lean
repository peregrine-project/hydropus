import Middle.ComposeK.PrimP1.DivParts
import Middle.ComposeK.Iface18.Progs

/-!
# The source of `gcdMain 6`

The declarations are Lean's, with the theorems that they mention **as axioms of the program**, and without
what only proofs reach, as in `divA` (`EraseProof/MachineEnv/DivM0.lean`): Lean's proofs behind
`Nat.gcd` make 280 declarations. The axioms are declarations of the program that is compiled, not axioms of
the theorems here (`gcdA_axioms`).

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

/-- `gcd n 4`. -/
def gcdMain (n : Nat) : Nat := Nat.gcd n 4

set_option maxRecDepth 20000 in
#k16 gcdMain 6

set_option maxRecDepth 20000 in
#ax_drop gcdDrop := Middle.ComposeK.Iface18.gcdMainRoot

/-- The declarations of the view. -/
def gcdD : List ConstantInfo := (gcdMainP_decls.filter fun c => !gcdDrop.contains c.name).map axOf

/-- The source of `gcdMain 6` with the theorems as axioms of the program. -/
def gcdA : FrontSrc :=
  ⟨gcdMainP_names.filter fun n => !gcdDrop.contains n, viewOf gcdD gcdMainP_ext gcdMainP_inl, cfgK,
    gcdMainS.e⟩

/-- Every declaration of the view is one of Lean's, or a theorem of Lean's as an axiom. -/
theorem mem_gcdD {ci : ConstantInfo} (h : ci ∈ gcdD) : ∃ c ∈ gcdMainP_decls, ci = axOf c := by
  simp only [gcdD, List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

end Middle.ComposeK.Iface18
