import Middle.ComposeK.Iface18.Repl

/-!
# The programs `constFoldMain` and `rbLtMain`, with short proofs behind the comparisons

As `Repl.lean`, for the two larger programs. Each has its own environment, since the kernel's run of the
generator has a cost that grows with the square of the number of declarations.

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivRepl

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

set_option maxRecDepth 20000 in
#repl_prog cfT := Middle.ComposeK.Iface18.constFoldMainRoot
  (Nat.zero_le EraseProof.MachineEnv.DivRepl.zero_le)
  (Nat.succ_le_succ EraseProof.MachineEnv.DivRepl.succ_le_succ)
  (Nat.le_of_ble_eq_true EraseProof.MachineEnv.DivRepl.le_of_ble_eq_true)
  (Nat.ble_self_eq_true EraseProof.MachineEnv.DivRepl.ble_self_eq_true)
  (Nat.ble_succ_eq_true EraseProof.MachineEnv.DivRepl.ble_succ_eq_true)
  (Nat.ble_eq_true_of_le EraseProof.MachineEnv.DivRepl.ble_eq_true_of_le)
  (noConfusion_of_Nat.aux EraseProof.MachineEnv.DivRepl.noConfusion_aux)
  (Nat.eq_of_beq_eq_true Middle.ComposeK.Iface18.eqOfBeq)
  (Nat.ne_of_beq_eq_false Middle.ComposeK.Iface18.neOfBeq)

set_option maxRecDepth 20000 in
#repl_prog rbT := Middle.ComposeK.Iface18.rbLtMainRoot
  (Nat.zero_le EraseProof.MachineEnv.DivRepl.zero_le)
  (Nat.succ_le_succ EraseProof.MachineEnv.DivRepl.succ_le_succ)
  (Nat.le_of_ble_eq_true EraseProof.MachineEnv.DivRepl.le_of_ble_eq_true)
  (Nat.ble_self_eq_true EraseProof.MachineEnv.DivRepl.ble_self_eq_true)
  (Nat.ble_succ_eq_true EraseProof.MachineEnv.DivRepl.ble_succ_eq_true)
  (Nat.ble_eq_true_of_le EraseProof.MachineEnv.DivRepl.ble_eq_true_of_le)
  (noConfusion_of_Nat.aux EraseProof.MachineEnv.DivRepl.noConfusion_aux)
  (Nat.eq_of_beq_eq_true Middle.ComposeK.Iface18.eqOfBeq)
  (Nat.ne_of_beq_eq_false Middle.ComposeK.Iface18.neOfBeq)

/-- The declarations of the view of `constFoldMain`. -/
def cfD : List ConstantInfo := replDecls cfT_R cfT_drop constFoldMainP_decls

/-- `constFoldMain 1`. -/
def cfP : FrontSrc :=
  ⟨constFoldMainP_names.filter fun n => !cfT_drop.contains n,
    viewOf cfD constFoldMainP_ext constFoldMainP_inl, cfgK, atN ``constFoldMain 1⟩

/-- The declarations of the view of `rbLtMain`. -/
def rbD : List ConstantInfo := replDecls rbT_R rbT_drop rbLtMainP_decls

/-- `rbLtMain 2`. -/
def rbP : FrontSrc :=
  ⟨rbLtMainP_names.filter fun n => !rbT_drop.contains n,
    viewOf rbD rbLtMainP_ext rbLtMainP_inl, cfgK, atN ``rbLtMain 2⟩

end Middle.ComposeK.Iface18
