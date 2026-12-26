import EraseProof.Machine.ResMA
import EraseProof.MachineEnv.Eval
import EraseProof.MachineEnv.EvalFront

/-!
# `TableOK` from the hypotheses on the evaluation environment

`tableOK_of`: the hypothesis `TableOK` of `resMA_of_eval` follows from three fields of `MachineSrc`
that speak about the evaluation environment `σ`: the constants of the kernel table are plain
(`TablePlain`), and `Nat` and `Bool` are declared as in Lean (`NatDecl`, `BoolDecl`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv

namespace EraseProof.Machine

/-- `TableOK` from `TablePlain`, `NatDecl` and `BoolDecl`. -/
theorem tableOK_of {σ : EvalEnv} (hT : TablePlain σ) (hN : NatDecl σ) (hB : BoolDecl σ) :
    TableOK σ where
  noArity c op hk := (hT c op hk).arity
  zero := by
    obtain ⟨⟨cv, hcv, -, hN', -⟩, -⟩ := hN
    exact ⟨cv, hcv, hN'⟩
  succ := by
    obtain ⟨-, ⟨cv, hcv, -, hN', -⟩⟩ := hN
    exact ⟨cv, hcv, hN'⟩
  bool := hB

/-- `TableOK` on the closure of `Nat.ble 1 2`, a Lean program of the `.machine` front. -/
theorem tableOK_ble : TableOK (evalEnvOf viewBle Middle.FrontProg.Inst.cfgK ble_decls) :=
  let h := bleSigmaHyp
  tableOK_of h.1 h.2.1 h.2.2

/-- **`TableOK` under K1's source hypotheses**: every environment with `MachineSrc` satisfies the
hypothesis of `resMA_of_eval`. -/
theorem tableOK_of_machineSrc {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {σ : EvalEnv} (h : MachineSrc E B lps σ) : TableOK σ :=
  tableOK_of h.table h.natDecl h.boolDecl

/-- `TableOK` on the front program `k1ops 2` (`Nat.add`, `Nat.beq`, `Nat.ble`). -/
theorem tableOK_ops :
    ∃ p : Pipeline.FrontProg, p.P = opsS.P ∧ p.view = opsS.view ∧ p.cfg = opsS.cfg ∧
      p.e = opsS.e ∧ MachineSrc p.E p.B p.lps p.σ ∧ TableOK p.σ := by
  obtain ⟨p, h1, h2, h3, -, h5, -, h7⟩ := opsMachineSrc
  exact ⟨p, h1, h2, h3, h5, h7, tableOK_of_machineSrc h7⟩

end EraseProof.Machine
