import EraseProof.MachineEnv.EvalAll

/-!
# The five test programs at `nat := .machine`

The programs that show the premises of the K1 pass are satisfiable: `Nat.ble 1 2`, `5`,
`2 ^ 62 + 1` (a literal above `machineMaxLiteral`, erased by `litBig`), one `Nat.casesOn` at `3`
and one structural recursion on `Nat` at `2`.

`CollectMHyp` asks the program `P` to declare `natMachineDeps` (`Nat.add`, `Nat.shiftLeft`,
`Nat.beq`, `Nat.sub`, `Bool`). Each program's `P` is therefore the closure (by `#fh_prog`)
of a root that mentions the program's definition and the four operations
(`k1nvOps`); the main term is a term over that `P`, and `collectDepsMachine` computes the part
of `P` it reaches. The literals `5` and `2 ^ 62 + 1` are main terms over the program
`allS` (the closure of `k1all`). The configuration is `cfgK` (`nat := .machine`,
`extern := .preferAxiom`).

The table operations the programs declare are `Nat.ble`, `Nat.beq`, `Nat.add`, `Nat.sub`,
`Nat.shiftLeft` (with `Nat.mul` and `Nat.pred`), whose `MachineSrc` checks hold by kernel
evaluation; none of the fuel-recursion operations is declared.

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv

namespace EraseProof.Machine.NV

/-- `Nat.ble 1 n`. -/
def k1nvBle (n : Nat) : Bool := Nat.ble 1 n

/-- One `Nat.casesOn`: `0 ↦ 7`, `m + 1 ↦ m`. -/
def k1nvCases (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) n 7 (fun m => m)

/-- One structural recursion on `Nat`: `2 * n` by successors. -/
def k1nvRec : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (Nat.succ (k1nvRec n))

/-- `Nat.ble 1 2`, as elaborated (`#k1_data`). -/
def eBle : Lean.Expr := ble_e

/-- The literal `5`. -/
def eFive : Lean.Expr := .lit (.natVal 5)

/-- The literal `2 ^ 62 + 1`, above `machineMaxLiteral = 2 ^ 62 - 1`. -/
def eBig : Lean.Expr := .lit (.natVal (2 ^ 62 + 1))

/-- `k1nvCases 3`. -/
def eCases : Lean.Expr := .app (.const ``k1nvCases List.nil) (.lit (.natVal 3))

/-- `k1nvRec 2`. -/
def eRec : Lean.Expr := .app (.const ``k1nvRec List.nil) (.lit (.natVal 2))

/-- The four operations of `natMachineDeps` on `n`: `(n + 1) <<< 1 - 1`. -/
def k1nvOps (n : Nat) : Nat := Nat.sub (Nat.shiftLeft (Nat.add n 1) 1) 1

/-- The root of the program of `k1nvCases 3`. -/
def k1nvCRoot (n : Nat) : Bool := Nat.beq (k1nvCases n) (k1nvOps n)

/-- The root of the program of `k1nvRec 2`. -/
def k1nvRRoot (n : Nat) : Bool := Nat.beq (k1nvRec n) (k1nvOps n)

/-- The root of the program of `Nat.ble 1 2`. -/
def k1nvBRoot (n : Nat) : Bool := Nat.beq (k1nvOps n) 5 && k1nvBle n

#fh_prog nvcP := EraseProof.Machine.NV.k1nvCRoot 3
#fh_prog nvrP := EraseProof.Machine.NV.k1nvRRoot 2
#fh_prog nvbP := EraseProof.Machine.NV.k1nvBRoot 2

/-- The front source of `k1nvCases 3`. -/
def casesS : FrontSrc :=
  ⟨nvcP_names, viewOf nvcP_decls nvcP_ext nvcP_inl, cfgK, eCases⟩

/-- The front source of `k1nvRec 2`. -/
def recS : FrontSrc :=
  ⟨nvrP_names, viewOf nvrP_decls nvrP_ext nvrP_inl, cfgK, eRec⟩

/-- The front source of `Nat.ble 1 2`. -/
def bleS' : FrontSrc :=
  ⟨nvbP_names, viewOf nvbP_decls nvbP_ext nvbP_inl, cfgK, eBle⟩

end EraseProof.Machine.NV
