import Middle.E2E.RealTypedCmd

/-!
# The identity as a typed program

The output of the eraser does not declare `Nat`, and the check adds the declaration of `Nat` that the eraser gives for `Nat.succ` (`withNat`).
`idn_code` is about the code emitted for the output with this declaration. `names_eraser` and `names_added` show the difference that it makes in
pass B: one more declaration, the function for the constructor `Nat.succ`, and another number in the name of `idN`.
-/

set_option autoImplicit false

namespace KleeneReal.Id
open Lean
open NaturalModel.E4.Gen
open NaturalModel.E4.Gen.KernelRun (cfgK)

/-- The program. -/
def idN : ℕ → ℕ := fun n => n

#realize idn := idN

/-- The output of the eraser on the identity does not declare `Nat`, and the names of the declarations that pass B returns for it. -/
theorem names_eraser : (runData idn_view cfgK (.const ``idN .nil)).map (fun r =>
      (natId? idn_P r.2.2.2.1, (declsOf r.2.2.2.1 r.2.2.2.2).map (·.name))) =
    some (none, .num `passB.lam 0 :: .str (.num `passB.c 0) "idN" :: `passB.main :: `passB.box :: .nil) := by krfl

/-- The names of the declarations that pass B returns for the output with `Nat`. -/
theorem names_added : (declsOf idn_out.1 idn_out.2.1).map (·.name) =
    .num `passB.lam 0 :: .str (.num `passB.c 1) "idN" :: `passB.main :: `passB.box :: .num (.num (.num `passB.ctor 0) 0) 1 :: .nil := by krfl

end KleeneReal.Id
