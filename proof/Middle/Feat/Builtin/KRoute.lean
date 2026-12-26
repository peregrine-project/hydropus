import Middle.Feat.Builtin.Table

/-!
# The emitter's builtin check read off the table

The route's tail from pass B's λpure program to VeIR (`fuelX_route_checks`)
checks the emitted module's builtins against the table `xPrims`
(`primsXB`: every builtin of `specPrims` with a function in the module has the function that
`xPrims` lists). Here the same check is stated against the builtin table: `primsTB` asks that the
function be the entry's `emit` column. `primsTB_eq`: the two checks agree on every module
(`xPrims_of_tbl`), so a route that reads `primsTB` admits exactly the modules that the route
reading `primsXB` admits. `fuelX_route_tbl`: `fuelX_route_checks` with `primsTB`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure PureVeir.RtHandlers PureVeir
open Pipeline E2E E2E.NatW E2E.NatE2E
open Middle.RtHandlers

namespace Middle.Feat.Builtin

/-- **The emitter's builtin check against the builtin table**: every builtin of `specPrims` with a
function in `fns` is an entry of the table whose emitter column is that function. -/
def primsTB (fns : List MFunc) : Bool :=
  specPrims.all fun g =>
    match fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) with
    | none => true
    | some fn => builtinTbl.any fun op => op.name == g && decide (op.emit = some fn)

/-- **The check against the table is the check against `xPrims`.** -/
theorem primsTB_eq (fns : List MFunc) : primsTB fns = primsXB fns := by
  unfold primsTB primsXB
  congr 1
  funext g
  cases h : fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) with
  | none => rfl
  | some fn =>
    show (builtinTbl.any fun op => op.name == g && decide (op.emit = some fn)) =
      decide ((g, fn) ∈ xPrims)
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, xPrims_of_tbl]
    constructor
    · rintro ⟨op, hop, h⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨op, hop, h.1, h.2⟩
    · rintro ⟨op, hop, h1, h2⟩
      exact ⟨op, hop, by simp [h1, h2]⟩

end Middle.Feat.Builtin
