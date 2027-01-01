import Middle.E2E.RealRelFix
import Middle.E2E.RealRelGen

/-!
# Test: the premises of `KleeneReal.Ev.natFixGo` hold for the declarations of a program with `WellFounded.Nat.fix`

Run from `proof/Middle`, after a build of the two imports: `lake env lean ../../tests/usage/FixUse.lean`.
-/
namespace FixUse
open KleeneReal Lean

def half (n : Nat) : Nat := if h : n < 2 then 0 else half (n - 2) + 1
termination_by n
decreasing_by exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_of_not_lt h)) Nat.zero_lt_two

-- the declarations that `half` and the rules need, as data
set_option linter.auxLemma false in
run_elab do
  let env ← getEnv
  let mut out : Array ConstantInfo := #[]
  let mut seen : NameSet := {}
  let mut todo := [``half, ``Nat.brecOn, ``Nat.below, ``PProd.mk, ``PUnit.unit, ``WellFounded.Nat.fix.go, ``WellFounded.Nat.fix._proof_1]
  repeat
    let n :: more := todo | break
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let c := NaturalModel.E4.Gen.modelDecl c
    out := out.push c
    let us := c.type.getUsedConstants ++ (match c with | .defnInfo d => d.value.getUsedConstants | .inductInfo i => (mkRecName i.name :: i.ctors).toArray | _ => .empty)
    todo := us.toList ++ todo
  addDecl <| .defnDecl { name := `FixUse.P, levelParams := .nil, type := mkApp (mkConst ``List (.cons .zero .nil)) (mkConst ``ConstantInfo), value := toExpr out.toList
                         hints := .abbrev, safety := .safe }

theorem fixD : FixDecls P where
  pair := by krfl
  view _ _ _ _ _ := by krfl
  ty _ _ _ := ⟨by krfl, by krfl, by krfl, by krfl⟩
  atom := ⟨by krfl, by krfl⟩
  unit := by krfl
  recB := by krfl
  ctors := by krfl
  below _ := by unfold DefIs; krfl
  go _ := by unfold DefIs; krfl
  brec _ := by unfold DefIs; krfl
  ar := ⟨by krfl, by krfl, by krfl⟩
  fixGo _ _ := by unfold DefIs; krfl
  fixAr := ⟨by krfl, by krfl⟩
  less _ := by krfl
end FixUse
