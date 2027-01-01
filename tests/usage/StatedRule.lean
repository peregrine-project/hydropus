import Middle.Inline.Hyd.Statement

/-!
# The rule for theorems by their statement, by itself

Run from `proof/Middle` after `lake build Middle.Inline.Hyd.Statement`: `lake env lean ../../tests/usage/StatedRule.lean`. If the environment refuses the theorem with an axiom as its
proof, the theorem is an axiom. No program is known for which this happens, so the test makes an environment that has the name of the axiom already. The programs are in `StatedTest.lean`.
-/

open Lean Erasure Middle.Inline.Hyd Middle.Inline.Hyd.Statement

def prop : Lean.Expr := .sort .zero
/-- `def S : Prop := ∀ p : Prop, p → p`, no evident proposition. -/
def declS : ConstantInfo := .defnInfo {
  name := `S, levelParams := .nil, type := prop, value := .forallE `p prop (.forallE `h (.bvar 0) (.bvar 1) .default) .default, hints := .abbrev, safety := .safe }
/-- A theorem of a block of two. -/
def declT : TheoremVal := {
  name := `T, levelParams := .nil, type := .const `S .nil, value := .lam `p prop (.lam `h (.bvar 0) (.bvar 0) .default) .default, all := .cons `T (.cons `T' .nil) }
def view : EnvView := {
  find? := fun n => if n == `S then some declS else if n == `T then some (.thmInfo declT) else none
  isExtern := fun _ => false, inlineAttr? := fun _ => none, implementedBy? := fun _ => none }

/-- `T` after the declarations `before`: the theorems that entered by their statement, those that are axioms themselves, whether `T` is refused, and the names of the program. -/
def enter (before : List ConstantInfo) : Except String (String × String × Bool × String) := do
  let fs : List Nat := .cons 300 .nil
  let built ← (before ++ .cons declS .nil).foldlM (init := ({} : State).built) fun g ci => stepEntry (fun _ => none) fs g (.cons ci .nil)
  let s := Id.run <| step (m := Id) (fun _ f => f ()) view (fun _ => none) {} {} fs fs { built } (.cons (.thmInfo declT) .nil)
  return (toString s.axs.toList, toString s.plain, s.bad.contains `T, toString (s.built.1.map (·.name)))

def same (r : Except String (String × String × Bool × String)) (v : String × String × Bool × String) : Bool := match r with
  | .ok a => a == v
  | .error _ => false

#guard same (enter .nil) ("[T]", "[]", false, "[T, T._stated, S]")
-- the environment has the name of the axiom already, and the view does not know it
#guard same (enter (.cons (.axiomInfo { name := `T._stated, levelParams := .nil, type := prop, isUnsafe := false }) .nil)) ("[T]", "[T]", false, "[T, S, T._stated]")
-- the view has this name: the axiom gets the next one
#guard Prep.statedName? { view with find? := fun n => if n == `T._stated then some declS else view.find? n } `T == some `T._stated_1
