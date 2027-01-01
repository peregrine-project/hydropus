import Hydropus.Univ.PartialWriter

/-!
# Other calls in nested fixpoints: each accepted function ends

The function `const` with an emitted body that has two nested fixpoints, or two equations for one variable. The test puts each function and each variable
of the scope at the call. The writer makes a tree for it with true judgements, but with **claimed** steps to a smaller argument: each equation of the
branches, in both directions, with the field of its constructor or with the argument of the call itself. So only the check of the argument can refuse
the tree. Each emitted function that the checker accepts is evaluated and ends. The last test gives the head form arguments that are no values and are
not used by the function.
-/

set_option linter.auxLemma false

open Lean Hydropus Hydropus.Univ Erasure EraseProof _root_.NaturalModel.E4.Gen _root_.NaturalModel.E4.Gen.Mach GenMachTest
open Pm.NaturalModel.E4.Gen Pm.Metalean.StructSemantics.Cert Pm.Metalean.StructSemantics.Cert.Gen
open _root_.NaturalModel.Struct3.Anon (mapLenvA)
open _root_.NaturalModel.Struct3.EmitTLP (lbEqB)

namespace Hydropus.Univ.RecAttackNest

def down : Nat → Nat
  | 0 => 0
  | n + 1 => down n
def const (_ : Nat) : Nat := 0
def prog : Nat := const (down 2)

/-- Claimed steps: for each number, the place of an equation, its direction, and whether the field is the argument of the call. -/
def claim {ζ : Metalean.Sigs} {E : Metalean.Env ζ} (steps : List (ℕ × Bool × Bool)) : PathF E := fun Γ eqs _ x => steps.mapM fun (k, flip, own) => do
  let some (p, q) := eqs[k]? | throw "no equation"
  let .ctor (ι := ι) η s c ls ps fs rs := if flip then p else q | throw "no constructor"
  unless (ι.ctors s c).nrecFields = 1 ∧ (ι.ctors s c).nfields = 0 ∧ ι.nparams = 0 do throw "no field"
  let rs := if own then fun _ => x else rs
  let z := .ctor η s c ls ps fs rs
  let T ← infer Γ z
  return ⟨c.val, 0, fun _ => .prop, fun i => (List.ofFn rs).getD i .prop, fun _ => .prop, .guard flip k, fun _ => .guard false 0, pj Γ z z T,
    pj Γ T T (.sort (← sortOf Γ T)), [], []⟩

run_elab do
  let e ← valueOf ``prog
  discard <| Meta.getUnfoldEqnFor? ``down
  let s := (← Hydropus.sourceOf {} e).toUserSource.src
  let P := let v := classView (EnvView.ofEnvironment (← getEnv)) s; classP v (classNames v s.cfg s.e)
  let some (decls, lenv, _) := runM s.view s.cfg s.e | throwError "front"
  let some lu := decEnv (natTest? lenv) lenv | throwError "decoding"
  let .ok g := buildEnvL 300 P.length P | throwError "no environment"
  let some (.const (kind := .def) (nl := 0) θ) := g.B ``const | throwError "the constant"
  let (v, T) := ((g.E.get θ).defValue.instL (Fin.elim0 : Fin 0 → Metalean.Level 0), (g.E.get θ).constType.instL (Fin.elim0 : Fin 0 → Metalean.Level 0))
  let zero : LBTerm := .construct ⟨toKername ``Nat, 0⟩ 0 .nil
  let fixT (b : LBTerm) : LBTerm := .fix (.cons ⟨.anon, .lambda .anon b, 0⟩ .nil) 0
  let mat (d : ℕ) (a b : LBTerm) : LBTerm := mkApps (.const (toKername ``down.match_1)) ([.box, .bvar d, .lambda .anon a, .lambda .anon b])
  let r : Rd g.ζ := ⟨P, g.B, _root_.NaturalModel.E4.Gen.declsIn P decls, lu, [], #[], 0⟩
  let L := mapLenvA lu
  let ends (b : LBTerm) : Bool := (List.range 4).all fun i => match LcnfProof.PassB.N.evalS R0 100 L (.app b (numP i)) with
    | some w => lbEqB w zero
    | none => false
  /- `c` is the call; in a branch, 0 is its variable; then the argument of the inner function, the inner function, and so on -/
  let bodies : List (String × (LBTerm → LBTerm)) := [
    ("the outer function in the inner one", fun c => fixT (mat 0 zero (.app (fixT (mat 0 zero c)) (.bvar 1)))),
    ("the inner function", fun c => fixT (.app (fixT (mat 0 zero c)) (.bvar 0))),
    ("two equations for one variable", fun c => fixT (mat 0 zero (mat 1 zero c))),
    ("two equations for two variables", fun c => fixT (mat 0 zero (mat 0 zero c)))]
  let one : List (ℕ × Bool × Bool) := (List.range 4).flatMap fun k => [(k, false, false), (k, true, false), (k, false, true), (k, true, true)]
  let paths := one.map ([·]) ++ (one.filter (·.1 < 2)).flatMap fun a => (one.filter (·.1 < 2)).map fun b => [a, b]
  let tests : List (String × Task (List (LBTerm × Bool))) := bodies.map fun (name, f) => (name, Task.spawn (prio := .dedicated) fun _ =>
    let calls := (List.range 7).flatMap fun h => (List.range 7).map fun i => LBTerm.app (.bvar h) (.bvar i)
    -- the judgements of all trees are found once
    let x : G g.E 0 (List (LBTerm × Tr g.ζ)) := do
      check .nil v T
      let mut out := []
      for c in calls do
        -- a call that has no tree for a reason other than its steps is left out
        let any : PathF g.E := fun _ _ _ x =>
          return [⟨0, 0, fun _ => x, fun _ => x, fun _ => x, .guard false 0, fun _ => .guard false 0, 0, 0, [], []⟩]
        unless ← (try discard <| wr any r 200 Cx.nil .nil v (f c); pure true catch _ => pure false) do continue
        for p in paths do
          if let some t ← (try some <$> wr (claim p) r 200 Cx.nil .nil v (f c) catch _ => pure none) then out := (f c, t) :: out
      return out
    let (ts, st) := (x.run { fuel := 4000000, lem := false } : Except String (List (LBTerm × Tr g.ζ)) × St g.E 0)
    let place (h : ℕ) : ℕ := match st.pos[UInt64.ofNat h]? with | some (_, i) => i | none => st.steps.size
    let r := { r with js := st.steps.map (·.1.concl) }
    -- for each tree of the writer: its body, and whether the checker accepts it
    let ts : List (LBTerm × Tr g.ζ) := ts.toOption.getD .nil
    ts.map fun (b, t) => (b, match ck g.E r (t.map place) Cx.nil v with
      | some b' => lbEqB b' b
      | none => false))
  for (name, t) in tests do
    let rs := t.get
    let bad := rs.filter fun x => !ends x.1
    for (b, a) in bad do if a then throwError "{name}: an accepted body without end: {repr b}"
    if bad.isEmpty || !rs.any (·.2) then throwError "{name}: the test says nothing: {rs.length} trees, {bad.length} without end"
    logInfo m!"{name}: {rs.length} trees, {bad.length} for functions without end; {(rs.filter (·.2)).length} accepted"
  -- arguments that are not used by the function, and no values
  let k1 : Kername := toKername `loop
  let L' := (k1, .constantDecl ⟨some (.const k1)⟩) :: L
  let omega : LBTerm := .app (fixT (.app (.bvar 1) (.bvar 0))) zero
  let args : List LBTerm := [.const k1, omega, .app (.bvar 1) (.bvar 0), .bvar 2, .fvar ⟨`x⟩, .const (toKername `no), .lambda .anon (.bvar 3),
    .lambda (.named "x") (.bvar 0), .construct ⟨toKername ``Nat, 0⟩ 7 .nil, .construct ⟨toKername `none, 0⟩ 0 .nil, .construct ⟨toKername ``Nat, 0⟩ 1 (.cons omega .nil),
    .letIn .anon omega zero, .case (⟨toKername ``Nat, 0⟩, 0) omega .nil, .app zero omega]
  let ks : List Kername := .cons k1 .nil
  for a in args do
    if hvB L' 2 a || hvB L' 2 (arg1 L' ks a) then throwError "a value: {repr a}"
    if lbEqB (hn L' ks 2 50 (.app (.lambda .anon zero) a)) zero then throwError "the argument is lost: {repr a}"

end Hydropus.Univ.RecAttackNest
