import LcnfProof.KlSim.Rel
import Std.Data.HashMap

/-!
# The run-time types of a program's variables

`tyMapOf comps`: for each LCNF declaration of `comps`, each of its variables (parameters, `let`s,
fields of alternatives) whose LCNF type is `Nat`, `List`, `Prod` or a sort, with its run-time type
(`RTy`; `tyOfL` is `tyOfLcnf`). LCNF's variable names are local to a declaration, so
the map is per declaration (`Tab.tyd`). It is an assumption that the check verifies at each
binding (`TInv`); it carries no proof obligation of its own, so any map is sound.
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace LcnfProof.KlSim
open LcnfProof.Total (RTy)

/-- The run-time type of an LCNF type (`Nat`, `List`, `Prod`, a sort). -/
def tyOfL : Expr → Option RTy
  | .const ``Nat List.nil => some .nat
  | .app (.const ``List _) a => (tyOfL a).map .list
  | .app (.app (.const ``Prod _) a) b =>
    match tyOfL a, tyOfL b with
    | some ta, some tb => some (.prod ta tb)
    | _, _ => none
  | .sort _ => some .erased
  | _ => none

/-- The typed binders of the parameters `ps`. -/
def paramTysL (ps : Array (Param .pure)) : List (FVarId × RTy) :=
  ps.toList.filterMap fun p => (tyOfL p.type).map (p.fvarId, ·)

/-- The type of `x` in the association list. -/
def accTy (acc : List (FVarId × RTy)) (x : FVarId) : Option RTy :=
  (acc.find? (·.1 == x)).map (·.2)

/-- The type of a `let` of LCNF type `u`, given the types `acc` so far and the declarations whose
results are typed (`res`): a literal, `Nat.zero`, `Nat.succ` (numbers), `List.nil`, `List.cons` and
`Prod.mk` of typed variables, a call returning a number, a call of a declaration of `res`. -/
def letTyOf (res : Name → Bool) (acc : List (FVarId × RTy)) (u : RTy) : LetValue .pure → Bool
  | .lit (.nat _) => u == .nat
  | .const g _ args _ =>
    if g == ``Nat.zero || g == ``Nat.succ then u == .nat
    else if g == ``List.nil then (match u with | .list _ => true | _ => false)
    else if g == ``List.cons then match u, args.toList with
      | .list e, [_, .fvar h, .fvar tl] =>
        (accTy acc h == some e || e == .nat) && accTy acc tl == some (.list e)
      | _, _ => false
    else if g == ``Prod.mk then match u, args.toList with
      | .prod a b, [_, _, .fvar p, .fvar q] =>
        (accTy acc p == some a || a == .nat) && (accTy acc q == some b || b == .nat)
      | _, _ => false
    else u == .nat || res g
  | _ => false

/-- The typed binders of code (fuel `f`; the bodies of local functions and join points are
skipped), after the typed binders `acc`. -/
def codeTys (res : Name → Bool) : Nat → List (FVarId × RTy) → Code .pure → List (FVarId × RTy)
  | 0, acc, _ => acc
  | f + 1, acc, .let d k =>
    let acc' := match tyOfL d.type with
      | some u => if letTyOf res acc u d.value then (d.fvarId, u) :: acc else acc
      | none => acc
    codeTys res f acc' k
  | f + 1, acc, .cases cs =>
    let td := accTy acc cs.discr
    cs.alts.toList.foldl (init := acc) fun acc' a => match a with
      | .alt k ps code _ =>
        let fs : List (FVarId × RTy) := match td with
          | some .nat =>
            if k == ``Nat.succ then ps.toList.map (fun p => (p.fvarId, RTy.nat)) else List.nil
          | some t => match t.fields k with
            | some (_, fts) =>
              if ps.size == fts.length then (ps.toList.map (·.fvarId)).zip fts else List.nil
            | none => List.nil
          | none => List.nil
        codeTys res f (fs ++ acc') code
      | .default code => codeTys res f acc' code
      | .ctorAlt _ code _ => codeTys res f acc' code
  | f + 1, acc, .fun _ k _ => codeTys res f acc k
  | f + 1, acc, .jp _ k => codeTys res f acc k
  | _ + 1, acc, _ => acc

/-- The typed binders of a declaration. -/
def declTys (res : Name → Bool) (d : Decl .pure) : List (FVarId × RTy) :=
  match d.value with
    | .code body => codeTys res 100000 (paramTysL d.params) body
    | .extern _ => paramTysL d.params

/-- The type after `n` arrows. -/
def retTyExpr : Nat → Expr → Expr
  | n + 1, .forallE _ _ b _ => retTyExpr n b
  | _, e => e

/-- The LCNF result type of a declaration with parameters. -/
def resTyOf (d : Decl .pure) : Option RTy :=
  if d.params.isEmpty then none else tyOfL (retTyExpr d.params.size d.type)

/-- One round: the declarations of `res` whose returns all have their result type. -/
def resStep (decls : List (Name × Decl .pure)) (res : List Name) : List Name :=
  res.filter fun g => match decls.find? (·.1 == g) with
    | some (_, d) => match resTyOf d, d.value with
      | some u, .code body =>
        retTyK (accTy (declTys (fun h => res.contains h) d)) 100000 body u
      | _, _ => false
    | none => false

/-- The declarations with a typed result: three rounds from the candidates. -/
def resOf (decls : List (Name × Decl .pure)) : List Name :=
  let r0 := decls.filterMap fun (g, d) => (resTyOf d).map fun _ => g
  resStep decls (resStep decls (resStep decls r0))

/-- `List.replicateTR` at `Nat`: the number and the element parameters numbers, the result a list
of numbers (the instance that the census programs use; `repTRRetB` checks the map). -/
def repInstTys (d : Decl .pure) : List (FVarId × RTy) :=
  match declParams d, d.value with
  | [_, qn, qa], .code (.let _ (.let _ (.return y))) =>
    List.cons (qn, .nat) (List.cons (qa, .nat) (List.cons (y, .list .nat) List.nil))
  | _, _ => List.nil

/-- The typed binders of each declaration of `comps`. -/
def tyMapOf (comps : List Component) : Std.HashMap Name (Std.HashMap FVarId RTy) :=
  let decls := comps.flatten.filterMap fun (g, od) => od.map (g, ·)
  let res := resOf decls
  let resC := fun h => res.contains h || h == ``List.replicateTR
  decls.foldl (init := (∅ : Std.HashMap Name (Std.HashMap FVarId RTy))) fun m (g, d) =>
    let tys := if g == ``List.replicateTR then repInstTys d else declTys resC d
    m.insert g (tys.foldl
      (init := (∅ : Std.HashMap FVarId RTy)) fun m (x, u) => if m.contains x then m else m.insert x u)

/-- The type maps as a function (`Tab.tyd`). -/
def tydOf (comps : List Component) : Name → FVarId → Option RTy :=
  let m := tyMapOf comps
  fun g x => (m[g]?).bind fun mg => mg[x]?

end LcnfProof.KlSim
