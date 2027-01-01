import LeanToLambdaBox.Erasure.Entry
import EraseProof.Machine.NV.Front
import EraseProof.Spec
import Middle.FrontProg.Closed.FrontCheck

/-!
# The front for the programs that the eraser translates and `collectDepsMachine` refuses

`collectDepsMachine` refuses some declarations that the eraser translates, and the proofs on it use this. `namesNest` is the test for such programs.
It differs from `collectDepsMachine` in these points:

* a nested inductive type is admitted, and so are the recursors of its block, which the closure then holds for all motives (`blockRecName`);
* a case distinction or a projection on an inductive type whose sort may be `Prop` or not is admitted: the eraser decides at the universe instance of
  each use whether the term is a proof. Where the instance has a universe parameter the term may be a proof at some instances of the parameter, and Lean
  lets the program use only fields that are proofs, or indices, so the translation is the same at all of them;
* a case distinction on a constructor with a field that is an index (`Acc`) is admitted: the eraser puts the index in the place of the field.

The recursors of such types are functions here (`Inline/Hyd/RecBody.lean`). No theorem speaks of `namesNest`: the theorem on nested types checks its
result, and for the other two points there is no theorem.
-/

open Lean Erasure EraseProof
open Middle.FrontProg.Closed

namespace Middle.NestFront

/-- The recursor is of a block with auxiliary types. -/
def nestedRec (r : RecursorVal) : Bool := r.numMotives != r.all.length

/-- `declExclusion` without the exclusion of nested inductive types and of their recursors. -/
def exclusionN (view : EnvView) (cfg : ErasureConfig) : ConstantInfo → Except EraseError Unit
  | .inductInfo iv => do
    if iv.isUnsafe then throw (.outOfFragment s!"unsafe {iv.name}")
    discard <| sortDecided iv
  | ci@(.recInfo r) => if nestedRec r then pure () else declExclusion view cfg ci
  | ci => declExclusion view cfg ci

/-- The names that a declaration makes the closure read. -/
def readsN (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : Except EraseError (List Name) := do
  exclusionN view cfg ci
  let ty ← exprConsts cfg ci.type
  match ci with
  | .defnInfo d => match recognizeCasesOn view ci with
    | some (I, R, _) => pure (ty ++ I.name :: d.all ++ (← exprConsts cfg R.type))
    | none => match preDef? view cfg ci with
      | some p => return ty ++ (← exprConsts cfg p) ++ d.all
      | none => return ty ++ (← exprConsts cfg d.value) ++ d.all
  | .thmInfo t => pure (ty ++ t.all)
  | .opaqueInfo o => return ty ++ (← exprConsts cfg o.value) ++ o.all
  | .inductInfo iv => pure (ty ++ iv.all ++ iv.ctors)
  | .ctorInfo cv => pure (ty ++ [cv.induct])
  | .recInfo r => pure (ty ++ r.all ++ (List.range r.numMotives).map (blockRecName r.all))
  | _ => pure ty

/-- The recursor that the recogniser of `casesOn`, or the oracle at a projection, reads without the program calling it. -/
def companionN (view : EnvView) (ci : ConstantInfo) : List ConstantInfo :=
  match ci with
  | .defnInfo _ => match recognizeCasesOn view ci with
    | some (_, R, _) => [.recInfo R]
    | none => []
  | .inductInfo iv => match iv.ctors with
    | [_] => viewFind view (mkRecName iv.name)
    | _ => []
  | _ => []

/-- The closure, depth first; `fuel` bounds the number of declarations. A companion is held without the test of its shape. -/
def closureN (view : EnvView) (cfg : ErasureConfig) : Nat → List Name → List ConstantInfo → NameSet → List Name →
    Except EraseError (List ConstantInfo × List Name)
  | _, [], acc, _, cases => pure (acc, cases)
  | 0, _, _, _, _ => throw (.fuel "namesNest")
  | f + 1, n :: todo, acc, seen, cases => do
    if seen.contains n then closureN view cfg f todo acc seen cases else
    match view.find? n with
    | none => throw (.outOfFragment s!"unknown constant {n}")
    | some ci =>
      if ci.name != n then throw (.failed "view returned a declaration of another name")
      let seen := seen.insert n
      -- a recursor may be here already, as a companion
      let acc := acc.filter (·.name != n)
      if externLeaf view cfg ci then
        closureN view cfg f ((← exprConsts cfg ci.type) ++ todo) (ci :: acc) seen cases
      else
        let ns ← readsN view cfg ci
        let comp := (companionN view ci).filter fun r => r.name != n && !acc.any (·.name == r.name)
        let cases := if ci matches .defnInfo _ then (if (recognizeCasesOn view ci).isSome then n :: cases else cases) else cases
        closureN view cfg f (ns ++ todo) (comp ++ ci :: acc) seen cases

/-- The names, each once. -/
def once (l : List Name) : List Name :=
  (l.foldl (fun (r : List Name × NameSet) n => if r.2.contains n then r else (n :: r.1, r.2.insert n)) ([], {})).1

/-- **The fragment test for the programs that `collectDepsMachine` refuses**: the names of the declarations that the eraser reads. -/
def namesNest (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Except EraseError (List Name) := do
  unless cfg.nat.isMachine do throw (.outOfFragment "namesNest: nat is not .machine")
  let cfgP := { cfg with nat := .peano }
  let cs ← exprConsts cfgP e
  if let some c := cs.find? (!cfg.intCtors && [``Int.ofNat, ``Int.negSucc, ``Int.casesOn].contains ·) then
    throw (.outOfFragment s!"{c} under nat := .machine")
  let (decls, _) ← closureN view cfgP collectFuel (cs ++ natMachineDeps) List.nil {} List.nil
  if cfg.remove_irrel_constr_args then throw (.outOfFragment "remove_irrel_constr_args with nested types")
  match findCollision decls with
  | some (a, b) => throw (.nameCollision a b)
  | none => match findBlockCollision decls with
    | some (a, b) => throw (.nameCollision a b)
    | none => pure (once (decls.map (·.name)))

/-- The source at the declarations that the test finds. -/
def restrict (s : FrontSrc) : Except EraseError FrontSrc := do
  let ns ← namesNest s.view s.cfg s.e
  unless viewNamesB s.view ns do throw (.failed "view returned a declaration of another name")
  return { s with names := ns }

/-- **The λ□ program of a source with nested types**: the pure eraser on the declarations of the source. -/
def boxN (s : FrontSrc) : Except EraseError (GlobalDeclarations × LBTerm) :=
  match erasePureD s.view s.cfg s.P s.e with
  | .error err => .error err
  | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
  | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- The nested types of a source, for a message. -/
def nestedTypes (s : FrontSrc) : List Name :=
  s.P.filterMap fun
    | .inductInfo iv => if iv.numNested == 0 then none else some iv.name
    | _ => none

/-- The front of the theorem refuses the source, and `restrict` accepts it. The result is what `restrict` gives, with the reason of the refusal. -/
def looseSource? (s : FrontSrc) : Option (FrontSrc × EraseError) :=
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e, restrict s with
  | .error err, .ok s => some (s, err)
  | _, _ => none

def refusedLoose (s : FrontSrc) : Bool := (looseSource? s).isSome

end Middle.NestFront
