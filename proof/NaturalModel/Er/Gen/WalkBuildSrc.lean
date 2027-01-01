import NaturalModel.Er.Gen.WalkFull

/-!
# Tests: all premises computed, on real programs

The build fails if a result changes. For a real program, `progOf` lists the declarations that it needs, in the order of
`ClassicalEnv.E` first, as declarations of the model (`modelDecl`). `acceptAll` is the function of `value_of_acceptAll`: it
computes and type-checks the environment, checks the axioms and the main term, runs the shipped eraser on the view of
Lean's environment, and checks its output. The list contains the unfolding equations with their proofs.

Refused: Lean's own declaration of `Quot` (`premises_false`), a program with an axiom, `P` without a declaration that
the check needs, and `addE`, whose emitted fixpoint diverges.
-/

set_option autoImplicit false

namespace GenWalkBuildTest

open Lean Erasure EraseProof NaturalModel.E4.Gen

def addN (m : Nat) : Nat → Nat | 0 => m | n + 1 => (addN m n).succ
def halfS : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => (halfS n).succ
inductive Tr | leaf | node (l : Tr) (n : Nat) (r : Tr)
def Tr.size : Tr → Nat | .leaf => 0 | .node l _ r => (addN l.size r.size).succ
mutual
def evN (k : Nat) : Nat → Nat | 0 => k | n + 1 => odN k n
def odN (k : Nat) : Nat → Nat | 0 => 0 | n + 1 => (evN k n).succ
end
def addE (m n : Nat) : Nat := (fun _ => match n with | 0 => m | k + 1 => (addE m k).succ) (addE m n)
theorem thm12 : 1 = 1 ∧ True := ⟨rfl, trivial⟩
def pAdd : Nat := addN 2 3
def pHalf : Nat := halfS 5
def pTr : Nat := (Tr.node (.node .leaf 1 .leaf) 2 .leaf).size
def pEv : Nat := evN 2 4
def pQuot : Nat := Quot.lift (r := fun (_ _ : Nat) => True) (fun _ => 5) (fun _ _ _ => rfl) (Quot.mk _ 7)
def pPropext : Nat := Eq.rec (motive := fun _ _ => Nat) 5 (propext ⟨fun h => ⟨h, h⟩, fun h => h.1⟩ : True = (True ∧ True))
def pAddE : Nat := addE 2 3
def pAx : Nat := (fun (_ : True) => 3) thm12.2

/-- The constants of the type and the value of `n`. -/
def deps (view : EnvView) (n : Name) : List Name := match view.find? n with
  | some ci => constsOf ci.type (match ci.value? (allowOpaque := true) with | some v => constsOf v .nil | none => .nil)
  | none => .nil

/-- The closure of `n` in the order of dependency, the oldest first, an inductive block as type, constructors, recursor. -/
partial def visit (view : EnvView) (n : Name) : StateM (NameSet × Array Name) Unit := do
  let n := match view.find? n with
    | some (.ctorInfo c) => c.induct | some (.recInfo r) => r.getMajorInduct | some (.quotInfo _) => ``Quot | _ => n
  -- a block is listed at its first type
  let n := match view.find? n with | some (.inductInfo iv) => iv.all.headD n | _ => n
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match view.find? n with
  | some (.inductInfo iv) =>
    let cs : List Name := iv.all.flatMap fun t => match view.find? t with | some (.inductInfo i) => i.ctors | _ => .nil
    let ms : List Name := iv.all ++ cs ++ iv.all.map mkRecName
    for m in ms do for d in deps view m do unless ms.contains d do visit view d
    modify fun (s, a) => (s, a ++ iv.all.reverse.toArray ++ cs.reverse.toArray ++ (iv.all.map mkRecName).reverse.toArray)
  | some (.quotInfo _) =>
    visit view ``Eq
    modify fun (s, a) => (s, a.append (``Quot :: ``Quot.mk :: ``Quot.lift :: ``Quot.ind :: .nil).toArray)
  | some _ =>
    for d in deps view n do visit view d
    modify fun (s, a) => (s, a.push n)
  | none => pure ()

/-- The view with the unfolding equations, and the program of `n`, the newest declaration first. -/
def progOf (n : Name) (cfg : ErasureConfig) : Elab.TermElabM (EnvView × List ConstantInfo) := do
  let view := EnvView.ofEnvironment (← getEnv)
  let .ok decls := collectDeps view cfg (.const n .nil) | throwError "{n}: outside"
  for d in decls do
    if (preDef? view cfg d).isSome then discard <| Meta.getUnfoldEqnFor? d.name (nonRec := true)
  let view := EnvView.ofEnvironment (← getEnv)
  let roots := (``Eq :: ``Quot :: ``Iff :: ``Nonempty :: ``Quot.sound :: ``propext :: ``Classical.choice :: .nil) ++
    decls.map (·.name) ++ (runEqs view cfg (.const n .nil)).map (·.name) ++ n :: .nil
  let ((), (_, order)) := (roots.forM (visit view)).run ({}, #[])
  return (view, order.toList.reverse.filterMap view.find?)

/-- The first check that refuses the program `n`, or none. -/
def refusal (n : Name) (cfg : ErasureConfig) (f : List ConstantInfo → List ConstantInfo) : Elab.TermElabM (Option String) := do
  let (view, P) ← progOf n cfg
  match acceptAll 300 (f P) view cfg (.const n .nil) with
  | .ok _ => return none
  | .error m => return some m

/-- With the default setting the run must read unfolding equations: otherwise it has erased the values of the kernel. -/
def accepts (n : Name) (cfg : ErasureConfig) (hasRec : Bool) : Elab.TermElabM Unit := do
  let (view, _) ← progOf n cfg
  unless (runEqs view cfg (.const n .nil)).isEmpty == !(hasRec && cfg.structural matches .unsafeRec) do
    throwError "{n}: the wrong source is erased"
  if let some m ← refusal n cfg (·.map modelDecl) then throwError "{n}: {m}"

def refuses (n : Name) (cfg : ErasureConfig) (f : List ConstantInfo → List ConstantInfo) (m : String) :
    Elab.TermElabM Unit := do
  let r ← refusal n cfg f
  unless (r.map (·.startsWith m)) == some true do throwError "{n}: {r}"

def cfgU : ErasureConfig := { nat := .peano, extern := .preferLogical }
def cfgK : ErasureConfig := { cfgU with structural := .kernel }

end GenWalkBuildTest
