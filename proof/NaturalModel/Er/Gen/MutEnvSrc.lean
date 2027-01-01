import NaturalModel.Er.Gen.InClassR
import NaturalModel.Er.Gen.InClassVTestB

/-!
# Programs with blocks of several inductive types

For the tests of `stepMut`: two and three types, parameters, universe levels, indices, a recursive field before an ordinary one, a
recursive field that is a function, a type without constructors, propositions, structural recursion over a block, and the
recursors themselves.
-/

set_option autoImplicit false

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest
universe u v
namespace MutEnvTest

mutual
inductive Tree (α : Type u) | node (a : α) (f : Forest α)
inductive Forest (α : Type u) | nil | cons (t : Tree α) (f : Forest α)
end
mutual
def Tree.sz {α : Type u} : Tree α → Nat | .node _ f => f.sz.succ
def Forest.sz {α : Type u} : Forest α → Nat | .nil => 0 | .cons t f => t.sz + f.sz
end
def pTree : Nat := (Tree.node 1 (.cons (.node 2 .nil) (.cons (.node 3 .nil) .nil))).sz
def pTreeRoot : Nat := match Tree.node 4 .nil with | .node a _ => a

/- Three types; the third one is reached only through the second. -/
mutual
inductive A3 | z | s (b : B3)
inductive B3 | s (n : Nat) (c : C3)
inductive C3 | s (a : A3) | e
end
mutual
def A3.sz : A3 → Nat | .z => 1 | .s b => b.sz
def B3.sz : B3 → Nat | .s n c => n + c.sz
def C3.sz : C3 → Nat | .s a => a.sz.succ | .e => 0
end
def pThree : Nat := (A3.s (.s 2 (.s (.s (.s 1 .e))))).sz
def pThreeB : Nat := match B3.s 6 .e with | .s n _ => n

/- Recursive fields before, between and after the ordinary ones. -/
mutual
inductive OA | e | s (b : OB) (n : Nat)
inductive OB | s (a : OA) (k : Nat) (b : OB) (m : Nat) | e
end
def pOrder : Nat := match OB.s (.s .e 1) 2 (.s .e 3 .e 4) 5 with
  | .s a k _ m => (match a with | .s _ n => n + (k + m) | .e => 0)
  | .e => 0

/- Indices: the length of a list of alternating kinds. -/
mutual
inductive VE : Nat → Type | nil : VE 0 | cons {n : Nat} (a : Nat) (o : VO n) : VE (n + 1)
inductive VO : Nat → Type | cons {n : Nat} (e : VE n) (b : Bool) : VO (n + 1)
end
noncomputable def pIdx : Nat :=
  VE.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ _ => Nat) 0 (fun a _ r => a + r) (fun _ b r => bif b then r.succ else r)
    (VE.cons 3 (.cons .nil true))
def VE.head : {n : Nat} → VE (n + 1) → Nat | _, .cons a _ => a
def pIdxHead : Nat := (VE.cons 5 (.cons .nil false)).head

/- A recursive field that is a function, and one before an ordinary field. -/
mutual
inductive FA | leaf (n : Nat) | sup (f : Bool → FB) (k : Nat)
inductive FB | mk (a : FA)
end
mutual
def FA.sz : FA → Nat | .leaf n => n | .sup f k => (f true).sz + ((f false).sz + k)
def FB.sz : FB → Nat | .mk a => a.sz.succ
end
def pFun : Nat := (FA.sup (fun b => .mk (.leaf (bif b then 2 else 3))) 4).sz
def pFunB : Nat := match FA.sup (fun b => .mk (.leaf (bif b then 2 else 3))) 4 with | .leaf n => n | .sup _ k => k

/- A type of the block without constructors. -/
mutual
inductive EA | a (n : Nat) | b (e : EB)
inductive EB
end
def EA.get : EA → Nat | .a n => n | .b e => nomatch e
def pEmpty : Nat := (EA.a 8).get

/- A block of propositions: its proofs are erased. -/
mutual
inductive Ev : Nat → Prop | z : Ev 0 | s {n : Nat} (h : Od n) : Ev (n + 1)
inductive Od : Nat → Prop | s {n : Nat} (h : Ev n) : Od (n + 1)
end
def half (n : Nat) (_ : Ev n) : Nat := match n with | 0 => 0 | 1 => 0 | n + 2 => n.succ
def pProp : Nat := half 2 (.s (.s .z))

/- Two universe levels and two parameters. -/
mutual
inductive PA (α : Type u) (β : Type v) | a (x : α) (n : PB α β) | e
inductive PB (α : Type u) (β : Type v) | b (y : β) (n : PA α β)
end
mutual
def PA.fold {α : Type u} {β : Type v} (f : α → Nat → Nat) (g : β → Nat → Nat) : PA α β → Nat | .a x n => f x (n.fold f g) | .e => 0
def PB.fold {α : Type u} {β : Type v} (f : α → Nat → Nat) (g : β → Nat → Nat) : PB α β → Nat | .b y n => g y (n.fold f g)
end
def pPoly : Nat := (PA.a 2 (.b true (.a 3 (.b false .e)))).fold (fun n k => n + k) (fun b k => bif b then k.succ else k)

/-- The programs with their values. -/
def progs : List (Name × Nat) := [(``InClassVTestB.pMutT, 2), (``InClassVTestB.pMutRec, 7), (``InClassVTestB.pMutRec2, 5),
  (``pTreeRoot, 4), (``pThreeB, 6), (``pIdx, 4), (``pIdxHead, 5), (``pEmpty, 8), (``pProp, 1), (``pOrder, 8), (``pFunB, 4)]

/-- Those with a recursive function over a block. -/
def rec1 : List (Name × Nat) := [(``InClassVTestB.pMutSz, 7), (``pFun, 11)]
def rec2 : List (Name × Nat) := [(``pTree, 3)]
def rec3 : List (Name × Nat) := [(``pThree, 4)]
def rec4 : List (Name × Nat) := [(``pPoly, 6)]
def recProgs : List (Name × Nat) := rec1 ++ rec2 ++ rec3 ++ rec4

/-- The eraser refuses the recursor of a block with indices. It takes a recursive function over a block with a recursive field that is a function, since it
reads the compiled body and not the recursor; the class refuses this function. -/
def outside : List (Name × String) :=
  [(``pIdx, "fragment: outside the fragment: recursor"), (``pFun, "recursive definition")]

/-- With `structural := .kernel` it refuses each block of recursive functions. -/
def outsideK : List (Name × String) :=
  (``pIdx, "fragment: outside the fragment: recursor") :: recProgs.map fun p => (p.1, "fragment: outside the fragment: mutual block")

/-- The environment of each program is built, and its main term is typed. For a program that the class `inClassR` accepts, the
emitted program has the expected value; `out`: programs outside of the class, with the beginning of the reason. -/
def check (cfg : ErasureConfig) (ps : List (Name × Nat)) (out : List (Name × String)) : Elab.TermElabM Unit := do
  let mut bad := #[]
  for (n, v) in ps do
    if let .error m := collectDeps (EnvView.ofEnvironment (← getEnv)) cfg (.const n .nil) then
      let x := (out.lookup n).getD ""
      unless x != "" && s!"fragment: {m.describe}".startsWith x do bad := bad.push s!"{n}: fragment: {m.describe}"
      continue
    let (view, P) ← progOf n cfg
    let P := P.map modelDecl
    let e : Expr := .const n .nil
    match buildEnvQ 300 P.length P with
    | .error m => bad := bad.push s!"{n}: environment: {m}"
    | .ok g =>
      unless (pre? g.E).isSome do bad := bad.push s!"{n}: axioms"
      if (natTermAt g 300 300 e).isNone then bad := bad.push s!"{n}: main term"
    let r := match inClassR 300 P view cfg e with | .ok _ => "" | .error m => m
    let x := (out.lookup n).getD ""
    unless (if x == "" then r == "" else r.startsWith x) do bad := bad.push s!"{n}: class: {r}"
    unless InClassVTestB.valueOf view cfg e == some v do
      bad := bad.push s!"{n}: value {InClassVTestB.valueOf view cfg e}, expected {v}"
  unless bad.isEmpty do throwError "{bad}"

end MutEnvTest
