import NaturalModel.Er.Gen.WalkRun

/-!
# Tests of the check under `structural := .unsafeRec`

The build fails if a result changes. Each program is run through the shipped eraser with its default setting. The emitted
fixpoints are checked against the theorems `f.eq_def`, which Lean generates on demand (`eqns`).

`accepts`: `acceptRun`, the function of the theorem `program_value_run`, accepts the program. `refusesFn n c`: exactly the
constants `c` are refused. `refusesBody`: with a wrong body the check refuses.
-/

set_option autoImplicit false

universe u v

-- outside `NaturalModel`: there the notations of Metalean change the meaning of `[a, b]`
namespace GenWalkRecTest

open Lean Erasure NaturalModel.E4.Gen

/-! ## The programs, by the form of the recursion -/

-- on the last, the first argument; with an accumulator; two steps at once; on two arguments
def addN (m : Nat) : Nat → Nat | 0 => m | n + 1 => (addN m n).succ
def appL {α : Type u} : List α → List α → List α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appL xs ys)
def lenA : List Nat → Nat → Nat | [], a => a | _ :: l, a => let b := a + 1; lenA l b
def halfS : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => (halfS n).succ
def ltN : Nat → Nat → Bool | _, 0 => false | 0, _ + 1 => true | n + 1, m + 1 => ltN n m
-- a call in a branch, two calls, a function argument, `match` with an equation
def filt (p : Nat → Bool) : List Nat → List Nat | [] => [] | a :: l => if p a then a :: filt p l else filt p l
inductive Tr | leaf | node (l : Tr) (n : Nat) (r : Tr)
def Tr.size : Tr → Nat | .leaf => 0 | .node l _ r => l.size + r.size + 1
def mapF (f : Nat → Nat) (l : List Nat) : List Nat := match l with | [] => [] | a :: l => f a :: mapF f l
def facN (n : Nat) : Nat := match h : n with | 0 => 1 | k + 1 => let _ := h; n * facN k
def sumL : List Nat → Nat | [] => 0 | a :: l => a + sumL l

def pAdd : Nat := addN 2 3
def l2 : List Nat := 1 :: 2 :: .nil
def pApp : Nat := sumL (appL l2 l2)
def pLenA : Nat := lenA l2 0
def pHalf : Nat := halfS 5
def pLt : Nat := if ltN 2 3 then 1 else 0
def pFilt : Nat := sumL (filt (fun n => ltN n 2) l2)
def pTr : Nat := (Tr.node (.node .leaf 1 .leaf) 2 .leaf).size
def pMap : Nat := sumL (mapF Nat.succ l2)
def pFac : Nat := facN 3
def pLib : Nat := (List.map (fun n => n + 1) l2 ++ l2).foldl (fun a b => a + b) 0

/-! Mutual definitions: on one type; with a parameter that changes and an accumulator; on a mutual inductive type, called
at each member; with members of different arity; with universe levels. -/
mutual
def ev : Nat → Bool | 0 => true | n + 1 => od n
def od : Nat → Bool | 0 => false | n + 1 => ev n
end
mutual
def evA (k : Nat) : Nat → Nat | 0 => k | n + 1 => odA (k + 1) n
def odA (k : Nat) : Nat → Nat | 0 => 0 | n + 1 => evA k n + 1
end
mutual
inductive RTree (α : Type u) | node (a : α) (f : Forest α)
inductive Forest (α : Type u) | nil | cons (t : RTree α) (f : Forest α)
end
mutual
def RTree.size {α : Type u} : RTree α → Nat | .node _ f => f.size + 1
def Forest.size {α : Type u} : Forest α → Nat | .nil => 0 | .cons t f => t.size + f.size
end
mutual
def g1 : Nat → Nat | 0 => 0 | n + 1 => g2 5 n n
def g2 (a : Nat) : Nat → Nat → Nat | 0, b => a + b | n + 1, b => g3 n + g1 n + b
def g3 : Nat → Nat | 0 => 1 | n + 1 => g2 n n 0
end

def pEv : Nat := if ev 4 then 1 else 0
def pEvA : Nat := evA 2 5
def pRTree : Nat := (RTree.node 3 (.cons (.node 4 .nil) .nil)).size
def pForest : Nat := (Forest.cons (.node 4 .nil) .nil).size
def pG : Nat := g3 3

/-! On an indexed type, and with a cast. -/
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def Vec.len {α : Type u} : {n : Nat} → Vec α n → Nat | _, .nil => 0 | _, .cons _ v => v.len + 1
def Vec.toL {α : Type u} {n : Nat} (v : Vec α n) : List α := match v with | .nil => .nil | .cons a v => a :: v.toL
def castV {n m : Nat} (h : n = m) (v : Vec Nat n) : Vec Nat m := h ▸ v
def v1 : Vec Nat 1 := .cons 4 .nil
def pVlen : Nat := v1.len
def pVtoL : Nat := sumL v1.toL
def pCast : Nat := (castV rfl v1).len

/-! With proofs: a local lemma in a branch (the statement of `lemL.eq_def` has a lemma that the run of the eraser does not
collect), an argument that is a proof, and a loop of the library. -/
def lemL : List Nat → Nat → Nat
  | .nil, b => b
  | .cons a l, b => have _t : 1 = 1 := rfl; lemL l (b + a)
def boundL (n : Nat) : (l : List Nat) → l.length ≤ n → Nat
  | .nil, _ => n
  | .cons a l, h => have h' : l.length ≤ n := Nat.le_of_succ_le h; boundL n l h' + a
def pLem : Nat := lemL l2 0
def pBound : Nat := boundL 2 l2 (Nat.le_refl 2)
def pLoop : Nat := Id.run do
  let mut s := 0
  for x in l2 do s := s + x
  return s

/-! Calls at a constructor term that a match gives: `n + 1` in the branch of `n + 2`. The last three call themselves at the
matched term, at a larger one, and at the matched term of another argument, where the kernel term drops the call by β. -/
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
def trib : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 1 | n + 3 => trib n + trib (n + 1) + trib (n + 2)
def srt : List Nat → Nat | .nil => 0 | .cons _ .nil => 1 | .cons a (.cons b l) => srt (b :: l) + a
def pFib : Nat := fib 5
def pTrib : Nat := trib 5
def pSrt : Nat := srt (1 :: l2)
def sameC : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => (fun _ => sameC (n + 1)) (sameC (n + 2))
def moreC : Nat → Nat | 0 => 0 | n + 1 => (fun _ => moreC n) (moreC (n + 2))
def otherC : Nat → Nat → Nat | 0, _ => 0 | _, 0 => 0 | n + 1, m + 1 => (fun _ => otherC n m) (otherC (m + 1) n)
def pSameC : Nat := sameC 3
def pMoreC : Nat := moreC 3
def pOtherC : Nat := otherC 3 2

mutual
/-- As `addE` below, with a call of the other member at the same argument. -/
def evE (n : Nat) : Bool := (fun _ => match n with | 0 => true | k + 1 => odE k) (odE n)
def odE (n : Nat) : Bool := (fun _ => match n with | 0 => false | k + 1 => evE k) (evE n)
end
def pEvE : Nat := if evE 4 then 1 else 0

/-- The counterexample of the attack: the emitted fixpoint calls itself at the same argument, in an argument that the
kernel term drops by β. -/
def addE (m n : Nat) : Nat := (fun _ => match n with | 0 => m | k + 1 => (addE m k).succ) (addE m n)
def pAddE : Nat := addE 2 3

/-! ## The runs -/

def cfg : ErasureConfig := { nat := .peano, extern := .preferLogical }

/-- The view of the environment, after Lean has generated the unfolding equations of the recursive definitions. -/
def eqns (n : Name) : Elab.TermElabM EnvView := do
  let view := EnvView.ofEnvironment (← getEnv)
  match collectDeps view cfg (.const n .nil) with
  | .error _ => throwError "{n}: outside"
  | .ok decls =>
    for d in decls do
      if (preDef? view cfg d).isSome then discard <| Meta.getUnfoldEqnFor? d.name (nonRec := true)
    return EnvView.ofEnvironment (← getEnv)

def accepts (n : Name) : Elab.TermElabM Unit := do
  let view ← eqns n
  if (runEqs view cfg (.const n .nil)).isEmpty then throwError "{n}: no recursive definition"
  if (acceptRun view cfg (.const n .nil)).isNone then throwError "{n}: refused"

/-- The refused constants, where `f` changes the body of `c`. -/
def refused (n c : Name) (f : LBTerm → LBTerm) : Elab.TermElabM (List Name) := do
  let view ← eqns n
  match runData view cfg (.const n .nil) with
  | none => throwError "{n}: the run stops"
  | some (decls, eqs, sws, lenv, tb) =>
    let ds := decls ++ eqs
    let S := findS ds lenv sws (.const n .nil) tb
    let lenv' := lenv.map fun
      | (kn, .constantDecl ⟨some t⟩) => (kn, .constantDecl ⟨some (if kn == toKername c then f t else t)⟩)
      | d => d
    return (S.filter fun a => !checkAt ds lenv' S sws a).map (·.1)

def refusesFn (n : Name) (c : List Name) : Elab.TermElabM Unit := do
  let r ← refused n n id
  unless r == c do throwError "{n}: refused {r}, expected {c}"
  if (acceptRun (← eqns n) cfg (.const n .nil)).isSome then throwError "{n}: accepted"

def refusesBody (n c : Name) (f : LBTerm → LBTerm) : Elab.TermElabM Unit := do
  if let some (_, _, _, lenv, _) := runData (← eqns n) cfg (.const n .nil) then
    if let some b := bodyOf? lenv (toKername c) then
      if NaturalModel.Struct3.EmitTLP.lbEqB (NaturalModel.Struct3.Anon.an b) (NaturalModel.Struct3.Anon.an (f b)) then
        throwError "{n}: the body of {c} is not changed"
  let r ← refused n c f
  unless r.contains c do throwError "{n}: a wrong body of {c} is accepted"

run_cmd Elab.Command.liftTermElabM do
  for n in [``pAdd, ``pApp, ``pLenA, ``pHalf, ``pLt, ``pFilt, ``pTr, ``pMap, ``pFac, ``pLib] do accepts n
run_cmd Elab.Command.liftTermElabM do
  refusesFn ``pAddE (``addE :: .nil)
run_cmd Elab.Command.liftTermElabM do
  for n in [``pEv, ``pEvA, ``pRTree, ``pForest, ``pG] do accepts n
run_cmd Elab.Command.liftTermElabM do
  for n in [``pVlen, ``pVtoL, ``pCast] do accepts n
run_cmd Elab.Command.liftTermElabM do
  for n in [``pLem, ``pBound, ``pLoop] do accepts n
run_cmd Elab.Command.liftTermElabM do
  refusesFn ``pEvE (``evE :: .nil)
run_cmd Elab.Command.liftTermElabM do
  for n in [``pFib, ``pTrib, ``pSrt] do accepts n
run_cmd Elab.Command.liftTermElabM do
  refusesFn ``pSameC (``sameC :: .nil)
  refusesFn ``pMoreC (``moreC :: .nil)
  refusesFn ``pOtherC (``otherC :: .nil)

/-- Change the term below the outer abstractions of the first member of a fixpoint. -/
def inBody (f : LBTerm → LBTerm) : LBTerm → LBTerm
  | .fix (⟨n, b, r⟩ :: ds) i => .fix (⟨n, go b, r⟩ :: ds) i
  | t => t
where go : LBTerm → LBTerm
  | .lambda n b => .lambda n (go b)
  | t => f t

run_cmd Elab.Command.liftTermElabM do
  -- a loop, an argument, a box, the alternatives in the other order, a recursion argument that does not exist
  refusesBody ``pAdd ``addN (inBody fun _ => .app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
  refusesBody ``pAdd ``addN (inBody fun _ => .bvar 1)
  refusesBody ``pAdd ``addN (inBody fun _ => .box)
  refusesBody ``pAdd ``addN (inBody fun
    | .app (.app f a) b => .app (.app f b) a
    | t => t)
  -- the recursive call with the arguments in the other order, and at the argument of the definition itself
  for (x, y) in ((0, 2) :: (2, 1) :: .nil) do
    refusesBody ``pAdd ``addN (inBody fun
      | .app f (.lambda n (.app s _)) => .app f (.lambda n (.app s (.app (.app (.bvar 3) (.bvar x)) (.bvar y))))
      | t => t)
  refusesBody ``pAdd ``addN fun | .fix [⟨n, b, _⟩] 0 => .fix [⟨n, b, 2⟩] 0 | t => t
  refusesBody ``pTr ``Tr.size (inBody fun
    | .app (.app f a) b => .app (.app f b) a
    | t => t)
  -- a block: another member, one member less, the members in the other order, a call of the wrong member
  refusesBody ``pEv ``ev fun | .fix ds _ => .fix ds 1 | t => t
  refusesBody ``pEv ``ev fun | .fix (d :: _) i => .fix (d :: .nil) i | t => t
  refusesBody ``pEv ``ev fun | .fix ds i => .fix ds.reverse i | t => t
  for (x, y) in ((3, 0) :: (2, 1) :: .nil) do
    refusesBody ``pEv ``ev (inBody fun
      | .app f (.lambda n _) => .app f (.lambda n (.app (.bvar x) (.bvar y)))
      | t => t)

end GenWalkRecTest
