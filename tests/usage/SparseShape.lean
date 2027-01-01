import Hydropus.Backend

/-!
# Test: the λ□ term of a match with a wildcard has no fixpoint

Run from `proof/Middle` after `lake build Hydropus.Backend`: `lake env lean ../../tests/usage/SparseShape.lean`.

`Sparse.lean` compares the values of such programs. A right value does not show that the recursion is gone, so this test counts the fixpoints in
the λ□ term after the λ□ passes. The programs in `Shape.Case` use a recursor without its induction hypotheses and must have none. The programs
in `Shape.Rec` use an induction hypothesis and must have one.
-/

namespace Shape

def small : Nat → Nat
  | 0 => 10
  | 1 => 11
  | 5 => 15
  | n + 6 => n
  | _ => 7

def pairs : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 2
  | 7, 7 => 3
  | _, _ => 4

def two : List Nat → Nat
  | [_, b] => b
  | _ => 5

def firsts : List Nat → List Nat → Nat
  | a :: _, b :: _ => a + b
  | _, _ => 9

inductive Tree where
  | leaf
  | red (l : Tree) (v : Nat) (r : Tree)
  | black (l : Tree) (v : Nat) (r : Tree)

def Tree.shape : Tree → Nat
  | .black (.red _ x _) y _ => x + y
  | .black _ y (.red _ x _) => x * y
  | .red _ x _ => x
  | _ => 6

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (a : Nat) (v : Vec n) : Vec (n + 1)
  | twice {n : Nat} (a : Nat) (v : Vec n) : Vec (n + 2)

def Vec.top {n : Nat} : Vec n → Nat
  | .cons a _ => a
  | _ => 0

mutual
inductive Even where
  | zero
  | succ (o : Odd)
inductive Odd where
  | succ (e : Even)
  | skip (e : Even)
end

def Odd.tag : Odd → Nat
  | .skip _ => 1
  | _ => 2

/-- A constructor with six induction hypotheses. -/
inductive Six where
  | tip (n : Nat)
  | node (a b c d e f : Six)
  | other (a : Six)

def Six.tag : Six → Nat
  | .node .. => 1
  | _ => 2

/-- A name for the list, since `f x [4, 5]` does not parse beside a notation of the project. -/
def list45 : List Nat := [4, 5]

namespace Case
def nat : Nat := small 9
def natPairs : Nat := pairs 3 4
def list : Nat := two [1, 2, 3]
def listPairs : Nat := firsts list45 list45
def tree : Nat := (Tree.black .leaf 2 (.red .leaf 3 .leaf)).shape
def family : Nat := (Vec.cons 4 .nil).top
def mutu : Nat := (Odd.skip .zero).tag
def six : Nat := (Six.other (.tip 3)).tag
noncomputable def byRec : Nat := List.rec (motive := fun _ => Nat) 8 (fun a _ _ => a) list45
noncomputable def natByRec : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun p _ => p) 7
end Case

namespace Rec
noncomputable def length : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) list45
noncomputable def untilFive : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => if a = 5 then 0 else ih + 1) list45
end Rec

end Shape

open Lean Elab Command Hydropus

/-- The number of fixpoints in a term. -/
partial def fixes : LBTerm → Nat
  | .lambda _ b | .proj _ b => fixes b
  | .letIn _ b c | .app b c => fixes b + fixes c
  | .construct _ _ as => (as.map fixes).sum
  | .case _ d bs => fixes d + (bs.map fun b => fixes b.2).sum
  | .fix ds _ => 1 + (ds.map fun d => fixes d.body).sum
  | _ => 0

/-- The number of fixpoints in the program that the λ□ passes give for a constant. -/
def fixesOf (n : Name) : CommandElabM Nat := do
  let s := (← liftTermElabM (sourceOf {} (mkConst n))).src
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
  | .error e => throwError e.describe
  | .ok L =>
    let some p := Middle.Unrec.boxProg 3 (Middle.EtaOps.etaOps L) | throwError "{n}: the λ□ passes fail"
    return fixes p.2 + ((RCBDriver.tidy p.1 p.2).map fun d => match d.2 with | .constantDecl ⟨some b⟩ => fixes b | _ => 0).sum

run_cmd do
  let names := (← getEnv).constants.map₂.toList.map (·.1)
  let mut lines : Array String := #[]
  let mut good : Nat := 0
  for n in names do
    let isCase := n.getPrefix == `Shape.Case
    if n.isInternal || !(isCase || n.getPrefix == `Shape.Rec) then continue
    let k ← fixesOf n
    if isCase == (k == 0) then good := good + 1
    lines := lines.push s!"{n}: {k}"
  let m := s!"{good} of {lines.size} terms have the right number of fixpoints. " ++ "; ".intercalate lines.toList
  if good == lines.size && good == 12 then logInfo m else logError m
