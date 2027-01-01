import NaturalModel.Er.Gen.InClassVTest
import NaturalModel.LBEvalFuel.Machine

/-! Programs for the clauses of the model that no other test reaches: metadata as a node, as a
head and as an argument; a `let` as the head of an application; a recursor with too few arguments; recursors and matches of a
block of mutual inductive types. Each run is compared with the model, and the value of the emitted program with the expected
numeral. At the end: a program of the class `inClassV` whose emitted program has no value. -/

set_option autoImplicit false

namespace InClassVTestB

open Lean Erasure EraseProof NaturalModel.E4.Gen GenWalkBuildTest InClassTest InClassTest.Rv GenWalkEtaTest

mutual
inductive EvT | z | s (n : Nat) (o : OdT)
inductive OdT | s (e : EvT)
end
mutual
def EvT.sz : EvT → Nat | .z => 0 | .s n o => n + o.sz
def OdT.sz : OdT → Nat | .s e => e.sz + 1
end
def pMutT : Nat := match EvT.s 2 (.s .z) with | .z => 0 | .s n _ => n
def pMutSz : Nat := (EvT.s 2 (.s (.s 3 (.s .z)))).sz
noncomputable def pMutRec : Nat :=
  EvT.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun n _ r => n + r) (fun _ r => r + 1) (EvT.s 2 (.s (.s 3 (.s .z))))
noncomputable def pMutRec2 : Nat :=
  OdT.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun n _ r => n + r) (fun _ r => r + 1) (OdT.s (.s 3 (.s .z)))
def pLetHead : Nat := (let f := Nat.succ; fun x => f (f x)) 3
def pProjHead : Nat := (Prod.mk Nat.succ 3).1 4
def pProj2 : Nat := (Prod.mk 3 Nat.succ).2 4
def pRecEta : Nat := (fun f : Nat → Nat => f 3) (Nat.rec (motive := fun _ => Nat) 1 (fun _ r => r + 2))
def pRecVar : Nat :=
  (fun a b : Nat => Nat.rec (motive := fun _ => Nat) a (fun _ r => r + b) (Nat.rec (motive := fun _ => Nat) b (fun _ r => r + a) a)) 2 3

partial def numOf : LBTerm → Option Nat
  | .construct _ 0 .nil => some 0
  | .app (.construct _ 1 .nil) t => (numOf t).map (· + 1)
  | _ => none

/-- The value of the emitted program, by a machine with a fuel. -/
def valueOf (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Option Nat := do
  let (_, _, _, lenv, tb) ← runData view cfg e
  numOf (← NaturalModel.LBEvalFuel.lbEvalM 400 lenv tb)

/-- The program is in the class, the run gives the model, and its value is `v`. -/
def checkR (cfg : ErasureConfig) (ps : List (String × Expr × Option Nat)) : Elab.TermElabM Unit := do
  let view := EnvView.ofEnvironment (← getEnv)
  let mut bad := #[]
  for (s, e, v) in ps do
    if let .error m := inClassV view cfg e then bad := bad.push s!"{s}: {m}"
    if let .error m := SrcModelTest.compare view cfg e then bad := bad.push s!"{s}: COUNTEREXAMPLE: {m}"
    if valueOf view cfg e != v then bad := bad.push s!"{s}: value {valueOf view cfg e}"
  unless bad.isEmpty do throwError "{bad}"

def c (n : Name) : Expr := .const n .nil

def progs : List (String × Expr × Option Nat) := [
  ("mdata main", .mdata {} (c ``pLetHead), some 5),
  ("mdata head", .app (.mdata {} (c ``Nat.succ)) (.lit (.natVal 3)), some 4),
  ("mdata argument", .app (c ``Nat.succ) (.mdata {} (.lit (.natVal 3))), some 4),
  ("pLetHead", c ``pLetHead, some 5), ("pProjHead", c ``pProjHead, some 5), ("pProj2", c ``pProj2, some 5),
  ("pRecEta", c ``pRecEta, some 7), ("pRecVar", c ``pRecVar, some 23), ("pMutT", c ``pMutT, some 2),
  ("pMutRec", c ``pMutRec, some 7), ("pMutRec2", c ``pMutRec2, some 5)]

run_cmd Elab.Command.liftTermElabM <| checkR cfgU (progs ++ [("pMutSz", c ``pMutSz, some 7),
  -- a call in an argument that the function drops: call-by-value runs it for ever
  ("pDropS", c ``pDropS, none), ("pAddE", c ``pAddE, none)])
run_cmd Elab.Command.liftTermElabM <| checkR cfgK (progs ++ [("pDropS", c ``pDropS, some 0), ("pAddE", c ``pAddE, some 5)])

end InClassVTestB
