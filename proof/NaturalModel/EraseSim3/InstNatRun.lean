import NaturalModel.EraseSim3.InstList
import NaturalModel.EraseSim3.InstCases
import LeanToLambdaBox.Erasure.Command

/-!
# `#erase` emits the instances' programs

    def double (n : Nat) : Nat :=
      Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n
    #erase double config {nat := .peano}

The `#eval` below runs the eraser's entry point (as `#erase` does) and compares the
body of `double` in the emitted program with `λ n. InstNat.doubleL iid (bvar 0)` for the λ□
inductive of `Nat`, up to binder names (`stripNames`). It prints `true`. This is a test, not a
theorem: the run of the eraser is not proved here.
-/

open Lean Erasure EraseProof

namespace NaturalModel.EraseSim3.InstNatRun

def double (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n

mutual
/-- All binder names replaced by `anon`. -/
def stripNames : LBTerm → LBTerm
  | .lambda _ b => .lambda .anon (stripNames b)
  | .letIn _ v b => .letIn .anon (stripNames v) (stripNames b)
  | .app f a => .app (stripNames f) (stripNames a)
  | .construct i c as => .construct i c (stripNamesL as)
  | .case ip d brs => .case ip (stripNames d) (stripNamesB brs)
  | .proj p d => .proj p (stripNames d)
  | .fix ds i => .fix (stripNamesD ds) i
  | t => t
def stripNamesL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => stripNames a :: stripNamesL as
def stripNamesB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns.map fun _ => .anon, stripNames b) :: stripNamesB bs
def stripNamesD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | d :: ds => { d with name := .anon, body := stripNames d.body } :: stripNamesD ds
end

def natIid : InductiveId := ⟨toKername ``Nat, 0⟩

def emittedBody : CoreM (Option LBTerm) := do
  let (p, _) ← eraseEntry (EnvView.ofEnvironment (← getEnv)) { nat := .peano }
    (.const ``NaturalModel.EraseSim3.InstNatRun.double List.nil)
  match p with
  | .untyped lenv _ =>
    match lenv.find? (·.1 == toKername ``NaturalModel.EraseSim3.InstNatRun.double) with
    | some (_, .constantDecl cb) => pure cb.cst_body
    | _ => pure none

-- The check: prints `true`.
#eval show CoreM Bool from do
  match ← emittedBody with
  | some b => pure (reprStr (stripNames b) ==
      reprStr (stripNames (.lambda .anon (InstNat.doubleL natIid (.bvar 0)))))
  | none => pure false

noncomputable def len {α : Type} (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) l

def emittedLen : CoreM (Option LBTerm) := do
  let (p, _) ← eraseEntry (EnvView.ofEnvironment (← getEnv)) { nat := .peano }
    (.const ``NaturalModel.EraseSim3.InstNatRun.len List.nil)
  match p with
  | .untyped lenv _ =>
    match lenv.find? (·.1 == toKername ``NaturalModel.EraseSim3.InstNatRun.len) with
    | some (_, .constantDecl cb) => pure cb.cst_body
    | _ => pure none

def listIid : InductiveId := ⟨toKername ``List, 0⟩

-- `#erase @len config {nat := .peano}` emits `λ α. λ l. lenL (bvar 0)`: prints `true`.
#eval show CoreM Bool from do
  match ← emittedLen with
  | some b => pure (reprStr (stripNames b) ==
      reprStr (stripNames (.lambda .anon (.lambda .anon (InstList.lenL listIid natIid (.bvar 0))))))
  | none => pure false

def add (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ ih n => Nat.succ (ih n)) m n

def emittedAdd : CoreM (Option LBTerm) := do
  let (p, _) ← eraseEntry (EnvView.ofEnvironment (← getEnv)) { nat := .peano }
    (.const ``NaturalModel.EraseSim3.InstNatRun.add List.nil)
  match p with
  | .untyped lenv _ =>
    match lenv.find? (·.1 == toKername ``NaturalModel.EraseSim3.InstNatRun.add) with
    | some (_, .constantDecl cb) => pure cb.cst_body
    | _ => pure none

-- `#erase add config {nat := .peano}` emits `λ m. λ n. addL (bvar 1) (bvar 0)`: prints `true`.
#eval show CoreM Bool from do
  match ← emittedAdd with
  | some b => pure (reprStr (stripNames b) ==
      reprStr (stripNames (.lambda .anon (.lambda .anon (InstNat.addL natIid (.bvar 1) (.bvar 0))))))
  | none => pure false

def predC (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) n Nat.zero (fun m => m)

def emittedPred : CoreM (Option LBTerm) := do
  let (p, _) ← eraseEntry (EnvView.ofEnvironment (← getEnv)) { nat := .peano }
    (.const ``NaturalModel.EraseSim3.InstNatRun.predC List.nil)
  match p with
  | .untyped lenv _ =>
    match lenv.find? (·.1 == toKername ``NaturalModel.EraseSim3.InstNatRun.predC) with
    | some (_, .constantDecl cb) => pure cb.cst_body
    | _ => pure none

-- `#erase predC config {nat := .peano}` emits `λ n. predL (bvar 0)`: prints `true`.
#eval show CoreM Bool from do
  match ← emittedPred with
  | some b => pure (reprStr (stripNames b) ==
      reprStr (stripNames (.lambda .anon (InstCases.predL natIid (.bvar 0)))))
  | none => pure false

end NaturalModel.EraseSim3.InstNatRun
