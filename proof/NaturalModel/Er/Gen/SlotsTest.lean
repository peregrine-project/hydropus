import NaturalModel.Er.Gen.SlotsOf
import NaturalModel.Er.Gen.KernelData
import NaturalModel.LBEvalFuel.Reflect

/-!
# Tests of the slots on the output of the shipped eraser

For each program: the marks of its constructors are computed from their declared types, and the emitted program has `□` in each marked slot, for both
settings of `structural`. The build fails if a result changes. The slots that hold no `□` are those with a declared type that is a variable
(`PProd`), also if an instance makes the slot a proof: `pairPr`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.SlotsTest

open Lean Erasure EraseProof NaturalModel.E4.Gen NaturalModel.E4.Gen.KernelRun

def mapS : List Nat → List Nat | [] => [] | x :: l => x.succ :: mapS l
def revA : List Nat → List Nat → List Nat | [], a => a | x :: l, a => revA l (x :: a)
def rev (l : List Nat) : List Nat := revA l .nil
def sumL : List Nat → Nat | [] => 0 | x :: l => addN (sumL l) x
/-- A constructor as an argument, and a polymorphic function. -/
def foldG {α β : Type} (f : α → β → β) (b : β) : List α → β | [] => b | x :: l => f x (foldG f b l)
def copy (l : List Nat) : List Nat := foldG List.cons .nil l
def nilF {β : Type} (k : (α : Type) → β → List α) (b : β) : List Nat := k Nat b
def nilK (l : List Nat) : List Nat := nilF (fun _ _ => List.nil) l
def sub1 (n : Nat) : {m : Nat // m = m} := ⟨n, rfl⟩
/-- `Subtype.mk` as an argument: the eraser expands it. -/
def subK (n : Nat) : {m : Nat // m = m} := (fun (k : (m : Nat) → m = m → {m : Nat // m = m}) => k n rfl) (Subtype.mk (p := fun m => m = m))
/-- A polymorphic function makes a value of the type `Nat → x` and gives it to a constructor. -/
def under {α : Prop} {β : Type} (x : α) (k : (Nat → α) → β) : β := k fun _ => x
def subU : {_m : Nat // Nat → True} := under trivial (Subtype.mk (p := fun _ => Nat → True) 3)
def fin1 (i : Fin 5) : Fin 5 := ⟨i.val, i.isLt⟩
def finP (n : Nat) : Fin n.succ := ⟨0, Nat.succ_pos n⟩
def pairN (n : Nat) : Nat × Nat := (n, n.succ)
def swap {α β : Type} (p : α × β) : β × α := (p.2, p.1)
def swapN (p : Nat × Bool) : Bool × Nat := swap p
/-- The declared type of the first field is a variable. -/
def pairPr.{u} {α : Sort u} (x : α) : PProd (Nat → α) Nat := ⟨fun _ => x, 3⟩
def pairT : PProd (Nat → True) Nat := pairPr trivial

/-- The check of all slots of the output for `n`. -/
def slotsOK (n : Name) (cfg : ErasureConfig) : CoreM Bool := do
  let view := EnvView.ofEnvironment (← getEnv)
  match runData view cfg (.const n .nil) with
  | some (decls, _, _, lenv, tb) => return allSlotsB decls lenv tb
  | none => throwError "{n}: no run"

run_cmd Elab.Command.liftCoreM do
  for n in [``mapS, ``rev, ``sumL, ``copy, ``nilK, ``sub1, ``subK, ``subU, ``fin1, ``finP, ``pairN, ``swapN, ``pairT] do
    for cfg in [cfgK, cfgU] do
      unless ← slotsOK n cfg do throwError "{n}: a marked slot without □"

/-- The marks of the constructor `c`. -/
def marks (c : Name) : CoreM (List Bool) := do
  let env ← getEnv
  let ds := [c, ``Nat, ``Nat.lt, ``LT.lt, ``instLTNat, ``LT.mk, ``LT, ``Nat.le].filterMap env.find?
  return ctorMarks ds c

#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  unless (← marks ``List.nil) == [true] do throwError "nil"
  unless (← marks ``List.cons) == [true, false, false] do throwError "cons"
  unless (← marks ``Prod.mk) == [true, true, false, false] do throwError "Prod"
  unless (← marks ``Subtype.mk) == [true, true, false, true] do throwError "Subtype"
  unless (← marks ``Fin.mk) == [false, false, true] do throwError "Fin"
  unless (← marks ``PProd.mk) == [true, true, false, false] do throwError "PProd"

/-- The value of a closed program. -/
def valueOf (n : Name) (cfg : ErasureConfig) : CoreM LBTerm := do
  let view := EnvView.ofEnvironment (← getEnv)
  match runData view cfg (.const n .nil) with
  | some (_, _, _, lenv, tb) => match NaturalModel.LBEvalFuel.lbEvalEnv 1000 lenv tb with
    | some v => return v
    | none => throwError "{n}: no value"
  | none => throwError "{n}: no run"

/-- The proof slot of `pairT` holds a function: the first field has a declared type that is a variable. The proof slot of `subU` holds `□`. -/
def slotOf (i : Nat) (v : LBTerm) : Option LBTerm := (lbSpine v .nil).2[i]?

run_cmd Elab.Command.liftCoreM do
  for cfg in [cfgK, cfgU] do
    match slotOf 2 (← valueOf ``pairT cfg) with
    | some (.lambda _ .box) => pure ()
    | v => throwError "pairT: {repr v}"
    match slotOf 3 (← valueOf ``subU cfg) with
    | some .box => pure ()
    | v => throwError "subU: {repr v}"

end NaturalModel.E4.Gen.SlotsTest
