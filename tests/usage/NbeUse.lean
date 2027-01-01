import Middle.E2E.NbeTac
import Middle.E2E.NbeChecks

/-!
# Test: complete uses of the compiled checker of normal forms

Run from `proof/Middle` after `lake build Middle.E2E.NbeTac Middle.E2E.NbeChecks`: `lake env lean ../../tests/usage/NbeUse.lean`. No library module imports
this file.

**The assumptions `Assumed.*` are not proved here.** They belong to the checker and not to one use, and `#print axioms` lists them for every theorem here.
`out` is a statement on compiled code: the compiler gives a module for the source of the checker. `tower` is a premise of the model. The checks of the
front and of the class are theorems (`NbeChecks.lean`).
-/
set_option autoImplicit false
namespace NbeUse
open Lean KleeneReal.Nbe Hydropus.IO.Fold Hydropus.IO.Instance

axiom Assumed.tower : ∃ κ : ℕ → Cardinal.{0}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible
axiom Assumed.out : outFoldB nfU.src = true

theorem runs : FoldRuns (outOf nfU.src) checker := let ⟨_, hm, hi⟩ := Assumed.tower; checker_runs hm hi Assumed.out

-- the executable, from the same source by compiled code
run_elab do
  let (u, D) ← dataOf ``chkMain
  let s := (storedOf (← getEnv) u (modelNames D)).src
  unless outFoldB s do throwError "no module"
  if let .error e ← (writeFold (outOf s) exePath).run then throwError "{toString e}"

/-! ## Programs with recursors -/
noncomputable section
/-- The inner recursor is a case split: its step does not use the value `_` of the recursion, and the checker does not compute it. -/
def padd (p q : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => List Nat) (a :: p) (fun b q _ => (a + b) :: ih q) q) p q
def scale (a : Nat) (q : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun b _ ih => a * b :: ih) q
def pmul (p q : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun a _ ih => padd (scale a q) (0 :: ih)) p
/-- The coefficients of `(x + 1) ^ n`. -/
def pow1 (n : Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) [1] (fun _ ih => pmul [1, 1] ih) n
def horner (x : Nat) (p : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => a + x * ih) p
def table (n : Nat) (l : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l) (fun i ih l => ih ((i * 7919) % 1009 :: l)) n l
def ins (a : Nat) (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [a] (fun b t ih => cond (Nat.ble a b) (a :: b :: t) (b :: ih)) l
def srt (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun a _ ih => ins a ih) l
/-- A hash of a sorted table of `n` numbers. -/
def sorted (n : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun s => s) (fun b _ ih s => ih ((s * 31 + b) % 65537)) (srt (table n .nil)) 7
/-- `padd` with a step that uses the value `r` in one branch only, which is never taken: with each value computed, `powB n` takes `2 ^ n` steps. -/
def paddB (p q : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => List Nat) (a :: p) (fun b q r => cond (Nat.ble b 1000000000000) ((a + b) :: ih q) r) q) p q
def powB (n : Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) [1] (fun _ ih => paddB ih (0 :: ih)) n
/-- The value is used in one branch of a case split, and there twice: computed at each use, it would take `2 ^ n` steps. -/
def twice (n m : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun k ih => Nat.rec (motive := fun _ => Nat) k (fun _ _ => ih + ih) (m - k)) n
end

/-! ## Uses -/
theorem pow_use : horner 1 (pow1 40) = 1099511627776 := by compiled_nbe runs
theorem powB_use : horner 1 (powB 40) = 1099511627776 := by compiled_nbe runs
theorem twice_use : twice 40 100 = 1099511627776 := by compiled_nbe runs
theorem twice_use' : twice 40 7 = 39 := by compiled_nbe runs
/-- error: compiled_nbe: the checker does not accept: the right side is not the normal form of the left side -/
#guard_msgs in example : twice 40 7 = 40 := by compiled_nbe runs
/-- A recursion that is stuck on a variable, with a value that the step uses in one branch. -/
theorem stuck_use (x y : Nat) : Nat.rec (motive := fun _ => Nat) (1 + 1) (fun k r => cond (Nat.ble k y) (r + (1 + 1)) 5) x =
    Nat.rec (motive := fun _ => Nat) 2 (fun k r => cond (Nat.ble k y) (r + 2) 5) x := by compiled_nbe runs
/-- Here the value is used only before the step is evaluated. -/
theorem stuck_use' (x : Nat) : Nat.rec (motive := fun _ => Nat) 2 (fun _ r => cond (Nat.ble 1 2) (r + 2) 5) x =
    Nat.rec (motive := fun _ => Nat) 2 (fun _ r => r + 2) x := by compiled_nbe runs
theorem closed_use : pow1 12 = [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] := by compiled_nbe runs
theorem open_use (x : Nat) : horner x (pow1 2) = 1 + x * (2 + x * (1 + x * 0)) := by compiled_nbe runs
theorem sorted_use : sorted 400 = 36539 := by compiled_nbe runs
/-- error: compiled_nbe: the checker does not accept: the right side is not the normal form of the left side -/
#guard_msgs in example : sorted 50 = 27638 := by compiled_nbe runs
/--
info: 'NbeUse.sorted_use' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Assumed.out,
 Assumed.tower,
 sorted_use._run.compiled_nbe.ax_1_1]
-/
#guard_msgs in #print axioms sorted_use
end NbeUse
