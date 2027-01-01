import Middle.E2E.RealCodeAdd
import Middle.E2E.RealCodeNotRun

/-!
# The runs of `add 2`, from a check

The program of `RealCodeAdd.lean`, with recursion on the second argument, from a start memory with its symbols.

* `RunCheck x`: the run of the emitted `main` and the application by a client return, at given addresses. It is a closed computation. The compiled
  interpreter gives the addresses, which is no proof; the proof is in `RealCodeAddReturns.lean`.
* `add2_runs_of_check`: if `RunCheck x` holds, the runs return, and the result represents `x + 2`, for `x = 0` and `x = 1`. Everything else that
  the runs need is proved here: the start memory, the closure, its value at `x`, the costs, and the argument that the client builds.
-/

set_option autoImplicit false

open Lean.Compiler.LCNF LcnfProof.PassB
open Veir (MemoryState)
open PureVeir.Compiler (boxWord)
open PureVeir.Impure (callDecl applyVal evalDecl)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF costCall_eq_costF PapBudget HeapInv GlobalsOK)
open PureVeir.Proof.RcMain (progC arC tableC)
open PureVeir.Proof.RcMain.Free (LiveB cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

namespace RealCode.Add

attribute [local instance] cntStart cntMode

/-- The start memory: the symbols of the table, and `2^32` bytes. -/
def m0 : MemoryState := startC ((tableC addDs Cs .nil).map (·.1)) (2 ^ 32)
theorem m0_ok : HeapInv m0 ∧ GlobalsOK m0 := startC_ok _ _ (by decide +kernel)

/-- The word of a number as nested constructors, for computations. -/
def wd : ℕ → PureVeir.Impure.IVal
  | 0 => .ctor (ci 0 0) .nil .nil
  | k + 1 => .ctor (ci 1 1) (wd k :: .nil) .nil

theorem wd_eq : ∀ k, wd k = num k
  | 0 => num_zero.symm
  | k + 1 => by rw [num_succ, ← wd_eq k]; rfl

/-- The closure that `main` returns: the addition with its first argument `2`. -/
def gA : PureVeir.Impure.IVal := .pap (lam 1) (wd 2 :: .nil)

theorem call_main : callDecl (progC addDs) 40 mainName .nil = .ok gA := by krfl
theorem run_main : evalDecl (progC addDs) 41 mainName = .ok gA := by krfl

theorem call_app (x : Fin 2) : callDecl (progC addDs) 40 (lam 1) (wd 2 :: wd x.val :: .nil) = .ok (wd (x.val + 2)) := by
  match x with
  | 0 => exact (by krfl : callDecl (progC addDs) 40 (lam 1) (wd 2 :: wd 0 :: .nil) = .ok (wd 2))
  | 1 => exact (by krfl : callDecl (progC addDs) 40 (lam 1) (wd 2 :: wd 1 :: .nil) = .ok (wd 3))

theorem app_val (x : Fin 2) : (pureStr (progC addDs)).app gA (wd x.val) (wd (x.val + 2)) := by
  match x with
  | 0 => exact ⟨41, (by krfl : applyVal (progC addDs) 41 gA (wd 0 :: .nil) = .ok (wd 2))⟩
  | 1 => exact ⟨41, (by krfl : applyVal (progC addDs) 41 gA (wd 1 :: .nil) = .ok (wd 3))⟩

theorem cost_main : costF (progC addDs) mainName .nil < 1000 := by
  rw [← costCall_eq_costF (progC addDs) (n := 40) (by rw [call_main]; simp)]; decide +kernel

theorem cost_app (x : Fin 2) : PapBudget (arC addDs) (costF (progC addDs)) gA (wd x.val) < 1000 := by
  have h : costF (progC addDs) (lam 1) (wd 2 :: wd x.val :: .nil) < 900 := by
    rw [← costCall_eq_costF (progC addDs) (n := 40) (by rw [call_app]; simp)]; revert x; decide +kernel
  have h2 : arC addDs (lam 1) = 2 := by decide +kernel
  simp only [PapBudget, gA, h2, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
  split <;> omega

/-- How the client builds the argument: a word without an object for `0`, an object with one field for `1`. -/
def arg : Fin 2 → Bld
  | 0 => boxB (boxWord 0)
  | 1 => ctorB (ci 1 1) (boxWord 0 :: .nil)

theorem box_zero : BoxOf addDs Cs (wd 0) (boxWord 0) :=
  ⟨rfl, by decide, .ctor _ _ _ (by decide) (by simp), fun m => by
    rw [wd, PureVeir.Proof.RObj_ctorN]
    simp [ci, ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord]⟩

theorem arg_builds [LiveB] (x : Fin 2) : Builds addDs Cs (arg x) (wd x.val) (x.val + 1) := by
  match x with
  | 0 => exact builds_box box_zero
  | 1 =>
    exact builds_ctor (i := ci 1 1) (vs := wd 0 :: .nil) (xs := boxWord 0 :: .nil) rfl rfl (by decide) (by decide) (by decide) rfl rfl
      fun j h1 h2 => by
        obtain rfl : j = 0 := by simpa using h1
        exact box_zero

/-- The address of the result. -/
def res : Fin 2 → ℕ
  | 0 => 66752
  | 1 => 66784

/-- The check: `main` returns the address `65984`, and the application returns the address `res x`. -/
def RunCheck (x : Fin 2) : Prop := clientB TE addDs Cs .nil mainName 9 60 failC 4 20 m0 (arg x) 65984 (fun _ => res x) = true

/-- **If the check holds, the runs return**: `main` returns the closure `gA`, the client builds the numeral `x` and applies the closure to it,
and the application returns a representation of `x + 2`. -/
theorem add2_runs_of_check (F : Nat) (x : Fin 2) (h : RunCheck x) : letI := rtE F
    ClientRuns TE addDs Cs .nil mainName 9 60 20 m0 gA (arg x) (num x.val) (num (x.val + 2)) := by
  letI := rtE F
  have H := linked F
  rw [decls_eq] at H
  have h := clientRuns_of_clientB H (failC_le _) m0_ok h ⟨41, run_main⟩ (app_val x) (arg_builds x)
    (by have h1 := cost_main; have h2 := cost_app x; omega)
  rwa [wd_eq, wd_eq] at h

end RealCode.Add
