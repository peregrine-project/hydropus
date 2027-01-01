import Middle.E2E.RealTypedCmd
import Middle.E2E.RealCodeNotRun

/-!
# Runs of the emitted code of `fun n => succ (succ n)` return

The end theorem is about runs that succeed. Here is a typed program `two` whose runs do, from a start memory with its symbols. No premise is left,
also not the tower of cardinals.

* `two_runs`: `main` returns the closure, a client builds the word of `x` and applies the closure to it, and the application returns a
  representation of the word of `x + 2`, for `x = 0` and `x = 1`. The word of `0` has no object; that of `1` is an object with one field.
* `two_returns`: the same with the returned words and memories only.

The checks `check0` and `check1` evaluate the emitter and the interpreter, by `decide_cbv`. For the recursive addition the evaluation exceeds the
recursion depth of `cbv`; there it is cut into stages, see `RealCodeAddReturns.lean`.
-/

set_option autoImplicit false

namespace KleeneReal.Two
open Lean Lean.Compiler.LCNF LcnfProof.PassB
open Veir (MemoryState)
open PureVeir.Compiler (sym mangle nameStr boxWord)
open PureVeir.Impure (callDecl applyVal evalDecl)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF costCall_eq_costF PapBudget HeapInv GlobalsOK)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart cntMode

/-- The program. -/
def two : ℕ → ℕ := fun n => Nat.succ (Nat.succ n)

#realize tw := two

/-! ## The output of pass B, written out -/

/-- The type `Nat` of the output. -/
def iN : InductiveId := ⟨⟨.MPfile .nil, "Nat"⟩, 0⟩
theorem iN_eq : tw_out.2.2 = iN := by krfl

def pb (n : Nat) : FVarId := ⟨.num `_pb n⟩
def ty : Lean.Expr := .const `tobj .nil
def par (n : Nat) : Param .impure := { fvarId := pb n, binderName := `x, type := ty, borrow := false }
def dec (f : Name) (ps : List Nat) (b : Code .impure) : Decl .impure :=
  { name := f, levelParams := .nil, type := ty, params := (ps.map par).toArray, value := .code b, inlineAttr? := none }
def letV (x : Nat) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := pb x, binderName := `x, type := ty, value := v } k
def ret (x : Nat) : Code .impure := .return (pb x)
def args (l : List Nat) : Array (Arg .impure) := (l.map fun n => .fvar (pb n)).toArray
def lam0 : Name := .num `passB.lam 0
def ctorN : Name := .num (.num (.num `passB.ctor 1) 0) 1
def cN : Name := .str (.num `passB.c 0) "two"
/-- `Nat.succ`. -/
def cS : CtorInfo := ctorInfo iN 1 1

/-- The declarations that pass B returns. -/
def twoDs : List (Decl .impure) :=
  dec lam0 (0 :: .nil) (letV 1 (.ctor cS (args (0 :: .nil))) <| letV 2 (.ctor cS (args (1 :: .nil))) <| ret 2) ::
  dec cN .nil (letV 3 (.pap lam0 (args .nil)) <| ret 3) ::
  dec `passB.main .nil (letV 4 (.fap cN (args .nil)) <| ret 4) ::
  dec `passB.box (5 :: .nil) (letV 6 (.pap `passB.box (args .nil)) <| ret 6) ::
  dec ctorN (7 :: .nil) (letV 8 (.ctor cS (args (7 :: .nil))) <| ret 8) :: .nil

/-- **`twoDs` is the output of pass B**, by evaluation of pass B in the kernel. -/
theorem decls_eq : declsOf tw_out.1 tw_out.2.1 = twoDs := by krfl

def Cs : List Name := lam0 :: `passB.box :: ctorN :: .nil
theorem closures_eq : closuresOf twoDs = Cs := by krfl

theorem linked (F : Nat) : letI := rtE F; CntLinked TE twoDs Cs .nil mainName := by
  letI := rtE F
  have h := linked_of_check (ds := twoDs) (by decide +kernel) F
  rwa [closures_eq] at h

/-! ## The runs in λpure -/

theorem natWord_zero (i : InductiveId) : natWord i 0 = .ctor (ctorInfo i 0 0) .nil .nil := by
  simp [natWord, natEV, img, E2E.toPV_ctor]

theorem natWord_succ (i : InductiveId) (k : ℕ) : natWord i (k + 1) = .ctor (ctorInfo i 1 1) (natWord i k :: .nil) .nil := by
  simp [natWord, natEV, img, E2E.toPV_ctor]

/-- The word of a number as nested constructors, for computations. -/
def wd : ℕ → PureVeir.Impure.IVal
  | 0 => .ctor (ctorInfo iN 0 0) .nil .nil
  | k + 1 => .ctor cS (wd k :: .nil) .nil

theorem wd_eq : ∀ k, wd k = natWord iN k
  | 0 => (natWord_zero _).symm
  | k + 1 => by rw [natWord_succ, ← wd_eq k]; rfl

/-- The closure that `main` returns. -/
def g : PureVeir.Impure.IVal := .pap lam0 .nil

theorem call_main : callDecl (progC twoDs) 20 mainName .nil = .ok g := by krfl
theorem run_main : evalDecl (progC twoDs) 21 mainName = .ok g := by krfl

theorem call_app (x : Fin 2) : callDecl (progC twoDs) 20 lam0 (wd x.val :: .nil) = .ok (wd (x.val + 2)) := by
  match x with
  | 0 => exact (by krfl : callDecl (progC twoDs) 20 lam0 (wd 0 :: .nil) = .ok (wd 2))
  | 1 => exact (by krfl : callDecl (progC twoDs) 20 lam0 (wd 1 :: .nil) = .ok (wd 3))

theorem app_val (x : Fin 2) : (pureStr (progC twoDs)).app g (wd x.val) (wd (x.val + 2)) := by
  match x with
  | 0 => exact ⟨21, (by krfl : applyVal (progC twoDs) 21 g (wd 0 :: .nil) = .ok (wd 2))⟩
  | 1 => exact ⟨21, (by krfl : applyVal (progC twoDs) 21 g (wd 1 :: .nil) = .ok (wd 3))⟩

theorem cost_main : costF (progC twoDs) mainName .nil < 100 := by
  rw [← costCall_eq_costF (progC twoDs) (n := 20) (by rw [call_main]; simp)]; decide +kernel

theorem cost_app (x : Fin 2) : PapBudget (arC twoDs) (costF (progC twoDs)) g (wd x.val) < 100 := by
  have h : costF (progC twoDs) lam0 (wd x.val :: .nil) < 90 := by
    rw [← costCall_eq_costF (progC twoDs) (n := 20) (by rw [call_app]; simp)]; revert x; decide +kernel
  have h2 : arC twoDs lam0 = 1 := by decide +kernel
  simp only [PapBudget, g, h2, List.length_nil, List.nil_append]
  split <;> omega

/-! ## The argument that the client builds -/

/-- A word without an object for `0`, an object with one field for `1`. -/
def arg : Fin 2 → Bld
  | 0 => boxB (boxWord 0)
  | 1 => ctorB cS (boxWord 0 :: .nil)

theorem box_zero : BoxOf twoDs Cs (wd 0) (boxWord 0) :=
  ⟨rfl, by decide, .ctor _ _ _ (by decide) (by simp), fun m => by
    rw [wd, PureVeir.Proof.RObj_ctorN]
    simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord]⟩

theorem arg_builds [LiveB] (x : Fin 2) : Builds twoDs Cs (arg x) (wd x.val) (x.val + 1) := by
  match x with
  | 0 => exact builds_box box_zero
  | 1 =>
    exact builds_ctor (i := cS) (vs := wd 0 :: .nil) (xs := boxWord 0 :: .nil) rfl rfl (by decide) (by decide) (by decide) rfl rfl
      fun j h1 h2 => by
        obtain rfl : j = 0 := by simpa using h1
        exact box_zero

/-! ## The runs of the emitted code -/

/-- The start memory: the symbols of the table, and `2^32` bytes. -/
def m0 : MemoryState := startC ((tableC twoDs Cs .nil).map (·.1)) (2 ^ 32)
theorem m0_ok : HeapInv m0 ∧ GlobalsOK m0 := startC_ok _ _ (by decide +kernel)

/-- The address of the result. -/
def res : Fin 2 → ℕ
  | 0 => 65760
  | 1 => 65792

theorem check0 : clientB TE twoDs Cs .nil mainName 9 20 failC 4 5 m0 (arg 0) 65680 (fun _ => res 0) = true := by decide_cbv
theorem check1 : clientB TE twoDs Cs .nil mainName 9 20 failC 4 5 m0 (arg 1) 65680 (fun _ => res 1) = true := by decide_cbv

theorem check (x : Fin 2) : clientB TE twoDs Cs .nil mainName 9 20 failC 4 5 m0 (arg x) 65680 (fun _ => res x) = true := by
  match x with
  | 0 => exact check0
  | 1 => exact check1

/-- **The runs return, with no premise**: `main` returns the closure `g`, the client builds the word of `x` and applies the closure to it, and the
application returns a representation of the word of `two x`. -/
theorem two_runs (F : Nat) (x : Fin 2) : letI := rtE F
    ClientRuns TE twoDs Cs .nil mainName 9 20 5 m0 g (arg x) (natWord iN x.val) (natWord iN (two x.val)) := by
  letI := rtE F
  have h := clientRuns_of_clientB (linked F) (failC_le _) m0_ok (check x) ⟨21, run_main⟩ (app_val x) (arg_builds x)
    (by have h1 := cost_main; have h2 := cost_app x; omega)
  rwa [wd_eq, wd_eq] at h

/-- **The returned words**: `main` returns the word `c` of a closure, the client builds the word `y` of `x`, and the application of `c` to `y`
returns a word `q` that represents `two x` in the memory after the run. -/
theorem two_returns (F : Nat) (x : Fin 2) : letI := rtE F
    letI : LiveB := ⟨m0.objects.size⟩
    let K := knotRC TE 9 (fueled 20 (tableC twoDs Cs .nil)) 5
    ∃ (m : MemoryState) (c : ℕ) (m₁ : MemoryState) (y : ℕ) (w : CW) (q : ℕ),
      K (sym (mangle (nameStr mainName))) #[] m0 = .ok (m, #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧ arg x m = .ok (m₁, y) ∧
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] m₁ =
          .ok (w.m, #[.addr (.val ⟨UInt64.ofNat q⟩)]) ∧ CVal twoDs Cs w (natWord iN (two x.val)) q := by
  letI := rtE F
  letI : LiveB := ⟨m0.objects.size⟩
  obtain ⟨y, q, ⟨m, _⟩, ⟨m', _⟩, w₁, w₂, w₃, c, h1, rfl, h3, -, -, -, h7, -, -, -, -, h12, rfl, h14, -, -, h17⟩ := two_runs F x
  obtain rfl : w₁.m = m := h3
  obtain rfl : w₃.m = m' := h14
  exact ⟨_, c, w₂.m, y, w₃, q, h1, h7, h12, h17⟩

end KleeneReal.Two
