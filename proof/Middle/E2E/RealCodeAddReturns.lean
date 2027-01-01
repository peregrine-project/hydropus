import Middle.E2E.RealCodeAddZeroD
import Middle.E2E.RealCodeAddOneD

/-!
# Runs of the emitted code of the recursive `add 2` return

`add2_code` (`RealCodeAdd.lean`) is about runs that succeed. Here the runs at `0` and `1` do, from a start memory with the symbols of the program,
and no premise is left.

* `add2_runs`: `main` returns the closure, a client builds the numeral `x` and applies the closure to it, and the application returns a
  representation of `x + 2`.
* `add2_returns`: the same with the returned words and memories only.

The runs are evaluated inside Lean with a proof (`EvalSteps.lean`); the compiled interpreter is not used.
-/

set_option autoImplicit false

open LcnfProof.PassB
open Veir (MemoryState)
open PureVeir.Compiler (sym mangle nameStr)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof.RcMain (fueled tableC)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

namespace RealCode.Add

attribute [local instance] cntStart cntMode

theorem check (x : Fin 2) : RunCheck x := by
  match x with
  | 0 => exact check0
  | 1 => exact check1

/-- **The runs return, with no premise**: `main` returns the closure `gA`, the client builds the numeral `x` and applies the closure to it, and the
application returns a representation of `x + 2`. -/
theorem add2_runs (F : Nat) (x : Fin 2) : letI := rtE F
    ClientRuns TE addDs Cs .nil mainName 9 60 20 m0 gA (arg x) (num x.val) (num (x.val + 2)) := add2_runs_of_check F x (check x)

/-- **The returned words**: `main` returns the word `c` of a closure, the client builds the word `y` of `x`, and the application of `c` to `y`
returns a word `q` that represents `x + 2` in the memory after the run. -/
theorem add2_returns (F : Nat) (x : Fin 2) : letI := rtE F
    letI : LiveB := ⟨m0.objects.size⟩
    let K := knotRC TE 9 (fueled 60 (tableC addDs Cs .nil)) 20
    ∃ (m : MemoryState) (c : ℕ) (m₁ : MemoryState) (y : ℕ) (w : CW) (q : ℕ),
      K (sym (mangle (nameStr mainName))) #[] m0 = .ok (m, #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧ arg x m = .ok (m₁, y) ∧
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] m₁ =
          .ok (w.m, #[.addr (.val ⟨UInt64.ofNat q⟩)]) ∧ CVal addDs Cs w (num (x.val + 2)) q := by
  letI := rtE F
  letI : LiveB := ⟨m0.objects.size⟩
  obtain ⟨y, q, ⟨m, _⟩, ⟨m', _⟩, w₁, w₂, w₃, c, h1, rfl, h3, -, -, -, h7, -, -, -, -, h12, rfl, h14, -, -, h17⟩ := add2_runs F x
  obtain rfl : w₁.m = m := h3
  obtain rfl : w₃.m = m' := h14
  exact ⟨_, c, w₂.m, y, w₃, q, h1, h7, h12, h17⟩

end RealCode.Add
