import Middle.E2E.RealCodeNot

/-!
# The runs of `not` return

The program of `RealCodeNot.lean`, from a start memory with its symbols. No premise is left.

* `not_runs`: `main` returns the closure, a client applies it to `c`, and the application returns a representation of `1 - c`.
* `not_returns`: the same with the two returned words only.

The runs are those of the model `knotRC`. The check (`check`) shows that the runs return and tests the returned word. That this word
represents the value of `F` follows from the realizer: the runs of `TN` in λ□ (`mapsN`), by `client_returns`.
-/

open NaturalModel.SetModel
open Lean.Compiler.LCNF LcnfProof.PassB
open Veir (MemoryState)
open PureVeir.Compiler (sym mangle nameStr boxWord)
open PureVeir.Impure (callDecl)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF costCall_eq_costF PapBudget HeapInv GlobalsOK)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

namespace RealCode.Not

attribute [local instance] cntStart cntMode

/-- The start memory: the symbols of the table, and `2^32` bytes. -/
def m0 : MemoryState := startC ((tableC notDs Cs List.nil).map (·.1)) (2 ^ 32)
theorem m0_ok : HeapInv m0 ∧ GlobalsOK m0 := startC_ok _ _ (by decide_cbv)

/-- The closure that `main` returns. -/
def gN : PureVeir.Impure.IVal := .pap lamN List.nil

theorem cost_main : costF (progC notDs) mainName List.nil < 100 := by
  have h : callDecl (progC notDs) 9 mainName List.nil = .ok gN := by rfl
  rw [← costCall_eq_costF (progC notDs) (n := 9) (by rw [h]; simp)]; decide +kernel

theorem cost_app (c : Fin 2) : PapBudget (arC notDs) (costF (progC notDs)) gN (bV c.val) < 100 := by
  have h0 : callDecl (progC notDs) 20 lamN (List.cons (bV c.val) List.nil) = .ok (bV (1 - c.val)) := by
    match c with
    | 0 => rfl
    | 1 => rfl
  have h : costF (progC notDs) lamN (List.cons (bV c.val) List.nil) < 50 := by
    rw [← costCall_eq_costF (progC notDs) (n := 20) (by rw [h0]; simp)]; clear h0; revert c; decide +kernel
  have h2 : arC notDs lamN = 1 := by decide +kernel
  simp only [PapBudget, gN, h2, List.length_nil, List.nil_append]
  split <;> omega

theorem main_val {g : PureVeir.Impure.IVal} (h : (pureRun (progC notDs) mainName).Res g) : g = gN :=
  PureVeir.WeakForm.pureRun_det _ _ h ⟨10, by rfl⟩

/-- `main` returns the address `65632`, and the application returns the word of `1 - c`. -/
theorem check (c : Fin 2) :
    clientB TE notDs Cs List.nil mainName 9 20 failC 4 5 m0 (boxB (boxWord c.val)) 65632 (fun _ => boxWord (1 - c.val)) = true := by
  match c with
  | 0 => decide_cbv
  | 1 => decide_cbv

/-- **The runs return, with no premise**: `main` returns the closure, the client applies it to `c`, and the application returns a
    representation of `1 - c`. The value of the result comes from the realizer, by `client_returns`. -/
theorem not_runs (F : Nat) (c : Fin 2) : letI := rtE F
    ClientRuns TE notDs Cs List.nil mainName 9 20 5 m0 gN (boxB (boxWord c.val)) (bV c.val) (bV (1 - c.val)) := by
  letI := rtE F
  obtain ⟨g, v, hg, -, ⟨q, h3, h4⟩, h5⟩ := client_returns chN (linked F) (failC_le _)
    (F := neg) mapsN (x := c) (b := bV c.val) (reachN c)
    (fi := 9) (fuel := 20) (j := 4) (n := 5) (m₀ := m0) (bld := boxB (boxWord c.val)) (B := 1) (c := 65632) (p := boxWord (1 - c.val)) m0_ok
    (by rw [decls_eq]; exact check c)
    (by rw [decls_eq]; exact builds_box (.ctor (show c.val < 245 by omega) rfl rfl rfl))
    (fun g hg => by
      rw [decls_eq] at hg ⊢
      have h1 := cost_main; have h2 := cost_app c; rw [main_val hg]; omega)
  obtain rfl : v = bV (1 - c.val) := uniqueN (neg c) _ _ h3 h4
  rw [decls_eq] at hg
  rw [decls_eq, main_val hg] at h5
  exact h5

/-- **The two returned words**: `main` returns the word `c'` of a closure, and the application of `c'` to the word of `c` returns the word of
    `1 - c`. -/
theorem not_returns (F : Nat) (c : Fin 2) : letI := rtE F
    letI : LiveB := ⟨m0.objects.size⟩
    let K := knotRC TE 9 (fueled 20 (tableC notDs Cs List.nil)) 5
    ∃ m c' m', K (sym (mangle (nameStr mainName))) #[] m0 = .ok (m, #[.addr (.val ⟨UInt64.ofNat c'⟩)]) ∧
      K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c'⟩), .addr (.val ⟨UInt64.ofNat (boxWord c.val)⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat (boxWord (1 - c.val))⟩)]) := by
  letI := rtE F
  letI : LiveB := ⟨m0.objects.size⟩
  obtain ⟨x, q, ⟨m, _⟩, ⟨m', _⟩, w₁, w₂, w₃, c', h1, rfl, h3, -, -, -, h7, -, -, -, -, h12, rfl, -, -, -, h16⟩ := not_runs F c
  obtain rfl : q = boxWord (1 - c.val) := read_tag h16 ⟨rfl, rfl, rfl⟩
  have h3 : w₁.m = m := h3
  have h7 : Veir.Interp.ok (w₁.m, boxWord c.val) = .ok (w₂.m, x) := h7
  injection h7 with h7
  injection h7 with e1 e2
  exact ⟨m, c', m', h1, by rw [e2, ← h3, e1]; exact h12⟩

end RealCode.Not
