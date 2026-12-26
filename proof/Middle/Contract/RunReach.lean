import Middle.Contract.RunOOM

/-!
# The open step of the run-level statement as a reachability property

The convergence property of the run (`RunOOM.lean`) asks that, after the initialisation, a run of
VeIR that does not end in `fail none` be the model's result at every large enough fuel. Since the model's iterates
increase in the order `FLe` (`fail none` below every outcome; pure-veir's `knotCall2SE_fle_add`), a
result reached at one fuel stays at every larger fuel. So convergence is equivalent to
`RunReach`: such a run is the model's result at one fuel (`runStable_iff_reach`). `RunReach` is
the completeness half of the link of the runtime model to VeIR's run; the soundness half is
pure-veir's link (`emitN_correct_at`, part (ii), for `ok` results).
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E
open PureVeirTest.RtWitness

namespace Middle.Contract

namespace RuntimeContract

variable (C : RuntimeContract)

/-- **The run is reached by the model**: after the initialisation, a run of VeIR that does not
end in `fail none` is the model's result at some fuel. -/
def RunReach (q : VProgN) (l : Nat) : Prop :=
  ∀ m₁, C.init (C.start q l) = .ok m₁ →
    interpretSym (q.M C.toLeanRt) rootSym #[] m₁ ≠ .fail none →
      ∃ N, C.modelAt q m₁ N = interpretSym (q.M C.toLeanRt) rootSym #[] m₁

end RuntimeContract

open RuntimeContract

/-- **The model's outcomes increase with the fuel** in the order `FLe`. -/
theorem modelAt_fle_add (C : RuntimeContract) (q : VProgN) (m₁ : MemoryState) (N j : Nat) :
    FLe (C.modelAt q m₁ N) (C.modelAt q m₁ (N + j)) :=
  knotCall2SE_fle_add Tm (interpretSym (q.M C.toLeanRt)) q.fns N j rootSym #[] m₁

/-- **An outcome other than `fail none` stays** at every larger fuel. -/
theorem modelAt_stays {C : RuntimeContract} {q : VProgN} {m₁ : MemoryState} {N : Nat}
    {x : Interp (MemoryState × Array RuntimeValue)} (hN : C.modelAt q m₁ N = x)
    (hx : x ≠ .fail none) : ∀ n, N ≤ n → C.modelAt q m₁ n = x := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases modelAt_fle_add C q m₁ N j with h | h
  · rw [hN] at h; exact absurd h hx
  · rw [← h, hN]

/-- **Reachability gives convergence.** -/
theorem runStable_of_reach {C : RuntimeContract} {q : VProgN} {l : Nat} (h : C.RunReach q l) :
    C.RunStable q l := by
  intro m₁ hm₁ hne
  obtain ⟨N, hN⟩ := h m₁ hm₁ hne
  exact ⟨N, modelAt_stays hN hne⟩

/-- **Convergence gives reachability.** -/
theorem reach_of_runStable {C : RuntimeContract} {q : VProgN} {l : Nat} (h : C.RunStable q l) :
    C.RunReach q l := by
  intro m₁ hm₁ hne
  obtain ⟨N, hN⟩ := h m₁ hm₁ hne
  exact ⟨N, hN N (Nat.le_refl _)⟩

/-- **Convergence is `RunReach`.** -/
theorem runStable_iff_reach (C : RuntimeContract) (q : VProgN) (l : Nat) :
    C.RunStable q l ↔ C.RunReach q l :=
  ⟨reach_of_runStable, runStable_of_reach⟩

/-- **Reachability gives the open step** `ModelAdequate`. -/
theorem modelAdequate_of_reach {C : RuntimeContract} {q : VProgN} {l : Nat}
    (h : C.RunReach q l) : C.ModelAdequate q l :=
  modelAdequate_of_stable (runStable_of_reach h)

/-- **The emitter's theorem with out of memory on the run under reachability**, from the
statement of the code-level simulation. -/
theorem emit_contract_correct_reach_cfg (SIMC : SimCfgStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w)
    (hR : C.RunReach q l) :
    C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r :=
  main_correct_run_of_cfg SIMC C l ds q n w hk hq hw (modelAdequate_of_reach hR)

/-! ## Instances -/

end Middle.Contract
